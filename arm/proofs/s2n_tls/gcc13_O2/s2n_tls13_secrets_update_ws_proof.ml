(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_secrets_update_ws_spec.ml: the theorem  *)
(* of s2n_tls13_secrets_update_spec.ml with the state of the handshake       *)
(* hashes at the return for the secrets of CLIENT_FINISHED, SERVER_HELLO and *)
(* SERVER_FINISHED. It is the proof of s2n_tls13_secrets_update_proof.ml     *)
(* (whose helpers are copied here, with the prefixes S2N_TSW_, S2N_TSWH_,    *)
(* S2N_TSWC_, S2N_TSWF_ and S2N_TSWM_) with the representation of the        *)
(* hashes that the call of s2n_calculate_transcript_digest leaves frozen on  *)
(* the bytes of their struct (as the one of the start is) and carried to the *)
(* return in the leaves of those messages: the later calls do not write the  *)
(* struct, and their frames keep the relations of the digest contexts other  *)
(* than NULL (S2N_TSW_WS_TAC). The theorem of the statement without the      *)
(* conjunct (s2n_tls13_secrets_update_spec.ml) follows from it, as the last  *)
(* theorem of the file, so this file can replace the committed proof.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TSW_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_secrets_update"; "plt_tls_get_addr"];;

let S2N_TSW_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_TSW_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_TSW_VERSION_TAC =
  S2N_PC_TAC [WORD_ZX_ZX_32_64; S2N_TSW_ZX; S2N_TSW_HI];;

let S2N_TSW_END12_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_TSW_GEN_TAC =
  let vs0 =
    fst(strip_forall
          S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let n = index `stackpointer:int64` vs0 in
  let before = fst(chop_list n vs0) in
  let after = snd(chop_list (n + 1) vs0) in
  MAP_EVERY X_GEN_TAC before THEN WORD_FORALL_OFFSET_TAC 2048 THEN
  MAP_EVERY X_GEN_TAC (`stackpointer:int64`::after);;

let s2n_tsw_t13 =
  `33 < val(s2n_connection_protocol_version_gcc13_O2 actual cmode cv sv)`;;

let S2N_TSW_GPV_TAC =
  let ex = S2N_TSW_EXEC in
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `actual:byte`; `cmode:int32`; `cv:byte`; `sv:byte`;
    `pc:num`; `read X30 s`];;

let S2N_TSW_SUB80 = prove
 (`!sp:int64. word_sub (word_add sp (word 2048)) (word 80) =
              word_add sp (word 1968)`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

(* The introduction of the hypotheses of the statement as separate
   assumptions (each with its own term as hypothesis: facts derived from
   one big assumption carry the big term in their hypotheses, which makes
   every step with many facts slow) *)

let rec S2N_TSW_FLAT_IMP_CONV tm =
  match tm with
    Comb(Comb(Const("==>",_),a),c) ->
      if is_conj a then (REWR_CONV IMP_CONJ THENC S2N_TSW_FLAT_IMP_CONV) tm
      else RAND_CONV S2N_TSW_FLAT_IMP_CONV tm
  | _ -> REFL tm;;

let S2N_TSW_INTRO_TAC =
  CONV_TAC S2N_TSW_FLAT_IMP_CONV THEN REPEAT DISCH_TAC THEN
  W(fun (asl,w) ->
    let contract = find (fun th ->
      match strip_comb(concl th) with
        (Const("tls_get_addr_contract",_),_) -> true | _ -> false)
      (map snd asl) in
    S2N_TLS_CONTRACTS_TAC contract);;

let S2N_TSW_WSUB v t =
  SUBST_ALL_TAC(REWRITE_RULE[t] (ISPEC v (GSYM WORD_VAL)));;

let S2N_TSW_UNION = prove
 (`!(a:int64) m m' b n.
     nonoverlapping (a,m) (b,n) /\
     nonoverlapping (word_add a (word m),m') (b,n)
     ==> nonoverlapping (a,m + m') (b,n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i < m` THENL
   [ASM_MESON_TAC[];
    SUBGOAL_THEN `word_add (word_add a (word m)) (word(i - m)):int64 =
                  word_add a (word i)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      SUBGOAL_THEN `m + (i - m) = i` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `~(i < m)` THEN ARITH_TAC];
      SUBGOAL_THEN `i - m < m'` ASSUME_TAC THENL
       [UNDISCH_TAC `~(i < m)` THEN UNDISCH_TAC `i < m + m'` THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_MESON_TAC[]]]);;

(* reduction of numerals in the assumptions and the goal *)
let S2N_TSW_RED_CONV =
  ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
  DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC NUM_LE_CONV);;

let S2N_TSW_RED_TAC =
  RULE_ASSUM_TAC(CONV_RULE S2N_TSW_RED_CONV) THEN
  CONV_TAC S2N_TSW_RED_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN REWRITE_TAC[];;

(* The contents of the live blocks after the extraction, ALL (\blk. read ..  *)
(* = (if blk = (ad,n) then wiped else cont blk)) (live h'), as a snapshot:   *)
(* the right side as a function applied to the block.                        *)

let S2N_TSW_ETA_TAC sv =
  fun (asl,w as g) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(b,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                Comb(Const("bytes",_),b'))),s)),rhs))),_) ->
          s = sv && b' = b &&
          not(is_comb rhs && rand rhs = b && not(vfree_in b (rator rhs)))
      | _ -> false) asl) in
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(b,Comb(Comb(Const("=",_),lhs),rhs))),l) ->
        let c = mk_abs(b,rhs) in
        let all_ty = `ALL:(int64#num->bool)->(int64#num)list->bool` in
        let new_tm = mk_comb(mk_comb(all_ty,
                                mk_abs(b,mk_eq(lhs,mk_comb(c,b)))),l) in
        let eth = DEPTH_CONV BETA_CONV new_tm in
        let th' = EQ_MP (SYM eth) th in
        (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
         ASSUME_TAC th') g
    | _ -> failwith "S2N_TSW_ETA_TAC";;

(* After the extraction (wiped): the predicate on the state as the facts     *)

let S2N_TSW_WIPED_TAC sv =
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_tcss_wiped_gcc13_O2",_),args) when last args = sv ->
        STRIP_ASSUME_TAC (REWRITE_RULE[s2n_tcss_wiped_gcc13_O2] th)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TSWH_CONTAINED_TAC =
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
    | _ -> failwith "S2N_TSWH_CONTAINED_TAC");;

let rec S2N_TSWH_EX_CONTAINED_TAC g =
  ((DISJ1_TAC THEN (ALLOC_CONTAINED_TAC ORELSE S2N_TSWH_CONTAINED_TAC) THEN
    NO_TAC) ORELSE
   (DISJ2_TAC THEN S2N_TSWH_EX_CONTAINED_TAC) ORELSE
   ((ALLOC_CONTAINED_TAC ORELSE S2N_TSWH_CONTAINED_TAC) THEN NO_TAC)) g;;

let S2N_TSWH_REGIONS_SUBSUMED = prove
 (`!(l1:(int64#num)list) (l2:(int64#num)list).
     ALL (\r. EX (contained r) l2) l1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) l1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) l2)`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `l2:(int64#num)list` THEN
  REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [REWRITE_TAC[MAYCHANGE_REGIONS_ID];
    STRIP_TAC THEN MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_IDEMPOT;
      POP_ASSUM_LIST(fun ths -> MP_TAC(el 1 ths)) THEN
      SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* every region of the list regions lies in a region of a longer list that *)
(* ends with regions                                                        *)

let S2N_TSWH_ALL_TAIL_TAC =
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[EX] THEN
  REPEAT DISJ2_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[CONTAINED_REFL];;

let S2N_TSWH_ALL_EX_TAC =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[EX] THEN S2N_TSWH_EX_CONTAINED_TAC THEN NO_TAC;
         S2N_TSWH_ALL_TAIL_TAC];;

(* ASSIGNS of a word-sized memory component subsumed by the frame of a list *)
(* of regions, if some region contains it                                    *)

let S2N_TSWH_SUBSUMED_TRANS = prove
 (`!(a:A->B->bool) b c. a subsumed b /\ b subsumed c ==> a subsumed c`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_TSWH_BYTES_REGIONS =
  map (fun (w,k) ->
    prove(parse_term
     ("!a:int64 regions. EX (contained (a," ^ string_of_int k ^ ")) regions " ^
      "==> ASSIGNS (memory :> bytes" ^ string_of_int w ^ " a) subsumed " ^
      "MAYCHANGE (MAP (\\r. memory :> bytes r) regions)"),
     REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_TSWH_SUBSUMED_TRANS THEN
     EXISTS_TAC(parse_term("ASSIGNS (memory :> bytes(a:int64," ^
                           string_of_int k ^ "))")) THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
       REWRITE_TAC[ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32;
                   ASSIGNS_BYTES64; ASSIGNS_BYTES128; SUBSUMED_REFL];
       MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[]]))
   [8,1; 16,2; 32,4; 64,8; 128,16];;

let S2N_TSWH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_TSWH_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) ORELSE
    (MATCH_MP_TAC S2N_TSWH_REGIONS_SUBSUMED THEN S2N_TSWH_ALL_EX_TAC THEN
     NO_TAC) ORELSE
    (FIRST(map MATCH_MP_TAC
            (MAYCHANGE_REGIONS_SUBSUMED :: S2N_TSWH_BYTES_REGIONS)) THEN
     REWRITE_TAC[EX] THEN S2N_TSWH_EX_CONTAINED_TAC THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_TSWH_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_TSWH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TSWH_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_TSWH_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_TSWH_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_TSWH_FRAME_SPLIT_CONV =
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

let S2N_TSWH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_TSWH_FRAME_SPLIT_CONV tm in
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

let S2N_TSWH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_TSWH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_TSWH_STACK_NORM_CONV =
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

let S2N_TSWH_SNAPSHOT_TAC sv =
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

(* A goal p ==> q whose caller assumptions p ==> r are in the unrewritten   *)
(* nonoverlapping form: assume p and the leaves of the r (nested            *)
(* conjunctions split), prove the leaves of q one by one.                    *)

let S2N_TSWH_DEEP_CONJUNCTS =
  let rec f th = if is_conj(concl th) then flat(map f (CONJUNCTS th))
                 else [th] in f;;

let S2N_TSWH_IMP_FACTS_TAC =
  fun (asl,w as gl) ->
    if not(is_imp w) then failwith "S2N_TSWH_IMP_FACTS_TAC" else
    let p = lhand w in
    let pth = ASSUME p in
    let facts = flat(mapfilter (fun (_,th) ->
      let c = concl th in
      if is_imp c && aconv (lhand c) p
      then S2N_TSWH_DEEP_CONJUNCTS (MP th pth) else failwith "") asl) in
    (DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     MAP_EVERY ASSUME_TAC facts) gl;;

let S2N_TSWH_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  let rec side_tac gl =
    (TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE
      (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
      (REWRITE_TAC[s2n_tdx_secret_gcc13_O2; LE_REFL] THEN NO_TAC) ORELSE
      (CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
       ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
      W(fun (asl,w) ->
        if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
      NONOVERLAPPING_TAC ORELSE
      (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
      (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
      (S2N_TSWH_IMP_FACTS_TAC THEN REPEAT CONJ_TAC THEN side_tac) ORELSE
      (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"))) gl in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN side_tac;;

let S2N_TSWH_ADDADD = prove
 (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                 word_add x (word(a + b))`,
  REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD]);;

let S2N_TSWH_NORM_RULE th =
  REWRITE_RULE[]
   (CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC S2N_VAL_WORD_NUMERAL_CONV ORELSEC
                         NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_EQ_CONV))
     (REWRITE_RULE[S2N_TSWH_ADDADD] th));;

let S2N_TSWH_SUB_TAC (execth,subth) =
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
    let th0 = S2N_TSWH_NORM_RULE
      (REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] (SPECL ilist subth)) in
    S2N_TSWH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      let th1 = REWRITE_RULE[]
        (CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                              NUM_EQ_CONV)) th1) in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_TSWH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_TSWH_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_TSWH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_TSW_WIPED_TAC sv') THEN TRY(S2N_TSW_ETA_TAC sv') THEN
    TRY(S2N_TSWH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let s2n_tswh_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_tswh_value: "^string_of_term l);;

let S2N_TSWH_ASSIGNS_IN_BLOCK = prove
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

let S2N_TSWH_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_TSWH_ASSIGNS_IN_BLOCK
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

let S2N_TSWH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_TSWH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_TSWH_FINAL_STATE_TAC sv =
  S2N_TSWH_IDEMPOT_TAC THEN
  S2N_TSWH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_TSWH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TSW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TSW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TSW_CONTAINED_TAC");;

let S2N_TSW_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TSW_CONTAINED_TAC in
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

let S2N_TSW_SUBSUMED_TAC =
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
      | _ -> S2N_TSW_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TSW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TSW_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TSW_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TSW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TSW_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TSW_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TSW_FLIP (MATCH_MP S2N_TSW_SUBREGION
                         (CONJ (S2N_TSW_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TSW_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TSW_STACK_BOUND = prove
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

let S2N_TSW_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TSW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TSW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_NONZERO = prove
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

let S2N_TSW_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TSW_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_TSW_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_TSW_GWINDOW = prove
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

let S2N_TSW_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TSW_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TSW_FLIP (MATCH_MP th (S2N_TSW_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TSW_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TSW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC (mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral k))
        `2 EXP 64`) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THEN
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

let S2N_TSW_SPEC_RULE ilist th =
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

let S2N_TSW_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_TSW_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_TSW_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_TSW_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_TSW_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_TSW_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TSW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_TSW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TSW_WARG_TAC r w x =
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

let S2N_TSW_KA_TAC =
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

let S2N_TSW_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TSW_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TSW_KA_TAC;
         ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                          READ_ZEROTOP_32; GSYM VAL_EQ_0] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The facts word_zx x = v for a 32-bit register given by a fact read Wn s0  *)
(* = v with a numeral v; the folded form of the comparison with 3.           *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_WFACT_TAC r x =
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

let S2N_TSW_HI3 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The frames of AWS-LC's region composed (CHAIN), and the removal of the    *)
(* facts about a callee's stack window after its call (DROP).                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

let rec S2N_TSW_CHAIN_TAC (asl,w) =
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
       CONJ_TAC THENL [ACCEPT_TAC th; S2N_TSW_CHAIN_TAC]) (asl,w)
  | _ -> failwith "S2N_TSW_CHAIN_TAC";;

let S2N_TSW_KA2_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    (REWRITE_TAC[UNWIND_THM1] THEN S2N_TSW_CHAIN_TAC) ORELSE
    W(fun (asl,w) ->
     let x,body = dest_exists w in
     let c1 = fst(dest_conj body) in
     let s = rand(lhand c1) in
     let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
     let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = ka) asl))) in
     EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN S2N_TSW_CHAIN_TAC));;

let S2N_TSW_END2_TAC =
  W(fun (asl,w) -> S2N_TSWH_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh = match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),h),_),_),_)
          -> h
      | _ -> failwith "S2N_TSW_END2_TAC" in
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           CONV_TAC WORD_RULE;
           S2N_TSW_KA2_TAC;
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

let S2N_TSW_CODENONZERO = prove
 (`!pc k. pc + libs2n_size <= 2 EXP 64 /\ ~(k = 0) /\ k < libs2n_size
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `pc + k < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT; th]) THEN
  ASM_ARITH_TAC);;

let S2N_TSW_CODENZ_TAC names =
  MAP_EVERY (fun n ->
    MP_TAC(SPECL [`pc:num`; mk_small_numeral(layout n)]
                 S2N_TSW_CODENONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) names;;

(* ------------------------------------------------------------------------- *)
(* The resolution of a callee's conditional postcondition: the fact (about   *)
(* the last state) that is a conditional, with the numerals evaluated and    *)
(* the assumptions, or a disjunction of outcomes split (COND).               *)

let S2N_TSWF_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TSWF_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_TSWF_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_TSWF_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_0]
     (SPECL [`st:int64`; `40`; mk_small_numeral k; `s:armstate`;
             `s':armstate`] S2N_TSWF_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_TSWF_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;


(* ------------------------------------------------------------------------- *)
(* The handshake hashes carried frozen through the simulation: one memory    *)
(* fact of their 496 bytes, and their representation (or, after a failed     *)
(* update, the fact that their contexts are contexts) as a pure fact         *)
(* !s. read (memory :> bytes(hs,496)) s = v ==> P s, as these predicates     *)
(* depend on those bytes only (S2N_TSWF_FREEZE_TAC); S2N_TSWF_THAW_TAC gives *)
(* the predicates back at the current state.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TSWF_REPR_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k; `40`;
                  `s:armstate`; `s':armstate`] S2N_TSWF_SUBREAD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_TSWF_STATE_FRAME th]))
   [0; 56; 112; 168; 224; 280; 336; 440]);;

let S2N_TSWF_LIVE_FRAME = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s <=>
          s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_live_gcc13_O2;
              s2n_handshake_hash_live_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONJUNCT1(MP (SPECL [`hs:int64`; `496`; mk_small_numeral k;
                                `s:armstate`; `s':armstate`]
                               S2N_TSWF_SUBREADS)
                        (ASSUME `read (memory :> bytes(hs,496)) s =
                                 read (memory :> bytes(hs,496)) s'`))) THEN
    CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 32; 56; 88; 112; 144; 168; 200; 224; 256; 280; 312; 336; 368;
    440; 472]);;

let S2N_TSWF_REPR_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s0.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                   s`,
  MESON_TAC[S2N_TSWF_REPR_FRAME]);;

let S2N_TSWF_LIVE_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s0.
     s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s`,
  MESON_TAC[S2N_TSWF_LIVE_FRAME]);;

let s2n_tswf_freeze_count = ref 0;;

let S2N_TSWF_FREEZE_TAC =
  let is_pred sv th =
    match strip_comb(concl th) with
      (Const(n,_),l) ->
        (n = "s2n_handshake_hashes_gcc13_O2" ||
         n = "s2n_handshake_hashes_live_gcc13_O2") && last l = sv
    | _ -> false in
  let rule th =
    match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_gcc13_O2",_),_) ->
        MATCH_MP S2N_TSWF_REPR_FROZEN th
    | _ -> MATCH_MP S2N_TSWF_LIVE_FROZEN th in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = filter (is_pred sv) (map snd asl) in
    if ths = [] then failwith "S2N_TSWF_FREEZE_TAC" else
    let () = s2n_tswf_freeze_count := !s2n_tswf_freeze_count + 1 in
    let v = mk_var("vh"^string_of_int(!s2n_tswf_freeze_count),`:num`) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_pred sv))) THEN
    MAP_EVERY (ASSUME_TAC o rule) ths THEN
    ABBREV_TAC(mk_eq(v,vsubst [sv,`s:armstate`]
                       `read (memory :> bytes(hs,496)) s`)));;

let S2N_TSWF_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let l = vsubst [sv,`s:armstate`] `read (memory :> bytes(hs,496)) s` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl) in
    let v = rand(concl mth) in
    let frozen th =
      is_forall(concl th) &&
      (let _,bod = dest_forall(concl th) in
       is_imp bod && is_eq(lhand bod) && rand(lhand bod) = v) in
    MAP_EVERY (fun th -> ASSUME_TAC(MP (SPEC sv th) mth))
     (filter frozen (map snd asl)));;

(* Expansion and collapse of the facts about regions: the statement's facts
   ALL (nonoverlapping X) [..] stay folded among the assumptions; the atoms
   nonoverlapping X Y that the simulation uses are derived from them for the
   steps that need them (every memory fact is checked against all the atoms
   at each store, so few atoms make the stores fast). *)

let s2n_tsw_is_atom th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | _ -> false;;

let s2n_tsw_expandable th =
  match concl th with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
  | Comb(Comb(Comb(Const("ALLPAIRS",_),Const("nonoverlapping",_)),_),_) -> true
  | _ -> false;;

(* the permanent facts ALL (nonoverlapping X) regions from ALLPAIRS *)
let S2N_TSW_REGIONS_TAC =
  W(fun (asl,w) ->
    let have = map (concl o snd) asl in
    let ths = filter (fun th -> match concl th with
        Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false)
      (map snd asl) in
    MAP_EVERY (fun th ->
      MAP_EVERY (fun c ->
        if mem (concl c) have then ALL_TAC else ASSUME_TAC c)
       (CONJUNCTS(REWRITE_RULE[ALLPAIRS] th))) ths);;

let S2N_TSW_COLLAPSE_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check s2n_tsw_is_atom));;

(* the atoms of the folded facts whose base satisfies p *)
let S2N_TSW_ATOMS_TAC2 p fil =
  S2N_TSW_COLLAPSE_TAC THEN
  W(fun (asl,w) ->
    let ths = filter (fun th ->
      s2n_tsw_expandable th &&
      (match concl th with
         Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),b)),_) ->
           p b
       | _ -> p `(word 0:int64),0`)) (map snd asl) in
    let atoms = flat(map (fun th ->
      filter (fun a -> s2n_tsw_is_atom a && fil a)
        (CONJUNCTS(REWRITE_RULE[ALL; ALL_APPEND] th))) ths) in
    MAP_EVERY ASSUME_TAC atoms);;

let S2N_TSW_ATOMS_TAC p = S2N_TSW_ATOMS_TAC2 p (fun _ -> true);;
let S2N_TSW_ATOMS_ALL_TAC = S2N_TSW_ATOMS_TAC (fun _ -> true);;

let s2n_tsw_stack_base b =
  match b with
    Comb(Comb(Const(",",_),a),_) ->
      a = `word_add (stackpointer:int64) (word 1968)`
  | _ -> false;;

let S2N_TSW_ATOMS_STACK_TAC =
  S2N_TSW_ATOMS_TAC2 s2n_tsw_stack_base
   (fun th -> not(free_in `sk:num` (concl th)));;

let S2N_TSW_STACKBOUND_TAC = ALL_TAC;;

(* Hiding: the pure facts that NONOVERLAPPING_TAC scans at each store (the
   atoms and the numeric facts) are packed into one assumption
   ALL (\x. x) [facts] for the steps that do not need them *)

let s2n_tsw_is_numfact th =
  let numty = `:num` in
  let tm = concl th in
  let is_rel t = exists (fun op -> is_binary op t &&
                   (let x,_ = dest_binary op t in type_of x = numty))
                 ["=";"<";"<=";">";">="] in
  (is_rel tm || (is_neg tm && is_rel(rand tm))) &&
  not(can (find_term (fun u -> match u with
        Const(("read"|"write"),_) -> true | _ -> false)) tm);;

let s2n_tsw_keep th =
  (* the atoms for the steps on the stack frame stay: (stackpointer,2048) *)
  s2n_tsw_is_atom th &&
  (match concl th with
     Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),n)),_) ->
       a = `stackpointer:int64` && n = `2048`
   | _ -> false);;

let s2n_tsw_keepnum th =
  (* the tests of pointers for NULL (not val x = 0) stay *)
  match concl th with
    Comb(Const("~",_),Comb(Comb(Const("=",_),Comb(Const("val",_),_)),n)) ->
      n = `0`
  | Comb(Comb(Const("<",_),m),Comb(Const("val",_),_)) -> m = `33`
  | Comb(Comb(Const("<=",_),Comb(Comb(Const("EL",_),_),_)),n) -> n = `48`
  | _ -> false;;

let s2n_tsw_hideable th =
  (s2n_tsw_is_atom th && not(s2n_tsw_keep th)) ||
  (s2n_tsw_is_numfact th && not(s2n_tsw_keepnum th));;

let s2n_tsw_hidden : (term * thm list) list ref = ref [];;

let S2N_TSW_HIDE_TAC =
  fun (asl,w as g) ->
    let hid = filter (fun (_,th) -> s2n_tsw_hideable th) asl in
    if hid = [] then ALL_TAC g else
    let seen = ref [] in
    let ths = filter (fun th ->
      if mem (concl th) !seen then false
      else (seen := concl th :: !seen; true)) (map snd hid) in
    let tms = map concl ths in
    let l = mk_list(tms,`:bool`) in
    let all_ty = `ALL:(bool->bool)->bool list->bool` in
    let lt = mk_comb(mk_comb(all_ty,`\x:bool. x`),l) in
    let eth = REWRITE_CONV[ALL] lt in
    let pack = EQ_MP (SYM eth) (end_itlist CONJ ths) in
    s2n_tsw_hidden := (concl pack,ths) :: !s2n_tsw_hidden;
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check s2n_tsw_hideable)) THEN
     ASSUME_TAC pack) g;;

let S2N_TSW_UNHIDE_TAC =
  fun (asl,w as g) ->
    let packs = filter (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(x,b)),_) -> b = x && type_of x = `:bool`
      | _ -> false) asl in
    if packs = [] then ALL_TAC g else
    let th = snd(hd packs) in
    let ths = assoc (concl th) !s2n_tsw_hidden in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun t ->
       concl t = concl th))) THEN
     MAP_EVERY ASSUME_TAC ths) g;;

let S2N_TSW_STACK2048_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let big = filter (fun th -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),n)),_) ->
          a = `stackpointer:int64` && n = `1968`
      | _ -> false) ths in
    let small = filter (fun th -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),
                  Comb(Comb(Const(",",_),a),n)),_) ->
          a = `word_add (stackpointer:int64) (word 1968)` && n = `80`
      | _ -> false) ths in
    let have = map concl ths in
    let new_ths = mapfilter (fun th1 ->
      let r = rand(concl th1) in
      let th2 = find (fun th -> rand(concl th) = r) small in
      let th = CONV_RULE(LAND_CONV(RAND_CONV NUM_ADD_CONV))
        (MATCH_MP S2N_TSW_UNION (CONJ th1 th2)) in
      if mem (concl th) have then fail() else th) big in
    MAP_EVERY ASSUME_TAC new_ths);;

(* The atoms nonoverlapping X (stackpointer,2048) for the regions X apart  *)
(* from the window of the callees and from the frame of the function       *)
(* (those that STACK2048 does not find, e.g. the configuration).           *)

let S2N_TSW_CW2048 = prove
 (`!(x:int64) n (sp:int64) sk.
     nonoverlapping (x,n) (word_sub sp (word sk),sk + 1968) /\
     nonoverlapping (x,n) (word_add sp (word 1968),80)
     ==> nonoverlapping (x,n) (sp,2048)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + 2048)` THEN CONJ_TAC THENL
   [ALLOC_CONTAINED_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MP_TAC(ISPECL [`word_sub sp (word sk):int64`; `sk + 1968`; `80`;
                   `x:int64`; `n:num`] S2N_TSW_UNION) THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_sub sp (word sk)) (word(sk + 1968)) =
      word_add (sp:int64) (word 1968)`;
     ARITH_RULE `(sk + 1968) + 80 = sk + 2048`] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_TSW_STACKX_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let cw = `word_sub stackpointer (word sk):int64,sk + 1968` in
    let f80 = `word_add stackpointer (word 1968):int64,80` in
    let have = map concl ths in
    let new_ths = mapfilter (fun th1 ->
      match concl th1 with
        Comb(Comb(Const("nonoverlapping",_),x),r) when r = cw ->
          let th2 = find (fun t -> concl t = mk_comb(mk_comb(
            `nonoverlapping:int64#num->int64#num->bool`,x),f80)) ths in
          let n = rand(x) and xb = rand(rator x) in
          let th = S2N_TSW_FLIP (MATCH_MP S2N_TSW_CW2048 (CONJ th1 th2)) in
          if mem (concl th) have then fail() else th
      | _ -> fail()) ths in
    MAP_EVERY ASSUME_TAC new_ths);;

(* conditional facts of the initial state: save and recover (copied from *)
(* s2n_extract_handshake_secret_proof.ml)                               *)

let S2N_TSWC_READ_FRAME_TAC =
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
    | _ -> failwith "S2N_TSWC_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let s2n_tswc_cond0 = ref ([]:thm list);;

let S2N_TSWC_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    s2n_tswc_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th
      else if is_eq(concl th) && vfree_in s0 (concl th) &&
              can (find_term ((=) `config:int64`)) (concl th) then th
      else fail()) asl;
    ALL_TAC);;

let s2n_tswc_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

let rec S2N_TSWC_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl @ (flat(map snd !s2n_tsw_hidden))) in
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
        | _ -> fail())
        (map snd asl @ (flat(map snd !s2n_tsw_hidden)))) blks) in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons) @ asl in
    DISCH c (S2N_TSWC_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (S2N_TSWC_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (S2N_TSWC_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if s2n_tswc_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (S2N_TSWC_KEEP_RULE asl tr_th l2))
  else if s2n_tswc_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),S2N_TSWC_READ_FRAME_TAC) in
    let th0 = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ th0 tr_th))
  else th;;

let S2N_TSWC_RECOVER_FILTER_TAC fil sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(S2N_TSWC_KEEP_RULE asl tr_th th))
              (filter fil !s2n_tswc_cond0));;

let S2N_TSWC_RECOVER_TAC = S2N_TSWC_RECOVER_FILTER_TAC (fun _ -> true);;

(* the facts about the configuration only *)

let S2N_TSWC_RECOVER_CONFIG_TAC =
  S2N_TSWC_RECOVER_FILTER_TAC (fun th ->
    is_eq(concl th) && can (find_term ((=) `config:int64`)) (concl th));;

let S2N_TSW_COND_TAC =
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
   CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
   CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                       NUM_LE_CONV)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC) ORELSE
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && can (find_term ((=) `X0`)) (concl th))) ORELSE
  ALL_TAC;;

(* The current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition)                                                   *)

let S2N_TSW_KAV asl =
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),c),_) -> c = `memory :> bytes(ka:int64,kl)`
     | _ -> false)) asl)));;

(* the list of values for the variables of a theorem, by name: those of the *)
(* overrides, otherwise the variable of the statement of that name          *)

let s2n_tsw_vars =
  fst(strip_forall
        S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT);;

let S2N_TSW_ILIST overrides th =
  let vs = fst(strip_forall(concl th)) in
  map (fun v ->
    let n = fst(dest_var v) in
    try assoc n overrides with Failure _ ->
    try find (fun u -> fst(dest_var u) = n && type_of u = type_of v)
             s2n_tsw_vars
    with Failure _ -> failwith ("S2N_TSW_ILIST: no value for "^n)) vs;;

let S2N_TSW_EXPAND th =
  CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2;
                 WORD_ADD_0]
     th);;

(* facts about alg *)
let S2N_TSW_ALG_FACTS_TAC =
  SUBGOAL_THEN `~(8 < val(alg:int32)) /\ ~(val alg = 0) /\ ~(val alg = 6) /\
                EL (val alg) s2n_hmac_hash_algs_gcc13_O2 = val alg /\
                EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
                EL (val alg) s2n_hash_digest_sizes_gcc13_O2 <= 48 /\
                EL (val alg) s2n_hash_digest_sizes_gcc13_O2 =
                EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 /\
                s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list)
                  (val alg) = H (val alg)`
   STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
      check (fun th -> concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
    REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2; s2n_hmac_digest_sizes_gcc13_O2;
                s2n_hash_digest_sizes_gcc13_O2; s2n_hmac_hash_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC];;

(* the transcript hash that the digest leaves at hs + 392, restated as the *)
(* extraction wants it (hmac sizes, the hmac hash function)                 *)

let S2N_TSW_FIXHASH_TAC =
  W(fun (asl,w) ->
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),l),_) ->
          (match l with
             Comb(Comb(Const("EL",_),_),
                  Const("s2n_hash_digest_sizes_gcc13_O2",_)) -> true
           | _ -> false)
      | _ -> false) (map snd asl) in
    let hh = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),
                  Comb(Comb(Const("s2n_hmac_hash_gcc13_O2",_),_),_)),_)
          -> true
      | _ -> false) (map snd asl) in
    let tf th = match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),
            Comb(Comb(Const(",",_),a),_)))),_)),_) ->
          a = `word_add hs (word 392):int64`
      | _ -> false in
    match filter tf (map snd asl) with
      [] -> ALL_TAC
    | th :: _ ->
        let th' = REWRITE_RULE (eqs @ map GSYM hh) th in
        if concl th' = concl th then ALL_TAC else
        FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
        ASSUME_TAC th');;

let S2N_TSW_DIGEST_TAC =
  let ex = S2N_TSW_EXEC in
  let th = S2N_TSW_REBASE2 1808 160 (S2N_TSW_EXPAND
    S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    S2N_TSWF_THAW_TAC THEN S2N_TSW_UNHIDE_TAC THEN
    S2N_TSW_GWINDOW_TAC 1808 160 1968 THEN
    S2N_TSW_ABOVE2_TAC 1808 160 2048 THEN
    W(fun (asl,_) ->
      let mv = S2N_TSW_KAV asl in
      S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
       (S2N_TSW_ILIST
         ["prf",`alg:int32`; "h",`val(alg:int32)`; "m",mv;
          "returnaddress",`read X30 s`] th) k) THEN
    TRY S2N_TSW_FIXHASH_TAC THEN
    S2N_TSW_HIDE_TAC;;

let S2N_TSW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TSW_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TSW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

(* s2n_hmac_digest_size(alg, sp + 55): the window of 32 bytes below the     *)
(* frame, the byte at sp + 55 (the out byte of the frame)                   *)

let S2N_TSW_HMAC_TAC =
  let ex = S2N_TSW_EXEC in
  let th = S2N_TSW_REBASE 1968 (S2N_TSW_EXPAND
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    S2N_TSW_WREG_TAC `read W0` `alg:int32` THEN
    S2N_TSW_UNHIDE_TAC THEN
    S2N_TSW_SPNONZERO_TAC 2048 [2023] THEN
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
      (S2N_TSW_ILIST
         ["out",`word_add stackpointer (word 2023):int64`;
          "returnaddress",`read X30 s`] th) k THEN
    S2N_TSW_HIDE_TAC;;

(* resolve the implications among the assumptions with a case fact t or its
   negation among the assumptions *)
let S2N_TSW_RESOLVE_TAC t =
  W(fun (asl,w) ->
    let ths = filter (fun th -> concl th = t || concl th = mk_neg t)
                     (map snd asl) in
    if ths = [] then failwith "S2N_TSW_RESOLVE_TAC: no case fact" else
    RULE_ASSUM_TAC(fun th ->
      if is_imp(concl th) then REWRITE_RULE ths th else th));;

(* the variables of the key exchange that the statement defines by
   equations (own, peer, ...) are replaced by their definitions *)
let S2N_TSW_OWN_TAC =
  MAP_EVERY (fun v ->
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v))))
   [`own:int64`; `peer:int64`; `pcurve:int64`; `hown:int64`;
    `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`];;

let S2N_TSWM_EDS = prove
 (`!eds:int32. val(word_sub (word_and eds (word 4294967293)) (word 1)) = 0 <=>
               (val eds = 1 \/ val eds = 3)`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `word_and eds (word 4294967293:int32) = word 1 <=>
                eds = word 1 \/ eds = word 3` ASSUME_TAC THENL
   [BITBLAST_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;


(* the early data state that the code tests: eds with bit 1 cleared is 1    *)
let S2N_TSWM_EDS2 = prove
 (`!eds:int32. (val eds = 1 \/ val eds = 3)
               ==> word_and eds (word 4294967293) = word 1`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `eds:int32` S2N_TSWM_EDS) THEN
  ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]);;

(* The call of s2n_tls13_derive_secret (the statement of
   s2n_tls13_derive_secret_ext_spec.ml) through the heap: the type, the mode,
   the blob and the extract secret are read from the state. *)

let s2n_tsw_fact asl l =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let s2n_tsw_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_tsw_snapshot";;

let S2N_TSW_SPECK ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                                 NUM_EQ_CONV)) th1 in
  let th3 = REWRITE_RULE[s2n_tls13_derive_emt_gcc13_O2;
                         s2n_tls13_derive_label_gcc13_O2;
                         s2n_tls13_derive_finished_gcc13_O2] th2 in
  let th4 = CONV_RULE(DEPTH_CONV(S2N_VAL_WORD_NUMERAL_CONV ORELSEC
                                 NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                                 NUM_EQ_CONV)) th3 in
  GENL vs' (REWRITE_RULE[] th4);;

(* the instance of the theorem for the type k and the mode d *)
let s2n_tsw_ext_th k d =
  S2N_TSW_REBASE 1968
   (S2N_TSW_SPECK ["stype",mk_comb(`word:num->int32`,mk_small_numeral k);
                   "mode",mk_comb(`word:num->int32`,mk_small_numeral d)]
     (S2N_TSW_EXPAND
       S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let s2n_tsw_ext_ths =
  let l = ref [] in
  fun k d ->
    try assoc (k,d) !l with Failure _ ->
    let th = s2n_tsw_ext_th k d in l := ((k,d),th)::!l; th;;

(* After the transcript digest AWS-LC's region is m' with kv m' = kv m and
   rest m' = rest m (the frame of the digest and the decoders): the facts of
   the extraction about m hold for m' *)

let S2N_TSW_KV_FRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K) m w m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m w m'
     ==> kv m' = kv m /\ rest m' = rest m`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let S2N_TSW_FREEABLE_EQ = prove
 (`!(kv:num->int64->kex_obj option) m m1 ks.
     kv m1 = kv m
     ==> (s2n_evp_keys_freeable kv m ks <=> s2n_evp_keys_freeable kv m1 ks)`,
  SIMP_TAC[s2n_evp_keys_freeable]);;

let S2N_TSW_KVFRAME_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let dec = filter (fun th -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true | _ -> false) ths in
    let mcur = S2N_TSW_KAV asl in
    let frs = filter (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;m']) -> m' = mcur
      | _ -> false) ths in
    if dec = [] || frs = [] then ALL_TAC else
    let th = MATCH_MP S2N_TSW_KV_FRAME (CONJ (hd dec) (hd frs)) in
    let ks = `[spkey; cpkey; spk; cpk:int64]` in
    let fth = SYM(SPEC ks (MATCH_MP S2N_TSW_FREEABLE_EQ (CONJUNCT1 th))) in
    MAP_EVERY ASSUME_TAC (fth :: CONJUNCTS th));;

(* the variables that the statement defines by equations are substituted   *)
(* by their definitions (S2N_TSW_OWN_TAC): the callee gets the definitions *)

let S2N_TSW_DEFS =
  let v n = find (fun u -> fst(dest_var u) = n) s2n_tsw_vars in
  let sel a b = mk_cond(mk_eq(v "cmode",
                              mk_comb(`word:num->int32`,`1`)), v a, v b) in
  ["own",sel "cpkey" "spkey"; "peer",sel "spkey" "cpkey";
   "pcurve",sel "cpcurve" "spcurve"; "hown",sel "cpk" "spk";
   "qcurve",sel "spcurve" "cpcurve"; "hpeer",sel "spk" "cpk";
   "piana",sel "cpiana" "spiana"; "qiana",sel "spiana" "cpiana"];;

(* After the heavy extraction call: the result of the callee, which depends  *)
(* on the type est that the connection had (est < 2 here), is resolved; the  *)
(* success branch is split from the failure of the result of the wiped case; *)
(* in the unchanged case (X0 = -1 is known) the result is dropped.           *)

let S2N_TSW_EST_TAC =
  W(fun (asl,w) ->
    let lt = `val(est:int32) < 2` in
    if not(exists (fun (_,th) -> concl th = lt) asl) then ALL_TAC else
    SUBGOAL_THEN `val(est:int32) <= 2 /\ val est <= 3 /\ ~(2 < val est)`
      STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if concl th = lt then MP_TAC th else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC]);;

(* A fact read W0 s = v about a result, as the branch on it needs it:       *)
(* word_zx(read X0 s) = v                                                    *)

let S2N_TSW_W0X_TAC sv =
  let w0 = mk_comb(`read W0`,sv) in
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = w0)
                      asl) in
    let v = rand(concl th) in
    SUBGOAL_THEN (mk_eq(mk_comb(`word_zx:int64->int32`,
                                mk_comb(`read X0`,sv)),v)) ASSUME_TAC THENL
     [MP_TAC th THEN
      REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32];
      ALL_TAC]);;

let S2N_TSW_HEAVY_POST_TAC k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  S2N_TSW_UNHIDE_TAC THEN
  W(fun (asl,w) ->
    let x0 = mk_comb(`read X0`,sv) in
    if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = x0 &&
               rand(concl th) = `word 0xffffffff:int64`) asl
    then TRY(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_cond(concl th))))
    else S2N_TSW_EST_TAC THEN S2N_TSW_COND_TAC THEN
         TRY(S2N_TSW_W0X_TAC sv));;

(* equations live h' = .. about the live blocks of a heap are not used to   *)
(* rewrite the callee's instance (the snapshot mentions live h'), except    *)
(* those of the form live h' = live h of a call that frees and allocates    *)
(* nothing, which take the snapshot of live h to the instance               *)

let S2N_TSW_KEEPLIVE_TAC tac g =
  let (asl,w) = g in
  let is_live th = is_eq(concl th) &&
    (match lhand(concl th),rand(concl th) with
       Comb(Var("live",_),_),Comb(Var("live",_),_) -> false
     | Comb(Var("live",_),_),_ -> true
     | _ -> false) in
  let eqs = filter is_live (map snd asl) in
  (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check is_live)) THEN tac THEN
   MAP_EVERY ASSUME_TAC eqs) g;;

(* the arguments (stype, mode) of the call when the registers do not give *)
(* numerals directly (CLIENT_HELLO: both are eds with bit 1 cleared)        *)
let s2n_tsw_force_args : (int * int) option ref = ref None;;

let S2N_TSW_EXTG_TAC recover heavy =
  let ex = S2N_TSW_EXEC in
  fun k ->
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let at asl c = s2n_tsw_fact asl (vsubst [sv,`s:armstate`] c) in
    let rg asl c = s2n_tsw_fact asl (mk_comb(c,sv)) in
    (if !s2n_tsw_force_args <> None
     then TRY(FIRST_ASSUM(fun th ->
            if concl th = `val(eds:int32) = 1 \/ val eds = 3`
            then ASSUME_TAC(MATCH_MP S2N_TSWM_EDS2 th) else NO_TAC))
     else ALL_TAC) THEN
    W(fun (asl,w) ->
      let stype_k,mode_k = match !s2n_tsw_force_args with
          Some(a,b) -> a,b
        | None -> dest_small_numeral(rand(rg asl `read X1`)),
                  dest_small_numeral(rand(rg asl `read X2`)) in
      S2N_TSW_WREG_TAC `read W1` (mk_comb(`word:num->int32`,
                                        mk_small_numeral stype_k)) THEN
      S2N_TSW_WREG_TAC `read W2` (mk_comb(`word:num->int32`,
                                        mk_small_numeral mode_k))) THEN
    S2N_TSW_UNHIDE_TAC THEN S2N_TSW_KVFRAME_TAC THEN
    (if recover then S2N_TSWC_RECOVER_TAC sv else ALL_TAC) THEN
    S2N_TSW_ABOVE2_TAC 0 1968 2048 THEN
    S2N_TSW_SPNONZERO_TAC 2048 [2024] THEN
    W(fun (asl,w as g) ->
      let stype_k,mode_k = match !s2n_tsw_force_args with
          Some(a,b) -> a,b
        | None -> dest_small_numeral(rand(rg asl `read X1`)),
                  dest_small_numeral(rand(rg asl `read X2`)) in
      let odata = at asl `read (memory :> bytes64(word_add stackpointer
                                                 (word 2024))) s` in
      let osize = at asl `read (memory :> bytes32(word_add stackpointer
                                                 (word 2032))) s` in
      let est = at asl `read (memory :> bytes32(word_add conn
                                                (word 572))) s` in
      let fl = at asl `read (memory :> bytes8(word_add conn (word 2025))) s` in
      let sb = at asl `read (memory :> bytelist(word_add (conn:int64)
                         (word 184),EL (val(alg:int32))
                         s2n_hmac_digest_sizes_gcc13_O2)) s` in
      let hh,cc = s2n_tsw_snapshot asl in
      let mv = S2N_TSW_KAV asl in
      let th = s2n_tsw_ext_ths stype_k mode_k in
      let th = (try
        let tie = snd(find (fun (_,t) -> match concl t with
            Comb(Comb(Const("=",_),Var("pol",_)),_) -> true
          | _ -> false) asl) in
        REWRITE_RULE[SYM tie] th
        with Failure _ -> th) in
      let ilist = S2N_TSW_ILIST
        (["out",`word_add stackpointer (word 2024):int64`;
         "odata",odata; "osize",osize; "olen",`48`; "est",est; "sb",sb;
         "fl",fl; "m",mv; "h",hh; "cont",cc;
         "returnaddress",`read X30 s`] @ S2N_TSW_DEFS) th in
      S2N_TSW_KEEPLIVE_TAC (S2N_TSWH_SUB_TAC (ex,th) ilist k)) THEN
    (if heavy then S2N_TSW_HEAVY_POST_TAC k
     else TRY(S2N_TSW_W0X_TAC(mk_var("s"^string_of_int k,`:armstate`)))) THEN
    S2N_TSW_HIDE_TAC;;

let S2N_TSW_EXT_TAC = S2N_TSW_EXTG_TAC true true;;
let S2N_TSW_EXTX_TAC = S2N_TSW_EXTG_TAC true false;;
let S2N_TSW_EXTL_TAC = S2N_TSW_EXTG_TAC false false;;

let S2N_TSW_MSG_TAC =
  let ex = S2N_TSW_EXEC in
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `pc:num`; `read X30 s`];;

let S2N_TSW_STOP k = failwith "S2N_TSW_STOP";;

let S2N_TSW_GPV13_TAC k =
  S2N_TSW_UNHIDE_TAC THEN S2N_TSW_GPV_TAC k THEN S2N_TSW_HIDE_TAC;;
let S2N_TSW_MSG13_TAC k =
  S2N_TSW_UNHIDE_TAC THEN S2N_TSW_MSG_TAC k THEN S2N_TSW_HIDE_TAC;;

let S2N_TSW_RUN_TAC =
  S2N_RUN_TAC
   (S2N_TSW_EXEC,
    [layout "s2n_connection_get_protocol_version", S2N_TSW_GPV13_TAC;
     layout "s2n_conn_get_current_message_type", S2N_TSW_MSG13_TAC;
     layout "s2n_calculate_transcript_digest", (fun k -> S2N_TSW_DIGEST_TAC k);
     layout "s2n_hmac_digest_size_fn", (fun k -> S2N_TSW_HMAC_TAC k);
     layout "s2n_tls13_derive_secret", S2N_TSW_STOP;
     layout "s2n_derive_exporter_master_secret", S2N_TSW_STOP;
     layout "s2n_derive_resumption_master_secret", S2N_TSW_STOP]);;

(* ALLOC_PRESERVED_TAC and ALLOC_EXISTING_PRESERVED_TAC with the frame
   preserved in an empty context (the generalization steps compute the free
   variables of all the assumptions) *)
let S2N_TSW_FRAME_PRESERVES_TAC (asl,w) =
  ACCEPT_TAC(TAC_PROOF(([],w),ALLOC_FRAME_PRESERVES_TAC)) (asl,w);;

let S2N_TSW_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED_FRONT) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_TSW_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))));;

let S2N_TSW_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED_FRONT) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [S2N_TSW_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

let S2N_TSW_PREP13_TAC =
  S2N_TSW_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_TSW_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_TSW_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_TSW_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_TSW_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_TSW_PRESERVED_TAC "x21_init" `X21` THEN
  S2N_TSW_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_TSWH_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The change of AWS-LC's region along the calls: the digest (the frame of   *)
(* the digest context w), the extraction (s2n_ehs_frame) and the light calls *)
(* (evp_md_ctx_frame of the context 0).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_HF_HH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m m1 w.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m w m1
     ==> s2n_tsu_hframe_gcc13_O2 mdr kv rest m w [] m1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame;
              s2n_tsu_hframe_gcc13_O2; MEM; ALL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `kv m1 = (kv:num->int64->kex_obj option) m /\
                (rest:num->K) m1 = rest m` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `m1:num`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `ko:num->K`)) (concl th) &&
                       not(can (find_term ((=) `ko2:num->K`))
                             (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_TSW_HF_EHS = prove
 (`!(mdr:num->int64->num->byte list->bool) kv rest m m1 m2 w ks.
     s2n_tsu_hframe_gcc13_O2 mdr kv rest m w [] m1 /\
     s2n_ehs_frame_gcc13_O2 mdr kv rest m1 ks m2
     ==> s2n_tsu_hframe_gcc13_O2 mdr kv rest m w ks m2`,
  REWRITE_TAC[s2n_tsu_hframe_gcc13_O2; s2n_ehs_frame_gcc13_O2; MEM; ALL] THEN
  MESON_TAC[]);;

let S2N_TSW_HF_LIGHT = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m1 m2 m3
    w ks.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     s2n_tsu_hframe_gcc13_O2 mdr kv rest m1 w ks m2 /\
     evp_md_ctx_frame mdr ko m2 (word 0) m3
     ==> s2n_tsu_hframe_gcc13_O2 mdr kv rest m1 w ks m3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame;
              s2n_tsu_hframe_gcc13_O2; MEM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `kv m3 = (kv:num->int64->kex_obj option) m2 /\
                (rest:num->K) m3 = rest m2` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`m2:num`; `m3:num`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `ko:num->K`)) (concl th) &&
                       not(can (find_term ((=) `ko2:num->K`))
                             (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

(* The relation of AWS-LC's region now to its contents m at the start: the   *)
(* chain of the frames of the digest, the extraction and the light calls.    *)

let S2N_TSW_HFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_tsu_hframe_gcc13_O2",_),[mdr;kv;rest;m;wctx;ks;mfin]) ->
        let ths = map snd asl in
        let dec = find (fun th -> match strip_comb(concl th) with
            (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
          | _ -> false) ths in
        let hh = find (fun th -> match strip_comb(concl th) with
            (Const("evp_md_ctx_frame",_),[_;_;a;p;_]) -> a = m && p = wctx
          | _ -> false) ths in
        let rec chain th cur =
          if cur = mfin then th else
          let next = find (fun t -> match strip_comb(concl t) with
              (Const("s2n_ehs_frame_gcc13_O2",_),[_;_;_;a;_;_]) -> a = cur
            | (Const("evp_md_ctx_frame",_),[_;_;a;p;_]) ->
                a = cur && p = `word 0:int64`
            | _ -> false) ths in
          match strip_comb(concl next) with
            (Const("s2n_ehs_frame_gcc13_O2",_),[_;_;_;_;_;m']) ->
              chain (MATCH_MP S2N_TSW_HF_EHS (CONJ th next)) m'
          | (_,[_;_;_;_;m']) ->
              chain (MATCH_MP S2N_TSW_HF_LIGHT (CONJ dec (CONJ th next))) m'
          | _ -> failwith "S2N_TSW_HFRAME_TAC" in
        let th0 = MATCH_MP S2N_TSW_HF_HH (CONJ dec hh) in
        ACCEPT_TAC (chain th0 (rand(concl th0)))
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of a path through the heavy part: the postcondition as the final  *)
(* state tactic leaves it (a conjunction of the facts of the statement and   *)
(* of the registers), from the facts about the last state.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_EXISTS_TAC =
  W(fun (asl,w) ->
    let x,body = dest_exists w in
    let c1 = fst(dest_conj(snd(dest_exists body))) in
    let s = rand(lhand c1) in
    let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
    let mv = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = ka) asl))) in
    let hv = rand(rator(concl(snd(find (fun (_,th) ->
      match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s
      | _ -> false) asl)))) in
    EXISTS_TAC mv THEN EXISTS_TAC hv);;

let S2N_TSW_REGS_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC);;

(* the secrets of the state: the definition with the numerals of the type   *)
(* and the facts of the calls                                               *)

let S2N_TSW_SECRETS_TAC =
  REWRITE_TAC[s2n_tsu_secrets_gcc13_O2; s2n_tsu_ds_gcc13_O2;
              s2n_tsu_fk_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[];;

(* ALL (\blk. read .. = ..) (live h'') from the snapshot of the heap h'' *)
(* and the equation live h'' = live h' (the live blocks are the same)     *)

let S2N_TSW_ALLSNAP_TAC =
  W(fun (asl,w) ->
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),_)),Comb(Var("live",_),_))
          -> true
      | _ -> false) (map snd asl) in
    (REWRITE_TAC eqs THEN
     FIRST_ASSUM(fun th ->
       if is_alloc_snapshot(concl th)
       then ACCEPT_TAC(CONJUNCT2(REWRITE_RULE[alloc_snapshot] th))
       else NO_TAC)) THEN NO_TAC);;

let S2N_TSW_LFRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[mdr;ko;m;ps;mfin]) ->
        let ths = map snd asl in
        let rec chain cur th_acc =
          if cur = mfin then th_acc else
          let nxt = find (fun t -> match strip_comb(concl t) with
              (Const("evp_md_ctx_frame",_),[_;_;a;_;_]) -> a = cur
            | (Const("s2n_handshake_hashes_frame_gcc13_O2",_),
               [_;_;a;ps';_]) -> a = cur && ps' = ps
            | _ -> false) ths in
          let (hd_c,args) = strip_comb(concl nxt) in
          let b = last args in
          let hh =
            if fst(dest_const hd_c) = "evp_md_ctx_frame" then
              let p = el 3 args in
              let mem = EQT_ELIM(REWRITE_CONV[MEM]
                (mk_comb(mk_comb(`MEM:int64->int64 list->bool`,p),ps))) in
              MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_EVP (CONJ nxt mem)
            else nxt in
          chain b (MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_TRANS
                     (CONJ th_acc hh)) in
        ACCEPT_TAC(chain m
          (SPECL [mdr;ko;m;ps] S2N_HANDSHAKE_HASHES_FRAME_REFL))
    | _ -> NO_TAC);;

let S2N_TSW_DS_TAC =
  REWRITE_TAC[s2n_tsu_ds_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN NO_TAC;;

let S2N_TSW_POST_TAC =
  let leaf = FIRST [S2N_TSW_HFRAME_TAC; FIRST_ASSUM ACCEPT_TAC;
                    REWRITE_TAC[s2n_tcss_wiped_gcc13_O2] THEN
                    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    S2N_TSW_ALLSNAP_TAC;
                    ASM_REWRITE_TAC[] THEN NO_TAC] in
  let wiped = DISJ1_TAC THEN REPEAT CONJ_TAC THEN leaf in
  let unch = DISJ2_TAC THEN REPEAT CONJ_TAC THEN leaf in
  let heavy_exists =
    S2N_TSW_EXISTS_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; wiped; unch] in
  let light_exists =
    W(fun (asl,w) ->
      match dest_exists w with
        (x,body) when type_of x = `:num` ->
          let c1 = fst(dest_conj body) in
          let s = rand(lhand c1) in
          let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
          let mv = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                             lhand(concl th) = ka) asl))) in
          EXISTS_TAC mv THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; S2N_TSW_LFRAME_TAC]
      | (x,body) ->
          let c1 = fst(dest_conj body) in
          let s = rand c1 in
          let hv = rand(rator(concl(snd(find (fun (_,th) ->
            match concl th with
              Comb(Comb(Var("heap_repr",_),_),s') -> s' = s
            | _ -> false) asl)))) in
          EXISTS_TAC hv THEN ASM_REWRITE_TAC[]) in
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    W(fun (asl,w) ->
      if is_exists w then
        (if is_exists(snd(dest_exists w)) then heavy_exists
         else light_exists)
      else NO_TAC);
    W(fun (asl,w) ->
      if is_imp w then
        DISCH_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               FIRST_X_ASSUM(fun th ->
                 if concl th = `val(est:int32) < 2` then MP_TAC th
                 else NO_TAC) THEN
               POP_ASSUM MP_TAC THEN ARITH_TAC]
      else NO_TAC);
    (DISJ1_TAC THEN REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_TSW_SECRETS_TAC THEN NO_TAC;
            S2N_TSW_DS_TAC]) ORELSE
    (DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC);
    S2N_TSW_REGS_TAC];;

let S2N_TSW_HPOST_TAC = S2N_TSW_POST_TAC;;
let S2N_TSW_LPOST_TAC = S2N_TSW_POST_TAC;;

(* the run to the return, the final state and the postcondition, for the     *)
(* paths that return the failure of a call                                   *)

let S2N_TSW_FAILEND_TAC run =
  run THEN
  W(fun (asl,w) -> S2N_TSWH_FINAL_STATE_TAC (rand w)) THEN
  S2N_TSW_HPOST_TAC;;

(* ------------------------------------------------------------------------- *)
(* The end of a path of the light kind (no extraction of the Handshake       *)
(* Secret: the allocator keeps its blocks, and AWS-LC's region changes as   *)
(* the handshake hashes frame says).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_LEND_TAC =
  W(fun (asl,w) -> S2N_TSWH_SNAPSHOT_UPDATE_TAC (rand w)) THEN
  ENSURES_FINAL_STATE_TAC THEN S2N_TSW_LPOST_TAC;;

(* The message type and early data state from the type of the secrets *)

let S2N_TSW_STYPE0 = prove
 (`!m e. 0 = s2n_tsu_stype_gcc13_O2 m e
         ==> ~(m = 1) /\ ~(m = 15) /\ ~(m = 0 /\ (e = 1 \/ e = 3))`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let S2N_TSW_STYPE1 = prove
 (`!m e. 1 = s2n_tsu_stype_gcc13_O2 m e ==> m = 0 /\ (e = 1 \/ e = 3)`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let S2N_TSW_STYPE2 = prove
 (`!m e. 2 = s2n_tsu_stype_gcc13_O2 m e ==> m = 1`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

let S2N_TSW_STYPE3 = prove
 (`!m e. 3 = s2n_tsu_stype_gcc13_O2 m e ==> m = 15`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

(* The setup of a leaf after the case facts, up to the first state: the     *)
(* registers, the facts about the structures of the connection, the frame   *)

let S2N_TSW_NOTNULL_TAC =
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(sec:int64) = 0) /\
                ~(val(cs:int64) = 0) /\ ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_TSW_TAIL_TAC =
  S2N_TSW_NOTNULL_TAC THEN
  TRY(CONV_TAC(RAND_CONV S2N_TSWH_FRAME_SPLIT_CONV)) THEN
  S2N_TSW_ALG_FACTS_TAC THEN S2N_TSW_STACK2048_TAC THEN
  S2N_TSW_STACKX_TAC THEN S2N_TSW_HIDE_TAC THEN S2N_TSW_PREP13_TAC THEN
  S2N_TSWF_FREEZE_TAC THEN S2N_TSWC_SAVE_TAC;;

let s2n_tsw_has_stype th =
  can (find_term (fun t -> try fst(dest_const t) = "s2n_tsu_stype_gcc13_O2"
                           with Failure _ -> false)) (concl th);;

(* the common beginning of the leaves: introduction, the structures that   *)
(* the statement defines, the allocator's stack                            *)
let S2N_TSW_HEAD_TAC =
  S2N_TSW_INTRO_TAC THEN S2N_TSW_OWN_TAC THEN
  ABBREV_TAC `pol:int64 = if (override:int64) = word 0 then
                          (cpolicy:int64) else override` THEN
  ALLOC_STACK_TAC;;

(* ------------------------------------------------------------------------- *)
(* The message type: its bound (as in s2n_early_data_validate_recv_proof.ml) *)
(* and the comparisons of its low 32 bits with constants.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TSWM_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_TSWM_EQ = prove
 (`!e k. e < 2 EXP 32 /\ k < 2 EXP 32
         ==> (val(word_sub (word_zx (word e:int64):int32) (word k)) = 0 <=>
              e = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_TSWM_ZXV = prove
 (`!e. e < 2 EXP 32 ==> val(word_zx (word e:int64):int32) = e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_TSWM_HI = prove
 (`!a:int32 k. k < 2 EXP 32
     ==> ((&(val a) - &k:int = &(val(word_sub a (word k))) /\
           ~(val(word_sub a (word k)) = 0)) <=> k < val a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word k:int32`] S2N_WORD_HI_LEMMA) THEN
  SUBGOAL_THEN `val(word k:int32) = k` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT];
    REWRITE_TAC[]]);;

(* a branch on a condition c of the PC: split on c (in the form that the    *)
(* rewrites give it) unless it or its negation is an assumption, and        *)
(* resolve the PC; it fails if the PC stays conditional                     *)

let s2n_tswm_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_TSWM_CONTR_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_neg(concl th) && is_conj(dest_neg(concl th))
    then MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC
    else NO_TAC);;

let S2N_TSWM_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let c,_ = dest_cond(s2n_tswm_pc (asl,w)) in
    let c' = rhs(concl(REWRITE_CONV ths c)) in
    let known = exists (fun (_,th) -> let t = concl th in
                          t = c' || t = mk_neg c' ||
                          (is_neg c' && t = dest_neg c')) asl in
    (if known then ALL_TAC
     else ASM_CASES_TAC (if is_neg c' then dest_neg c' else c')) THEN
    TRY S2N_TSWM_CONTR_TAC THEN
    S2N_PC_TAC ths THEN
    W(fun g -> if is_cond(s2n_tswm_pc g)
               then FAIL_TAC "S2N_TSWM_BRANCH_TAC: unresolved"
               else ALL_TAC));;

(* The bound of the message type, as an assumption (k < 32 from the         *)
(* statement)                                                               *)

let S2N_TSWM_BOUND_TAC =
  SUBGOAL_THEN `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                  (val(mn:int32)) < 2 EXP 32` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_TSWM_TYPE_BOUND THEN
    FIRST_ASSUM(fun th -> if concl th = `val(mn:int32) < 32`
                          then ACCEPT_TAC th else NO_TAC);
    ALL_TAC];;

(* run to the return, resolving the branches on the message type by cases *)

let s2n_tswm_msgt = `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                (val(mn:int32))`;;

let s2n_tswm_ths asl =
  let msgt = s2n_tswm_msgt in
  let bound = snd(find (fun (_,th) ->
    concl th = mk_binop `(<):num->num->bool` msgt `2 EXP 32`) asl) in
  let eq k = MATCH_MP S2N_TSWM_EQ
               (CONJ bound (ARITH_RULE(mk_binop `(<):num->num->bool`
                  (mk_small_numeral k) `2 EXP 32`))) in
  let a = mk_comb(`word_zx:int64->int32`,mk_comb(`word:num->int64`,msgt)) in
  let hi13 = MATCH_MP (SPECL [a; `13`] S2N_TSWM_HI)
               (ARITH_RULE `13 < 2 EXP 32`) in
  let zxv = MATCH_MP S2N_TSWM_ZXV bound in
  [eq 0; eq 1; eq 13; eq 15; hi13; zxv; S2N_TSWM_EDS; WORD_ZX_ZX_32_64];;

let S2N_TSWM_RUN_TAC run =
  let rec go g =
    (run THEN
     W(fun (asl,w as g') ->
       if (try is_cond(s2n_tswm_pc g') with Failure _ -> false)
       then S2N_TSW_UNHIDE_TAC THEN
            W(fun (asl2,_) -> S2N_TSWM_BRANCH_TAC (s2n_tswm_ths asl2)) THEN
            S2N_TSW_HIDE_TAC THEN go
       else ALL_TAC)) g in
  go;;

let S2N_TSW_STYPE_LE3 = prove
 (`!m e. s2n_tsu_stype_gcc13_O2 m e <= 3`,
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_derive_resumption_master_secret (CLIENT_FINISHED).        *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_RES_TAC =
  let ex = S2N_TSW_EXEC in
  let th = S2N_TSW_REBASE2 192 1776 (S2N_TSW_EXPAND
    S2N_DERIVE_RESUMPTION_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    S2N_TSW_UNHIDE_TAC THEN
    S2N_TSW_GWINDOW_TAC 192 1776 1968 THEN
    S2N_TSW_ABOVE2_TAC 192 1776 2048 THEN
    W(fun (asl,_) ->
      let mv = S2N_TSW_KAV asl in
      S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
       (S2N_TSW_ILIST ["m",mv; "returnaddress",`read X30 s`] th) k) THEN
    ASM_CASES_TAC `est:int32 = word 3` THEN S2N_TSW_COND_TAC THEN
    S2N_TSW_HIDE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_derive_exporter_master_secret (SERVER_FINISHED), through  *)
(* the heap like the calls of s2n_tls13_derive_secret.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_EXPO_TAC =
  let ex = S2N_TSW_EXEC in
  let th0 = S2N_TSW_REBASE 1968 (S2N_TSW_EXPAND
    S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let at asl c = s2n_tsw_fact asl (vsubst [sv,`s:armstate`] c) in
    S2N_TSW_UNHIDE_TAC THEN S2N_TSW_KVFRAME_TAC THEN
    S2N_TSW_GWINDOW_TAC 224 1744 1968 THEN
    S2N_TSW_ABOVE2_TAC 224 1744 2048 THEN
    S2N_TSW_SPNONZERO_TAC 2048 [2024] THEN
    W(fun (asl,w as g) ->
      let odata = at asl `read (memory :> bytes64(word_add stackpointer
                                                 (word 2024))) s` in
      let osize = at asl `read (memory :> bytes32(word_add stackpointer
                                                 (word 2032))) s` in
      let est = at asl `read (memory :> bytes32(word_add conn
                                                (word 572))) s` in
      let sb = at asl `read (memory :> bytelist(word_add (conn:int64)
                         (word 184),EL (val(alg:int32))
                         s2n_hmac_digest_sizes_gcc13_O2)) s` in
      let hh,cc = s2n_tsw_snapshot asl in
      let mv = S2N_TSW_KAV asl in
      let ilist = S2N_TSW_ILIST
        ["out",`word_add stackpointer (word 2024):int64`;
         "odata",odata; "osize",osize; "olen",`48`; "est",est; "sb",sb;
         "m",mv; "h",hh; "cont",cc; "returnaddress",`read X30 s`] th0 in
      S2N_TSW_KEEPLIVE_TAC (S2N_TSWH_SUB_TAC (ex,th0) ilist k)) THEN
    TRY(S2N_TSW_W0X_TAC(mk_var("s"^string_of_int k,`:armstate`))) THEN
    S2N_TSW_HIDE_TAC;;

(* ------------------------------------------------------------------------- *)
(* A leaf of the proof: the run through the calls (the first call of         *)
(* s2n_tls13_derive_secret, where the type est of the extract secret is      *)
(* still the variable est, with the tactic first; the later ones, where it   *)
(* is known, as light calls), and the end of each path.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_AUTO_EXT_TAC first k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let est_v = s2n_tsw_fact asl
      (mk_comb(`read (memory :> bytes32(word_add conn (word 572)))`,sv)) in
    if est_v = `est:int32` then first k else S2N_TSW_EXTL_TAC k);;

let S2N_TSW_LEAF_RUN_TAC first =
  S2N_RUN_TAC
   (S2N_TSW_EXEC,
    [layout "s2n_connection_get_protocol_version", S2N_TSW_GPV13_TAC;
     layout "s2n_conn_get_current_message_type", S2N_TSW_MSG13_TAC;
     layout "s2n_calculate_transcript_digest", (fun k -> S2N_TSW_DIGEST_TAC k);
     layout "s2n_hmac_digest_size_fn", (fun k -> S2N_TSW_HMAC_TAC k);
     layout "s2n_derive_resumption_master_secret", S2N_TSW_RES_TAC;
     layout "s2n_derive_exporter_master_secret", S2N_TSW_EXPO_TAC;
     layout "s2n_tls13_derive_secret", S2N_TSW_AUTO_EXT_TAC first]);;

let S2N_TSW_ENDPATH_TAC =
  let tac =
    W(fun (asl,w) -> S2N_TSWH_FINAL_STATE_TAC (rand w)) THEN
    S2N_TSW_HPOST_TAC in
  tac ORELSE (S2N_TSW_UNHIDE_TAC THEN tac);;

(* the run with the resolution of the version branch after the call of      *)
(* s2n_connection_get_protocol_version *)
let S2N_TSW_LEAF_RUN2_TAC first =
  S2N_TSW_LEAF_RUN_TAC first THEN S2N_TSW_VERSION_TAC THEN
  S2N_TSW_LEAF_RUN_TAC first;;

(* ------------------------------------------------------------------------- *)
(* The leaves of the proof: the version at most TLS 1.2, and, for the        *)
(* version above, the type of the secrets (0, 1, 2, 3) with the extract      *)
(* secret type est of the connection.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_V12_TAC =
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_TSW_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_TSW_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_TSW_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_TSW_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_TSW_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_TSW_RUN_TAC THEN S2N_TSW_UNHIDE_TAC THEN S2N_TSW_VERSION_TAC THEN
  S2N_TSW_RUN_TAC THEN S2N_TSW_END12_TAC;;

(* the case c holds: rewrite with it; k continues; otherwise k' continues   *)
let s2n_tsw_split c k k' =
  ASM_CASES_TAC c THENL
   [ASM_REWRITE_TAC[] THEN S2N_TSW_RED_TAC THEN k; k'];;

(* the body of a leaf: the facts about the message from the type of the    *)
(* secrets, the bound of the message type, the first state, the run through *)
(* the calls with the tactic first for the first call of derive_secret, and *)
(* the end of the paths with fin                                            *)
let S2N_TSW_BODY first facts fin =
  S2N_TSW_HEAD_TAC THEN facts THEN S2N_TSWM_BOUND_TAC THEN
  S2N_TSW_TAIL_TAC THEN
  S2N_TSWM_RUN_TAC (S2N_TSW_LEAF_RUN2_TAC first) THEN fin;;

let S2N_TSW_ONLY_STYPE facts_th =
  FIRST_X_ASSUM(fun th ->
    if s2n_tsw_has_stype th then ASSUME_TAC (MATCH_MP facts_th th)
    else NO_TAC);;

let S2N_TSW_DROP_STYPE =
  FIRST_X_ASSUM(K ALL_TAC o check s2n_tsw_has_stype);;

let S2N_TSW_FACTS0 =
  FIRST_X_ASSUM(fun th ->
    if s2n_tsw_has_stype th then STRIP_ASSUME_TAC (MATCH_MP S2N_TSW_STYPE0 th)
    else NO_TAC);;

let S2N_TSW_FACTS1 =
  FIRST_X_ASSUM(fun th ->
    if s2n_tsw_has_stype th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_TSW_STYPE1 th))
    else NO_TAC);;

let S2N_TSW_FACTS2 = S2N_TSW_ONLY_STYPE S2N_TSW_STYPE2;;
let S2N_TSW_FACTS3 = S2N_TSW_ONLY_STYPE S2N_TSW_STYPE3;;

(* CLIENT_HELLO: the arguments of the call are 1 and 1 (eds with bit 1      *)
(* cleared, which the code tests to be 1)                                    *)
let S2N_TSW_FORCE11 tac g =
  s2n_tsw_force_args := Some(1,1);
  (try let r = tac g in s2n_tsw_force_args := None; r
   with e -> s2n_tsw_force_args := None; raise e);;

(* an impossible case: the cases of est or stype that remain contradict the *)
(* bounds (the type of the secrets is at most 3, est is at most 3)           *)
let S2N_TSW_IMPOSSIBLE_TAC pat negs =
  S2N_TSW_INTRO_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = pat then MP_TAC th else NO_TAC) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
    if concl th = t then MP_TAC th else NO_TAC)) negs THEN ARITH_TAC;;

(* est < 2 (the heavy case): the type of the secrets above est as well *)
let s2n_tsw_split_lt2 k k' =
  ASM_CASES_TAC `val(est:int32) < 2` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(est:int32) < 3` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = `val(est:int32) < 2` then MP_TAC th else NO_TAC) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_TSW_RED_TAC THEN k;
    k'];;

(* ------------------------------------------------------------------------- *)
(* The state of the handshake hashes at the return (the new conjunct of the  *)
(* postcondition, for the secrets of CLIENT_FINISHED, SERVER_HELLO and       *)
(* SERVER_FINISHED). The digest call leaves the representation of the eight  *)
(* states (the workspace consistent with the hash of the PRF, no bytes, not  *)
(* ready); the later calls do not write the struct, and their frames keep    *)
(* the relations of the digest contexts other than NULL: the representation  *)
(* is frozen on the 496 bytes of the struct after the digest call (as the    *)
(* one of the start is, S2N_TSWF_FREEZE_TAC) and rebuilt at the return from  *)
(* them and the chain of the frames of the calls.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TSW_STATE_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_CASES_TAC `ready /\ ~(alg = 0)` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_TSW_REPR_KEPT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' hs ctx bss wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[S2N_TSW_STATE_KEPT]);;

let S2N_TSW_K_REFL = prove
 (`!(mdr:num->int64->num->byte list->bool) m.
     !q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m q a bs`,
  MESON_TAC[]);;

let S2N_TSW_K_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) m1 m2 m3.
     (!q a bs. ~(q = word 0) /\ mdr m1 q a bs ==> mdr m2 q a bs) /\
     (!q a bs. ~(q = word 0) /\ mdr m2 q a bs ==> mdr m3 q a bs)
     ==> (!q a bs. ~(q = word 0) /\ mdr m1 q a bs ==> mdr m3 q a bs)`,
  MESON_TAC[]);;

let S2N_TSW_K_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m'.
     evp_md_ctx_frame mdr ko m (word 0) m'
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_TSW_K_EHS = prove
 (`!(mdr:num->int64->num->byte list->bool) kv rest m ks m'.
     s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m'
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs)`,
  REWRITE_TAC[s2n_ehs_frame_gcc13_O2] THEN MESON_TAC[]);;

let S2N_TSW_NEQ = prove
 (`~(word 4294967295:int64 = word 0)`,
  CONV_TAC(RAND_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[]);;

(* the chain of the frames of the calls from m1 to m2 in the assumptions *)
let s2n_tsw_kchain ths mdr m1 m2 =
  let rec go cur acc n =
    if cur = m2 then acc else
    if n > 12 then failwith "s2n_tsw_kchain: too long" else
    let nxt = find (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) ->
          a = cur && p = `word 0:int64` && not(b = cur)
      | (Const("s2n_ehs_frame_gcc13_O2",_),[_;_;_;a;_;b]) ->
          a = cur && not(b = cur)
      | _ -> false) ths in
    let (hd_c,args) = strip_comb(concl nxt) in
    let b = last args in
    let k = if fst(dest_const hd_c) = "evp_md_ctx_frame"
            then MATCH_MP S2N_TSW_K_EVP nxt
            else MATCH_MP S2N_TSW_K_EHS nxt in
    go b (MATCH_MP S2N_TSW_K_TRANS (CONJ acc k)) (n + 1) in
  go m1 (SPECL [mdr; m1] S2N_TSW_K_REFL) 0;;

(* the frozen facts about the 496 bytes of the struct, at the state sv *)
let S2N_TSW_THAW_AT sv =
  W(fun (asl,w) ->
    let l = vsubst [sv,`s:armstate`] `read (memory :> bytes(hs,496)) s` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl) in
    let v = rand(concl mth) in
    let frozen th =
      is_forall(concl th) &&
      (let _,bod = dest_forall(concl th) in
       is_imp bod && is_eq(lhand bod) && rand(lhand bod) = v) in
    MAP_EVERY (fun th -> ASSUME_TAC(MP (SPEC sv th) mth))
     (filter frozen (map snd asl)));;

(* the conjunct of the postcondition about the hashes *)
let s2n_tsw_is_wsconj t =
  is_imp t && is_exists(rand t) &&
  can (find_term (fun x -> is_const x &&
         fst(dest_const x) = "s2n_handshake_hashes_gcc13_O2")) t;;

(* On a path that returns -1 the conjunct is vacuous. On a path that       *)
(* returns 0 the representation after the digest, frozen on the bytes of   *)
(* the struct, is rebuilt at the return and carried over to AWS-LC's final  *)
(* region by the chain of the frames of the calls.                          *)
let S2N_TSW_WS_TAC =
  W(fun (asl,w) ->
    let sv = rand(lhand(lhand w)) in
    let ths = map snd asl in
    let x0m1 = mk_eq(mk_comb(`read X0:armstate->int64`,sv),
                     `word 4294967295:int64`) in
    match (try Some(find (fun th -> concl th = x0m1) ths)
           with Failure _ -> None) with
      Some th -> REWRITE_TAC[th; S2N_TSW_NEQ]
    | None ->
        DISCH_TAC THEN S2N_TSW_THAW_AT sv THEN
        W(fun (asl,w) ->
          let ths = map snd asl in
          let kal = mk_comb(`read (memory :> bytes(ka:int64,kl))`,sv) in
          let ka_th = find (fun th -> is_eq(concl th) &&
                                      lhand(concl th) = kal) ths in
          let mfin = rand(concl ka_th) in
          let hh = find (fun th ->
            match strip_comb(concl th) with
              (Const("s2n_handshake_hashes_gcc13_O2",_),args) ->
                last args = sv
            | _ -> false) ths in
          let hargs = snd(strip_comb(concl hh)) in
          let mdr = el 2 hargs and m1 = el 3 hargs in
          let kth = s2n_tsw_kchain ths mdr m1 mfin in
          EXISTS_TAC mfin THEN CONJ_TAC THENL
           [ACCEPT_TAC ka_th;
            ACCEPT_TAC(MATCH_MP S2N_TSW_REPR_KEPT (CONJ hh kth))]));;

(* the end of a path of a leaf with the conjunct: the final state, the     *)
(* conjunct as a fact, and the rest of the postcondition                   *)
let S2N_TSW_WS_ENDPATH_TAC =
  let tac =
    W(fun (asl,w) -> S2N_TSWH_FINAL_STATE_TAC (rand w)) THEN
    W(fun (asl,w) ->
      let nc = find s2n_tsw_is_wsconj (conjuncts w) in
      SUBGOAL_THEN nc ASSUME_TAC THENL [S2N_TSW_WS_TAC; S2N_TSW_HPOST_TAC]) in
  tac ORELSE (S2N_TSW_UNHIDE_TAC THEN tac);;

(* the digest call of such a leaf: the new state of the hashes is frozen on *)
(* the bytes of the struct (it is there on the paths where the digest      *)
(* succeeds)                                                                *)
let S2N_TSW_DIGEST_WS_TAC k =
  S2N_TSW_DIGEST_TAC k THEN TRY S2N_TSWF_FREEZE_TAC;;

let S2N_TSW_LEAF_RUN_WS_TAC first =
  S2N_RUN_TAC
   (S2N_TSW_EXEC,
    [layout "s2n_connection_get_protocol_version", S2N_TSW_GPV13_TAC;
     layout "s2n_conn_get_current_message_type", S2N_TSW_MSG13_TAC;
     layout "s2n_calculate_transcript_digest", S2N_TSW_DIGEST_WS_TAC;
     layout "s2n_hmac_digest_size_fn", (fun k -> S2N_TSW_HMAC_TAC k);
     layout "s2n_derive_resumption_master_secret", S2N_TSW_RES_TAC;
     layout "s2n_derive_exporter_master_secret", S2N_TSW_EXPO_TAC;
     layout "s2n_tls13_derive_secret", S2N_TSW_AUTO_EXT_TAC first]);;

let S2N_TSW_LEAF_RUN2_WS_TAC first =
  S2N_TSW_LEAF_RUN_WS_TAC first THEN S2N_TSW_VERSION_TAC THEN
  S2N_TSW_LEAF_RUN_WS_TAC first;;

let S2N_TSW_BODY_WS first facts fin =
  S2N_TSW_HEAD_TAC THEN facts THEN S2N_TSWM_BOUND_TAC THEN
  S2N_TSW_TAIL_TAC THEN
  S2N_TSWM_RUN_TAC (S2N_TSW_LEAF_RUN2_WS_TAC first) THEN fin;;

let S2N_TSW_LEAVES_TAC =
  let cf = `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
              (val(mn:int32)) = CLIENT_FINISHED` in
  let est_lt2 = `val(est:int32) < 2` in
  (* the leaf of the type 0: CLIENT_FINISHED, or a message without secrets *)
  let stype0 =
    s2n_tsw_split cf
      (S2N_TSW_BODY_WS S2N_TSW_EXTL_TAC S2N_TSW_DROP_STYPE
         S2N_TSW_WS_ENDPATH_TAC)
      (ASM_REWRITE_TAC[] THEN
       S2N_TSW_BODY S2N_TSW_EXTL_TAC S2N_TSW_FACTS0 S2N_TSW_LEND_TAC) in
  (* the cases of est for the types 2 and 3 *)
  let ests first_lt2 first_2 facts =
    s2n_tsw_split_lt2
      (S2N_TSW_BODY_WS first_lt2 facts S2N_TSW_WS_ENDPATH_TAC)
      (s2n_tsw_split `val(est:int32) = 2`
        (S2N_TSW_BODY_WS first_2 facts S2N_TSW_WS_ENDPATH_TAC)
        (s2n_tsw_split `val(est:int32) = 3`
          (S2N_TSW_BODY_WS S2N_TSW_EXTL_TAC facts S2N_TSW_WS_ENDPATH_TAC)
          (S2N_TSW_IMPOSSIBLE_TAC `val(est:int32) <= 3`
             [`~(val(est:int32) < 2)`; `~(val(est:int32) = 2)`;
              `~(val(est:int32) = 3)`]))) in
  (* the cases of est for the type 1 *)
  let ch =
    s2n_tsw_split `val(est:int32) = 0`
      (S2N_TSW_FORCE11
        (S2N_TSW_BODY S2N_TSW_EXTX_TAC S2N_TSW_FACTS1 S2N_TSW_ENDPATH_TAC))
      (s2n_tsw_split `val(est:int32) = 1`
        (S2N_TSW_FORCE11
          (S2N_TSW_BODY S2N_TSW_EXTL_TAC S2N_TSW_FACTS1 S2N_TSW_ENDPATH_TAC))
        (SUBGOAL_THEN `1 < val(est:int32) /\ ~(val est <= 1) /\
                       ~(val est < 1)` STRIP_ASSUME_TAC THENL
          [UNDISCH_TAC `~(val(est:int32) = 0)` THEN
           UNDISCH_TAC `~(val(est:int32) = 1)` THEN ARITH_TAC;
           ALL_TAC] THEN
         ASM_REWRITE_TAC[] THEN S2N_TSW_RED_TAC THEN
         S2N_TSW_FORCE11
           (S2N_TSW_BODY S2N_TSW_EXTL_TAC S2N_TSW_FACTS1
              S2N_TSW_ENDPATH_TAC))) in
  s2n_tsw_split `val(stype:int32) = 0` stype0
   (s2n_tsw_split `val(stype:int32) = 1` ch
     (s2n_tsw_split `val(stype:int32) = 2`
        (ests S2N_TSW_EXT_TAC S2N_TSW_EXTL_TAC S2N_TSW_FACTS2)
        (s2n_tsw_split `val(stype:int32) = 3`
          (ests S2N_TSW_EXT_TAC S2N_TSW_EXTX_TAC S2N_TSW_FACTS3)
          (S2N_TSW_INTRO_TAC THEN
           FIRST_X_ASSUM(fun th ->
             if s2n_tsw_has_stype th then MP_TAC th else NO_TAC) THEN
           MP_TAC(SPECL [`s2n_conn_message_type_gcc13_O2 sm hs12
                            (val(htype:int32)) (val(mn:int32))`;
                         `val(eds:int32)`] S2N_TSW_STYPE_LE3) THEN
           MAP_EVERY (fun t -> FIRST_ASSUM(fun th ->
             if concl th = t then MP_TAC th else NO_TAC))
            [`~(val(stype:int32) = 0)`; `~(val(stype:int32) = 1)`;
             `~(val(stype:int32) = 2)`; `~(val(stype:int32) = 3)`] THEN
           ARITH_TAC))));;

let S2N_TSW_MAIN_TAC =
  S2N_TSW_GEN_TAC THEN
  REWRITE_TAC[S2N_TSW_SUB80; ALLOC_STACK_OFFSET; WORD_ADD_0; ALLPAIRS; ALL;
              ALL_APPEND; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_CASES_TAC s2n_tsw_t13 THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `config:int64 = word 0` THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN S2N_TSW_LEAVES_TAC];
    S2N_TSW_V12_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem, and the theorem of s2n_tls13_secrets_update_spec.ml (the     *)
(* same statement without the conjunct) as its corollary.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_UPDATE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_SECRETS_UPDATE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_TSW_MAIN_TAC);;

let S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    MP_TAC(MATCH_MP
      (SPEC_ALL S2N_TLS13_SECRETS_UPDATE_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      hyp)) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
