(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_cert_verify_send_spec.ml: the cases of  *)
(* the asynchronous state (the error report, the reset of a completed        *)
(* state) and of the mode (the scheme of the role) are split before the      *)
(* simulation; the call of s2n_tls13_write_cert_verify_signature, which uses *)
(* the heap, is simulated with the tactics of utils/alloc_call.ml as in      *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml (the helpers are copies of     *)
(* those there).                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_cert_verify_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_cert_verify_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets, in the tactics of       *)
(* utils/alloc_call.ml (ALLOC_SUBSUMED_TAC, ALLOC_REBASE_TAC and             *)
(* ALLOC_FINAL_STATE_TAC, copied with that leaf).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CVS_CONTAINED_TAC =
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
    | _ -> failwith "S2N_CVS_CONTAINED_TAC");;

let S2N_CVS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_CVS_CONTAINED_TAC) in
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

let S2N_CVS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CVS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CVS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CVS_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_CVS_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CVS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CVS_SUB_NONOV = prove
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

let S2N_CVS_SUBREGION_WITH_TAC cth (a,n) =
  let r1,r2 = CONJ_PAIR S2N_CVS_SUB_NONOV in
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

let S2N_CVS_SUBREGION_TAC (b,m) (a,n) d =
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
  S2N_CVS_SUBREGION_WITH_TAC cth (a,n);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CVS_FRAME_SPLIT_CONV =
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

(* For the frames of the paths without the call (no owned regions), the     *)
(* idempotence is shown directly.                                            *)

let S2N_CVS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  if not(can (find_term (fun t -> match t with
                           Const("MAP",_) -> true | _ -> false)) tm) then
    let th = prove(mk_binop `(=):(armstate->armstate->bool)->
                                 (armstate->armstate->bool)->bool`
                     (mk_binop seq_armstate tm tm) tm,
                   REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
                   MAYCHANGE_IDEMPOT_TAC) in
    (alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th)
  else
  let sth = S2N_CVS_FRAME_SPLIT_CONV tm in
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

let S2N_CVS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CVS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CVS_FINAL_TAC sv =
  S2N_CVS_IDEMPOT_TAC THEN S2N_CVS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_CVS_STACK_BOUND = prove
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

let S2N_CVS_STACK_NORM_CONV =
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

let S2N_CVS_SNAPSHOT_TAC sv =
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

let S2N_CVS_HSIDE_TAC =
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

let S2N_CVS_SUB_TAC (execth,subth) =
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
    S2N_CVS_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CVS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CVS_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CVS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CVS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* The stack region of the statement, (word_sub sp (word sk),sk + k), which  *)
(* ALLOC_STACK_TAC splits when it is the first region of a nonoverlapping.   *)

let S2N_CVS_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

(* ------------------------------------------------------------------------- *)
(* The outcomes of s2n_tls13_write_cert_verify_signature in forms that the   *)
(* steps after the call keep: SIGN ... = sg (not sg = SIGN ...), the message *)
(* as bytes, and the handshake hashes as the fields of their hash states.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CVS_LENGTH_CV = prove
 (`!(a:int16) (s:byte list).
     LENGTH(tls_certificate_verify (a,s)) = 4 + LENGTH s`,
  REWRITE_TAC[tls_certificate_verify; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_CVS_HASHES_CONV =
  REWRITE_CONV[s2n_handshake_hashes_gcc13_O2; s2n_hash_state_gcc13_O2;
               s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] THENC
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_EQ_CONV ORELSEC NUM_LE_CONV ORELSEC
             NUM_LT_CONV) THENC
  REWRITE_CONV[];;

let S2N_CVS_WCV_THM =
  CONV_RULE S2N_CVS_HASHES_CONV
   S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CVS_OUTCOME_TAC =
  TRY(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `sg:byte list`))) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES; S2N_CVS_LENGTH_CV] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),_)
            -> true
        | _ -> false))) THEN
  ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CVS_EQ = prove
 (`(!x:int32. x = word 1 <=> val x = 1) /\
   (!x:int32. x = word 2 <=> val x = 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let wcv = S2N_CVS_SUB_TAC (ex,S2N_CVS_WCV_THM)
   [`conn:int64`; `scheme:int64`; `iana:int16`; `halg:int32`;
    `sig_alg:int32`; `mode:int32`; `cak:int64`; `pkey:int64`; `epk:int64`;
    `k:num`; `config:int64`; `cfw:int32`; `bdata:int64`; `bsize:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `hs:int64`; `sec:int64`;
    `cs:int64`; `prf:int32`; `ha:num`; `ms:(byte list)list`;
    `ctx:num->int64`; `bss:num->byte list`; `wa:num`; `wr:bool`;
    `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `mup:num->num->byte list`; `m:num`; `h:H`;
    `cont:int64#num->num`; `p1:int64`; `h1:H`; `p2:int64`; `h2:H`;
    `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `tga:int64`; `nwf:int64`; `dif:int64`;
    `rsf:int64`; `grf:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `cpf:int64`; `fcf:int64`; `psf:int64`;
    `cnf:int64`; `cff:int64`; `sif:int64`; `sgf:int64`; `smf:int64`;
    `spf:int64`; `slf:int64`; `mpf:int64`; `dsf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `pkv:num->int64->num option`; `ksz:num->int32`;
    `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  let wcv k = wcv k THEN S2N_CVS_OUTCOME_TAC in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_tls13_write_cert_verify_signature", wcv]) in
  let pcv (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = pct) asl))) in
  let rec go gl =
    (run THEN
     W(fun g ->
       if is_cond(pcv g) then
         S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64; S2N_CVS_EQ;
                    ARITH_EQ] THEN
         W(fun g -> if is_cond(pcv g)
                    then failwith "S2N_CVS: unresolved branch" else go)
       else ALL_TAC)) gl in
  let post =
    W(fun (asl,w) ->
      let sv = rand w in
      let wits =
        try
          let mv = rhs(concl(snd(find (fun (_,th) ->
            is_eq(concl th) &&
            lhs(concl th) =
            mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv)) asl))) in
          let hv = hd(mapfilter (fun (_,th) -> match concl th with
              Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),
                             _),_),_) -> hh
            | _ -> fail()) asl) in
          [mv; hv]
        with Failure _ -> [] in
      S2N_CVS_FINAL_TAC sv THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(MAP_EVERY EXISTS_TAC wits) THEN
      ASM_REWRITE_TAC[] THEN
      TRY DISJ1_TAC THEN
      TRY(MAP_EVERY EXISTS_TAC [`sg:byte list`; `rnd:num`] THEN
          REWRITE_TAC[READ_BYTELIST_EQ_BYTES; S2N_CVS_LENGTH_CV] THEN
          RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
          ASM_REWRITE_TAC[])) in
  let path =
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_CVS_SNAPSHOT_TAC `s0:armstate` THEN
    go THEN post in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `st0:int32`; `sscheme:int64`; `cscheme:int64`;
    `scheme:int64`; `iana:int16`; `halg:int32`; `sig_alg:int32`;
    `mode:int32`; `cak:int64`; `pkey:int64`; `epk:int64`; `k:num`;
    `config:int64`; `cfw:int32`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `hs:int64`; `sec:int64`; `cs:int64`;
    `prf:int32`; `ha:num`; `ms:(byte list)list`; `ctx:num->int64`;
    `bss:num->byte list`; `wa:num`; `wr:bool`; `fips:byte`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `mup:num->num->byte list`; `m:num`; `h:H`;
    `cont:int64#num->num`; `p1:int64`; `h1:H`; `p2:int64`; `h2:H`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `tga:int64`; `nwf:int64`; `dif:int64`;
    `rsf:int64`; `grf:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `cpf:int64`; `fcf:int64`; `psf:int64`;
    `cnf:int64`; `cff:int64`; `sif:int64`; `sgf:int64`; `smf:int64`;
    `spf:int64`; `slf:int64`; `mpf:int64`; `dsf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `pkv:num->int64->num option`; `ksz:num->int32`;
    `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 2992 = (sk + 2976) + 16`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  (* the handshake hashes as the fields of their hash states, which the     *)
  (* steps keep, in the forms of S2N_CVS_WCV_THM                             *)
  CONV_TAC S2N_CVS_HASHES_CONV THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 7 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN ASSUME_TAC rest) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS; ALL] o
    check (fun th -> is_conj(concl th))) THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_CVS_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL; NONOVERLAPPING_CLAUSES]) THEN
  (* The asynchronous state and the mode *)
  ASM_CASES_TAC `val(st0:int32) = 1` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `val(st0:int32) = 2` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `val(mode:int32) = 0` THEN
  (* the case in the form of the test of the code (cbnz) *)
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[VAL_EQ_0] o check (fun th ->
    concl th = `val(mode:int32) = 0` ||
    concl th = `~(val(mode:int32) = 0)`)) THEN
  (* the scheme of the role, named scheme (the argument of the callee) *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `scheme:int64`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN path);;
