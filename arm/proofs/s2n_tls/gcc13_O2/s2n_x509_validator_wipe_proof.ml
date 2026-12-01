(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the theorems of s2n_x509_validator_wipe_spec.ml: for a          *)
(* validator with no objects, the stores of the fields; with no CRL lookup   *)
(* list, splits on the store context and the chain being NULL and the calls  *)
(* of X509_STORE_CTX_free and OPENSSL_sk_pop_free_ex through the PLT with    *)
(* their contracts. The stack region has the symbolic size sk + 32, handled  *)
(* as in s2n_evp_hash_new_proof.ml (the frame tactics are copies of those    *)
(* there). The general case has the same paths, with a snapshot of the live  *)
(* blocks kept (as in utils/alloc_call.ml) and, for a CRL lookup list, the   *)
(* call of s2n_array_free through the heap (with copies of the helpers of    *)
(* s2n_array_free_proof.ml); its stack region has the size sk + 176.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_X509_VALIDATOR_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_x509_validator_wipe"; "plt_X509_STORE_CTX_free";
    "plt_OPENSSL_sk_pop_free_ex"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_XVW_SUBSUMED_TAC =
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
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_XVW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_XVW_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The chain is still a stack after the store context is freed, and the two  *)
(* frees compose (also with a NULL object, whose call is skipped).           *)
(* ------------------------------------------------------------------------- *)

let S2N_XVW_CH_KEEP = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m m' ctx ch.
     x509_frame xv xo m [ctx] m' /\ xv m ctx = SOME X509_store_ctx /\
     ~(ch = word 0) /\ (?n. xv m ch = SOME(X509_cert_stack n))
     ==> (?n. xv m' ch = SOME(X509_cert_stack n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x509_frame; MEM] THEN STRIP_TAC THEN
  EXISTS_TAC `n:num` THEN
  SUBGOAL_THEN `~(ch:int64 = ctx)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(xv:num->int64->x509_obj option) m ctx = SOME X509_store_ctx` THEN
    ASM_REWRITE_TAC[option_INJ; X509_OBJ_DISTINCT];
    ASM_MESON_TAC[]]);;

let S2N_XVW_FREE2 = prove
 (`!(xv:num->int64->x509_obj option) (xo:num->K) m m1 m2 ctx ch.
     x509_frame xv xo m [ctx] m1 /\ (~(ctx = word 0) ==> xv m1 ctx = NONE) /\
     x509_frame xv xo m1 [ch] m2 /\ (~(ch = word 0) ==> xv m2 ch = NONE)
     ==> x509_frame xv xo m [ctx; ch] m2 /\
         (~(ctx = word 0) ==> xv m2 ctx = NONE) /\
         (~(ch = word 0) ==> xv m2 ch = NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x509_frame; MEM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    DISCH_TAC THEN ASM_CASES_TAC `ctx:int64 = ch` THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A validator with no objects.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_WIPE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; WORD_ADD_0; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* A validator with no CRL lookup list.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_X509_VALIDATOR_WIPE_NO_CRL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_WIPE_GCC13_O2_EXEC in
  let ctxfree k =
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC "ctxfree" ex
     [`ctx:int64`; `read (memory :> bytes(ka,kl)) s`; `read SP s`;
      `read X30 s`] (k + 5)
  and popfree k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex [k + 1] THEN ARM_STEPS_TAC ex [k + 2] THEN
    S2N_ADRP_TAC THEN ARM_STEPS_TAC ex ((k + 3)--(k + 4)) THEN
    S2N_PLT_TAC ex (k + 4) THEN
    S2N_CALL_TAC "popfree" ex
     [`ch:int64`; `read (memory :> bytes(ka,kl)) s`; `read SP s`;
      `read X30 s`] (k + 9)
  and finish m1 m2 =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [S2N_XVW_FRAME_TAC;
      EXISTS_TAC m2 THEN
      MP_TAC(ISPECL [`xv:num->int64->x509_obj option`; `xo:num->K`; `m:num`;
                     m1; m2; `ctx:int64`; `ch:int64`] S2N_XVW_FREE2) THEN
      ASM_REWRITE_TAC[X509_FRAME_REFL] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN NO_TAC;
      CONV_TAC WORD_RULE] in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `ctx:int64`; `ch:int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `cff:int64`; `pff:int64`; `xff:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`; `xo:num->K`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              WORD_RULE `word_sub (word_add (x:int64) y) y = x`;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let cfc,rest = CONJ_PAIR rest in
    let pfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    LABEL_TAC "ctxfree" (REWRITE_RULE[x509_store_ctx_free_contract] cfc) THEN
    LABEL_TAC "popfree"
     (REWRITE_RULE[openssl_sk_pop_free_ex_contract] pfc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `ctx:int64 = word 0` THEN
  ASM_CASES_TAC `ch:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
    [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
     CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
     ALL_TAC]) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* No objects *)
    ARM_STEPS_TAC ex (1--19) THEN finish `m:num` `m:num`;
    (* Only the chain *)
    SUBGOAL_THEN `~(val(ch:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--8) THEN popfree 9 THEN
    ARM_STEPS_TAC ex (19--29) THEN finish `m:num` `m':num`;
    (* Only the store context *)
    SUBGOAL_THEN `~(val(ctx:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
    ARM_STEPS_TAC ex (13--26) THEN finish `m':num` `m':num`;
    (* Both *)
    SUBGOAL_THEN `~(val(ctx:int64) = 0) /\ ~(val(ch:int64) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
    MP_TAC(ISPECL [`xv:num->int64->x509_obj option`; `xo:num->K`; `m:num`;
                   `m':num`; `ctx:int64`; `ch:int64`] S2N_XVW_CH_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex (13--15) THEN popfree 16 THEN
    ARM_STEPS_TAC ex (26--36) THEN finish `m':num` `m'':num`]);;

(* ------------------------------------------------------------------------- *)
(* The general case: calls through the heap. The helpers of                 *)
(* s2n_array_free_proof.ml (copies of those of                               *)
(* s2n_psk_parameters_wipe_secrets_proof.ml and s2n_free_proof.ml, adapted   *)
(* from utils/alloc_call.ml), with the prefix of this file.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_XVWG_FRAME_SPLIT_CONV =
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

let S2N_XVWG_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_XVWG_FRAME_SPLIT_CONV tm in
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

let S2N_XVWG_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_XVWG_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_XVWG_STACK_BOUND = prove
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

let S2N_XVWG_STACK_NORM_CONV =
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

let S2N_XVWG_SNAPSHOT_TAC sv =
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

let S2N_XVWG_SIDE_TAC =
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

(* ------------------------------------------------------------------------- *)
(* Frames with stores into a block of the owned regions: a store of a word   *)
(* is a store of its bytes (S2N_XVWG_ASSIGNS_MEMORY_BYTES), so that          *)
(* MAYCHANGE_REGIONS_SUBSUMED applies; S2N_XVWG_SUBSUMED_TAC and             *)
(* S2N_XVWG_REBASE_TAC are ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of        *)
(* utils/alloc_call.ml with that case.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_XVWG_ASSIGNS_COMPOSE_EQ = prove
 (`!(c:(A,B)component) (d1:(B,C)component) (d2:(B,D)component).
     ASSIGNS d1 = ASSIGNS d2 ==> ASSIGNS (c :> d1) = ASSIGNS (c :> d2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`s:A`; `s':A`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d1:(B,C)component) y (read (c:(A,B)component) s)`]);
    DISCH_THEN(X_CHOOSE_THEN `y:D` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d2:(B,D)component) (y:D) (read (c:(A,B)component) s)`])] THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_XVWG_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_XVWG_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_XVWG_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_XVWG_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_XVWG_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_XVWG_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_XVWG_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_XVWG_SUBSUMED_TAC idem_th) in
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
(* Snapshots across stores into a part of a live block. The snapshot         *)
(* alloc_snapshot hr h blocks cont s is kept by a write to a range (a,k)     *)
(* contained in a live block (p,n) of h that does not overlap the blocks of  *)
(* the snapshot (S2N_XVWG_SNAPSHOT_SUBBLOCK); S2N_XVWG_SNAPSHOT_FRAME_TAC is *)
(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml with that case for the    *)
(* block in s2n_xvwg_subblock (with MEM (p,n) (live h) and ALL               *)
(* (nonoverlapping (p,n)) blocks among the assumptions), and                 *)
(* S2N_XVWG_SNAPSHOT_UPDATE_TAC, S2N_XVWG_FINAL_STATE_TAC and                *)
(* S2N_XVWG_SUB_TAC are ALLOC_SNAPSHOT_UPDATE_TAC, ALLOC_FINAL_STATE_TAC and *)
(* SUB_TAC with it.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_XVWG_SNAPSHOT_SUBBLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont p n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM (p,n) (live h) /\ ALL (nonoverlapping (p,n)) blocks
     ==> !a k. contained (a,k) (p,n)
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  (SUBGOAL_THEN `nonoverlapping (x:int64,1) (p,n)` MP_TAC THENL
   [FIRST
     [FIRST_X_ASSUM(MP_TAC o SPEC `(p:int64,n:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          concl th = `ALL (nonoverlapping (x:int64,1))
                          ((live:H->(int64#num)list) h)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (nonoverlapping (p:int64,n:num)) blocks` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MESON_TAC[NONOVERLAPPING_SYM]];
    DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(p:int64,n:num)` THEN ASM_REWRITE_TAC[]]));;

(* contained (word_add ad x,k) (ad,n) from val x + k <= n                    *)

let S2N_XVWG_CONTAINED_OFFSET = prove
 (`!(ad:int64) x k n. val x + k <= n ==> contained (word_add ad x,k) (ad,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add (ad:int64) x) ad = x`]);;

let S2N_XVWG_CONTAINED_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_XVWG_CONTAINED_OFFSET THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  W(fun (asl,w) ->
    let facts = filter (fun th -> let c = concl th in
                          (is_binary "<=" c || is_binary "<" c) &&
                          type_of(lhand c) = `:num` &&
                          not(can (find_term (fun t -> match t with
                                Const(n,_) -> mem n ["read"; "word"]
                              | _ -> false)) c)) (map snd asl) in
    MAP_EVERY MP_TAC facts THEN
    SIMP_TAC[MOD_LT; ARITH_RULE
     `a + 24 <= n /\ n < 2 EXP 32 ==> a < 2 EXP 64 /\ a + 16 < 2 EXP 64`] THEN
    ARITH_TAC);;

let s2n_xvwg_subblock = ref (None:term option);;

let S2N_XVWG_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let sub_tac =
      match !s2n_xvwg_subblock with
        None -> NO_TAC
      | Some pn ->
         (fun (asl,w as g) ->
           let hh = rand(rator(rator(rator snap)))
           and bl = rand(rator(rator snap))
           and lv = rand(rator(rator(concl model_th))) in
           let memt = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                      pn),mk_comb(lv,hh))
           and dist = mk_comb(mk_comb(`ALL:(int64#num->bool)->
                                           (int64#num)list->bool`,
                                      mk_comb(`nonoverlapping:int64#num->
                                                int64#num->bool`,pn)),bl) in
           let mth = snd(find (fun (_,th) -> aconv (concl th) memt) asl)
           and dth = snd(find (fun (_,th) -> aconv (concl th) dist) asl) in
           let subth = MATCH_MP
             (ISPECL [regions] S2N_XVWG_SNAPSHOT_SUBBLOCK)
             (CONJ model_th (CONJ blocks_th (CONJ mth dth))) in
           (MATCH_MP_TAC subth THEN S2N_XVWG_CONTAINED_TAC) g) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_leaf_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE sub_tac in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_leaf_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_leaf_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_XVWG_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_XVWG_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_XVWG_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_XVWG_FINAL_STATE_TAC sv =
  S2N_XVWG_IDEMPOT_TAC THEN
  S2N_XVWG_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_XVWG_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;
(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_XVWG_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_XVWG_IDEMPOT_TAC THEN
    S2N_XVWG_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_XVWG_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_XVWG_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_XVWG_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_XVWG_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_XVWG_SUB_TAC = S2N_XVWG_SUB_HOOK_TAC ALL_TAC;;

let S2N_XVWG_ALL_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_XVWG_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  DEPTH_CONV(val_word ORELSEC NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
             NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC
             NUM_ADD_CONV);;

let S2N_XVWG_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_XVWG_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_XVWG_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

let S2N_XVWG_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The general case. The theorem of s2n_array_free for the stack pointer     *)
(* stackpointer + 144 of the call, and the setup of the paths: the stack,    *)
(* the preserved registers, and at the start the snapshot of the live blocks *)
(* kept (with, for a CRL lookup list, its block apart from the others).      *)
(* ------------------------------------------------------------------------- *)

let S2N_XVWG_AF_TH =
  S2N_XVWG_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_XVWG_STACK_NORM_CONV)
     (S2N_XVWG_SPEC_RULE
       ["stackpointer", `word_add stackpointer (word 144):int64`]
       S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_XVWG_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 176):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_XVWG_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_XVWG_HEAP_TAC =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl0:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_XVWG_ALL_SUB THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (crl:int64,32)) regions` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(crl:int64,32)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (crl:int64,32)) regions` THEN
  S2N_XVWG_SNAPSHOT_TAC `s0:armstate`;;

(* The stack of the AWS-LC functions, which the simulation writes as        *)
(* word_add stackpointer (word_sub (word 144) (word sk)), in the form that   *)
(* the frame tactics compare with the stack region; the frame at the end of  *)
(* a path with no call through the heap (S2N_XVWG_FRAME_TAC for frames with *)
(* the owned regions); and, at the start of a path, the alignment of the     *)
(* stack pointer of the calls and the facts about ctx and ch that hold.      *)

let S2N_XVWG_STACK_SWAP = WORD_RULE
  `!x:int64 k. word_add x (word_sub (word 144) (word k)) =
               word_add (word_sub x (word k)) (word 144)`;;

let S2N_XVWG_SWAP_FRAME_TAC =
  W(fun (asl,w) -> let sv = rand w in
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[S2N_XVWG_STACK_SWAP] o
      check (is_frame_between `s0:armstate` sv)));;

let S2N_XVWG_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let f = rator(rator w) in
    let idem_th = S2N_XVWG_FRAME_IDEMPOT_RULE f in
    FIRST_ASSUM
     (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
    REWRITE_TAC[ETA_AX] THEN S2N_XVWG_SUBSUMED_TAC idem_th);;

let S2N_XVWG_PATH_TAC =
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 144):int64)`
  ASSUME_TAC THENL [ALIGNED_WORD_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th -> match concl th with
    Comb(Comb(Const("\\/",_),(Comb(Comb(Const("=",_),x),_) as c)),d)
      when x = `ctx:int64` || x = `ch:int64` ->
        W(fun (asl,w) ->
          if exists (fun (_,a) -> concl a = mk_neg c) asl
          then ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg c)] th)
          else NO_TAC)
    | _ -> NO_TAC));;

let S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_WIPE_GCC13_O2_EXEC in
  let ctxfree k =
    ARM_STEPS_TAC ex [k] THEN S2N_PLT_TAC ex k THEN
    S2N_CALL_TAC "ctxfree" ex
     [`ctx:int64`; `read (memory :> bytes(ka,kl)) s`; `read SP s`;
      `read X30 s`] (k + 5)
  and popfree k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex [k + 1] THEN ARM_STEPS_TAC ex [k + 2] THEN
    S2N_ADRP_TAC THEN ARM_STEPS_TAC ex ((k + 3)--(k + 4)) THEN
    S2N_PLT_TAC ex (k + 4) THEN
    S2N_CALL_TAC "popfree" ex
     [`ch:int64`; `read (memory :> bytes(ka,kl)) s`; `read SP s`;
      `read X30 s`] (k + 9)
  and afree k =
    S2N_XVWG_SWAP_FRAME_TAC THEN
    S2N_XVWG_SUB_TAC (ex, S2N_XVWG_AF_TH)
     [`crl:int64`; `v:num`; `h:H`; `cont:int64#num->num`; `hf:H`; `pc:num`;
      `read X30 s`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k
  and xframe m1 m2 =
    EXISTS_TAC m2 THEN
    MP_TAC(ISPECL [`xv:num->int64->x509_obj option`; `xo:num->K`; `m:num`;
                   m1; m2; `ctx:int64`; `ch:int64`] S2N_XVW_FREE2) THEN
    ASM_REWRITE_TAC[X509_FRAME_REFL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN NO_TAC in
  let finish0 m1 m2 =
    W(fun (asl,w) -> S2N_XVWG_SNAPSHOT_UPDATE_TAC (rand w)) THEN
    S2N_XVWG_SWAP_FRAME_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_XVW_FRAME_TAC; S2N_XVWG_FRAME_TAC; xframe m1 m2;
           CONV_TAC WORD_RULE]
  and finish1 m1 m2 =
    W(fun (asl,w) -> S2N_XVWG_FINAL_STATE_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [xframe m1 m2; CONV_TAC WORD_RULE] in
  let splits =
    ASM_CASES_TAC `ctx:int64 = word 0` THEN
    ASM_CASES_TAC `ch:int64 = word 0` THEN
    ASM_REWRITE_TAC[] in
  let nz_ch =
    SUBGOAL_THEN `~(val(ch:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]
  and nz_ctx =
    SUBGOAL_THEN `~(val(ctx:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]
  and keep =
    MP_TAC(ISPECL [`xv:num->int64->x509_obj option`; `xo:num->K`; `m:num`;
                   `m':num`; `ctx:int64`; `ch:int64`] S2N_XVW_CH_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `ctx:int64`; `ch:int64`; `crl:int64`; `v:num`;
    `m:num`; `h:H`; `cont:int64#num->num`; `h':H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `cff:int64`; `pff:int64`; `xff:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`; `xo:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `tga:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS; WORD_ADD_0] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let cfc,rest = CONJ_PAIR rest in
    let pfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN
    LABEL_TAC "ctxfree" (REWRITE_RULE[x509_store_ctx_free_contract] cfc) THEN
    LABEL_TAC "popfree"
     (REWRITE_RULE[openssl_sk_pop_free_ex_contract] pfc) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (fun g -> s2n_xvwg_subblock := None; ALL_TAC g) THEN
  ASM_CASES_TAC `crl:int64 = word 0` THENL
   [(* No CRL lookup list: the paths of the _NO_CRL case *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `h':H`) o
      REWRITE_RULE[ASSUME `crl:int64 = word 0`]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    splits THEN S2N_XVWG_PREP_TAC THEN
    S2N_XVWG_SNAPSHOT_TAC `s0:armstate` THENL
     [(* No objects *)
      S2N_XVWG_PATH_TAC THEN
      ARM_STEPS_TAC ex (1--19) THEN finish0 `m:num` `m:num`;
      (* Only the chain *)
      S2N_XVWG_PATH_TAC THEN
      nz_ch THEN ARM_STEPS_TAC ex (1--8) THEN popfree 9 THEN
      ARM_STEPS_TAC ex (19--29) THEN finish0 `m:num` `m':num`;
      (* Only the store context *)
      S2N_XVWG_PATH_TAC THEN
      nz_ctx THEN ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
      ARM_STEPS_TAC ex (13--26) THEN finish0 `m':num` `m':num`;
      (* Both *)
      S2N_XVWG_PATH_TAC THEN
      nz_ctx THEN nz_ch THEN ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
      keep THEN ARM_STEPS_TAC ex (13--15) THEN popfree 16 THEN
      ARM_STEPS_TAC ex (26--36) THEN finish0 `m':num` `m'':num`];
    ALL_TAC] THEN
  (* A CRL lookup list: the same paths, then the call of s2n_array_free *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `h':H`)) THEN
  REWRITE_TAC[ASSUME `~(crl:int64 = word 0)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `hf = if s2n_blobv_data v = word 0 then (free:H->int64->H) h crl
                   else free (free h (s2n_blobv_data v)) crl` THEN
  REWRITE_TAC[ASSUME `~(crl:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(crl:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(crl:int64 = word 0)`] THEN STRIP_TAC THEN
  ABBREV_TAC `bl0 = FILTER (\(q,n). ~(q = crl) /\ ~(q = s2n_blobv_data v))
                           ((live:H->(int64#num)list) h)` THEN
  SUBGOAL_THEN
   `!x. MEM x bl0 ==> MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(crl:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  splits THEN S2N_XVWG_PREP_TAC THEN S2N_XVWG_HEAP_TAC THENL
   [(* No objects *)
    S2N_XVWG_PATH_TAC THEN
    ARM_STEPS_TAC ex (1--16) THEN afree 17 THEN
    ARM_STEPS_TAC ex (18--23) THEN finish1 `m:num` `m:num`;
    (* Only the chain *)
    S2N_XVWG_PATH_TAC THEN
    nz_ch THEN ARM_STEPS_TAC ex (1--8) THEN popfree 9 THEN
    ARM_STEPS_TAC ex (19--26) THEN afree 27 THEN
    ARM_STEPS_TAC ex (28--33) THEN finish1 `m:num` `m':num`;
    (* Only the store context *)
    S2N_XVWG_PATH_TAC THEN
    nz_ctx THEN ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
    ARM_STEPS_TAC ex (13--23) THEN afree 24 THEN
    ARM_STEPS_TAC ex (25--30) THEN finish1 `m':num` `m':num`;
    (* Both *)
    S2N_XVWG_PATH_TAC THEN
    nz_ctx THEN nz_ch THEN ARM_STEPS_TAC ex (1--6) THEN ctxfree 7 THEN
    keep THEN ARM_STEPS_TAC ex (13--15) THEN popfree 16 THEN
    ARM_STEPS_TAC ex (26--33) THEN afree 34 THEN
    ARM_STEPS_TAC ex (35--40) THEN finish1 `m':num` `m'':num`]);;
