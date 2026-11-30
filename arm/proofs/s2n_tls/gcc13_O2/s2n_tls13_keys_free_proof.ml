(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the two theorems of s2n_tls13_keys_free_spec.ml.                *)
(*                                                                           *)
(* S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 follows s2n_hmac_free_proof.ml (the     *)
(* stack, the frame and the calls of s2n_hash_free are handled by copies of  *)
(* its helpers, with the prefix S2N_TKF_): before each call of s2n_hash_free *)
(* the path splits on the implementation of the hash state (NULL, which ends *)
(* the function with -1, or s2n_evp_hash), and the fact that the context is  *)
(* NULL or a context is carried over the frames of the calls before it, for  *)
(* the contexts that are different from theirs (TRANSFER); at the end the    *)
(* frames of the calls made give the frame of the whole (FRAME_STEP).        *)
(*                                                                           *)
(* S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT: the error report   *)
(* for NULL keys, and otherwise the call of s2n_hmac_free for the HMAC state *)
(* of the keys with the theorem above, split on whether the four hash states *)
(* have implementations.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_generate_unsigned_cert_verify_content_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_spec.ml";;

let S2N_TKF_HMAC_FREE_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_free"];;

let S2N_TLS13_KEYS_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_keys_free"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TKF_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TKF_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TKF_CONTAINED_TAC");;

let S2N_TKF_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TKF_CONTAINED_TAC in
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

let S2N_TKF_SUBSUMED_TAC =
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
      | _ -> S2N_TKF_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TKF_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TKF_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKF_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TKF_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKF_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TKF_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TKF_FLIP (MATCH_MP S2N_TKF_SUBREGION
                         (CONJ (S2N_TKF_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TKF_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TKF_STACK_BOUND = prove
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

let S2N_TKF_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TKF_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TKF_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096 (as in                         *)
(* s2n_hmac_free_proof.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_PC_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 4096 (word pc:int64)`,
    mk_neg(mk_eq(mk_comb(`word:num->int64`,
                         mk_binop `(+):num->num->num` `pc:num` kt),
                 `word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`word pc:int64`,mk_comb(`word:num->int64`,n)))
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[WORD_ADD] THEN
      DISCH_THEN(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 4096:int64->bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The fact that a context c is NULL or a context, over the frame of a call  *)
(* on a context p different from it (unless c is NULL), until nothing new    *)
(* follows (TRANSFER_TAC); the frame of the calls made (FRAME_STEP).         *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_TRANSFER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' c.
     evp_md_ctx_frame mdr ko m p m' /\ (p = c ==> p = word 0) /\
     (c = word 0 \/ mdr m c 0 [])
     ==> (c = word 0 \/ mdr m' c 0 [])`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_TKF_TRANSFER_TAC =
  let is_ctx_disj tm =
    is_disj tm &&
    (match strip_comb(rand tm) with
       (Var("mdr",_),[_;_;_;_]) -> true | _ -> false) in
  let pass (asl,w) =
    let ths = map snd asl in
    let frames = filter (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true
      | _ -> false) ths in
    let disjs = filter (fun th -> is_ctx_disj(concl th)) ths in
    let imps = filter (fun th -> is_imp(concl th)) ths in
    let news = List.concat (map (fun fr ->
      let _,args = strip_comb(concl fr) in
      let ma = el 2 args and p = el 3 args in
      mapfilter (fun d ->
        let c = lhand(lhand(concl d)) in
        let _,dargs = strip_comb(rand(concl d)) in
        if hd dargs <> ma then fail() else
        let ith = find (fun th -> concl th =
          mk_imp(mk_eq(p,c),mk_eq(p,`word 0:int64`))) imps in
        let th = MATCH_MP S2N_TKF_TRANSFER (CONJ fr (CONJ ith d)) in
        if exists (fun t -> concl t = concl th) ths then fail() else th)
       disjs) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

let S2N_TKF_FRAME_STEP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 p ps.
     s2n_hmac_frame mdr ko m ps m1 /\ evp_md_ctx_frame mdr ko m1 p m2 /\
     MEM p ps
     ==> s2n_hmac_frame mdr ko m ps m2`,
  REWRITE_TAC[s2n_hmac_frame; evp_md_ctx_frame] THEN MESON_TAC[]);;

(* The frame of the calls from m to the last contents, for the contexts ps   *)

let S2N_TKF_HMAC_FRAME_TAC ps =
  W(fun (asl,w) ->
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,th)
      | _ -> fail()) asl in
    let rec chain m th =
      try let fr = assoc m frs in
          let _,args = strip_comb(concl fr) in
          let mth = EQT_ELIM(REWRITE_CONV[MEM] (mk_icomb(mk_icomb(
                      `MEM:int64->int64 list->bool`,el 3 args),ps))) in
          chain (el 4 args)
            (MATCH_MP S2N_TKF_FRAME_STEP (CONJ th (CONJ fr mth)))
      with Failure _ -> th in
    let th0 = ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                      `m:num`; ps] S2N_HMAC_FRAME_REFL in
    let th = chain `m:num` th0 in
    let mlast = rand(concl th) in
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    ASM_REWRITE_TAC[] THEN
    (ACCEPT_TAC th ORELSE
     (EXISTS_TAC mlast THEN ASM_REWRITE_TAC[th])));;

(* ------------------------------------------------------------------------- *)
(* The cases of a conditional assumption (a callee's postcondition).         *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* The component read (memory :> bytes64 a)                                  *)

let S2N_TKF_BYTES64 a =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,a)));;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_HF_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKF_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKF_HMAC_FRAME_TAC `[c0; c1; c2; c3]:int64 list`;
         CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
         ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 = prove
 (S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2_STMT,
  let ex = S2N_TKF_HMAC_FREE_EXEC in
  let hf = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_TKF_REBASE 64
      (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  (* The implementation and the context of the hash state at the offset of *)
  (* X0, split on the implementation                                       *)
  let ctxs = [16,(`i0:int64`,`c0:int64`); 72,(`i1:int64`,`c1:int64`);
              128,(`i2:int64`,`c2:int64`); 184,(`i3:int64`,`c3:int64`)] in
  let hf_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let x0 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                 lhand(concl th) = mk_comb(`read X0:armstate->int64`,s))
                 asl))) in
      let off = dest_small_numeral(rand(rand x0)) in
      let iv,cv = assoc off ctxs in
      let disj = mk_disj(mk_eq(iv,`word 0:int64`),
                         mk_eq(iv,`word(pc + 1017680):int64`)) in
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
                    check (fun th -> concl th = disj)) THEN
      S2N_TKF_TRANSFER_TAC THEN
      W(fun (asl,w) ->
        let ith = snd(find (fun (_,th) -> is_eq(concl th) &&
                    lhand(concl th) =
                    vsubst [s,`s:armstate`]
                      (mk_comb(S2N_TKF_BYTES64 x0,`s:armstate`))) asl) in
        hf [`read X0 s`; rand(concl ith); cv;
            `read (memory :> bytes(ka,kl)) s`; `pc:num`;
            `read X30 s`; `stackpointer:int64`; `tga:int64`; `fcf:int64`;
            `sk:num`; `ka:int64`; `kl:num`;
            `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
            `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)) in
  let run = S2N_RUN_TAC (ex, [layout "s2n_hash_free", hf_tac]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TKF_STACK_TAC 96 64 THEN S2N_TKF_SUBSTACK_TAC 96 64 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`;
    `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `fcf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL state: the result 0 at once *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_TKF_HF_END_TAC;
    ALL_TAC] THEN
  (* The four hash states, which are not NULL, with their facts *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(S2N_TKF_PC_NZ 1017680) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_TKF_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 72; 128; 184] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2;
              s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  prep THEN run THEN S2N_TKF_HF_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT.       *)
(* ------------------------------------------------------------------------- *)

(* The theorem above for the call, at the stack pointer of keys_free's       *)
(* frame, with its predicates expanded and the offsets added up              *)

let S2N_TKF_HMAC_FREE_TH =
  S2N_TKF_REBASE 96
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
       (REWRITE_RULE[s2n_tls13_keys_hstate_gcc13_O2;
                     s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL]
         S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2)));;

let S2N_TKF_KF_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKF_FRAME_TAC;
         CONV_TAC WORD_RULE;
         REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
         ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_KEYS_FREE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_free",
     (fun k -> S2N_SUBROUTINE_SIM_TAC
                 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_TKF_HMAC_FREE_TH)
                 [`word_add keys (word 160):int64`;
                  `i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`;
                  `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`;
                  `read (memory :> bytes(ka,kl)) s`; `pc:num`;
                  `read X30 s`; `stackpointer:int64`; `tga:int64`;
                  `fcf:int64`; `sk:num`; `ka:int64`; `kl:num`;
                  `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
               S2N_TKF_COND_TAC)]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TKF_STACK_TAC 112 96 THEN S2N_TKF_SUBSTACK_TAC 112 96 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`keys:int64`; `i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`;
    `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `fcf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* NULL keys: the error report *)
  ASM_CASES_TAC `keys:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_TKF_KF_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(keys:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(keys:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`keys:int64`; `592`; `160`] S2N_TKF_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2;
              s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  prep THEN run THEN S2N_TKF_KF_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contract hypotheses for s2n_tls13_keys_free of                        *)
(* s2n_tls13_generate_unsigned_cert_verify_content_spec.ml and               *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml do not follow from the *)
(* theorem: they allow two of the four hash states to have the same context, *)
(* which s2n_hmac_free would then free twice, and the contract of            *)
(* EVP_MD_CTX_free (crypto_contracts.ml) does not allow freeing a context    *)
(* that is already freed. The lemmas below show the contracts with the       *)
(* contexts that are not NULL different (s2n_tls13_keys_distinct_gcc13_O2 of *)
(* the contexts, which the theorem of s2n_tls13_keys_from_conn gives), under *)
(* the standing assumptions of their callers: DISTINCT_VARIANT is the body   *)
(* of the contract with that fact added to its antecedent.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKF_DISTINCT_VARIANT hyps defth =
  let vs,eq = strip_forall(concl defth) in
  let ivs,body = strip_forall(rand eq) in
  let a,e = dest_imp body in
  let cs = map (fun n -> find (fun v -> fst(dest_var v) = n) ivs)
               ["c0"; "c1"; "c2"; "c3"] in
  let d = mk_comb(`s2n_tls13_keys_distinct_gcc13_O2`,mk_list(cs,`:int64`)) in
  list_mk_forall(vs,mk_imp(hyps,list_mk_forall(ivs,mk_imp(mk_conj(d,a),e))));;

let S2N_TKF_CONTRACT_HYPS =
 `aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
  tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
  evp_md_ctx_free_contract fcf ea el ev sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) /\
  ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
  ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; ka,kl]`;;

let S2N_TKF_STACK_SUB = prove
 (`!(sp:int64) sk j k r.
     j <= k /\ nonoverlapping (word_sub sp (word(sk + k)),sk + k) r
     ==> nonoverlapping (word_sub sp (word(sk + j)),sk + j) r`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word(sk + k)):int64,sk + k)` THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word(sk + j))) (word_sub sp (word(sk + k))):int64 =
    word(k - j)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub a b) (word_sub a c):int64 = word_sub c b`] THEN
    SUBGOAL_THEN `sk + k = (sk + j) + (k - j)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`k - j:num`; `k - j:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC]);;

let S2N_TKF_STACK_SUB_TAC =
  let tac = MATCH_MP_TAC S2N_TKF_STACK_SUB THEN EXISTS_TAC `128` THEN
            ASM_REWRITE_TAC[ARITH] in
  tac ORELSE (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN tac);;

(* The lemma for the contract defined by defth, with the definitions hdefs   *)
(* of its hash states, the variables ivs of its implementations, if any, and *)
(* the implementations iws for the theorem (terms in the state s)            *)

let S2N_TKF_CONTRACT_TAC defth hdefs ivs iws =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   ([`keys:int64`] @ ivs @
    [`c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`; `m:num`;
     `returnaddress:int64`; `stackpointer:int64`]) THEN
  REWRITE_TAC[ALL; s2n_tls13_keys_impls_gcc13_O2;
              s2n_tls13_keys_ctxs_gcc13_O2] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN BETA_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL ([`keys:int64`] @
                map (vsubst [`s0:armstate`,`s:armstate`]) iws @
                [`c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`; `m:num`;
                 `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
                 `tga:int64`; `fcf:int64`; `sk:num`; `ka:int64`; `kl:num`;
                 `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                 `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`])
     S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_TKF_STACK_SUB_TAC; ALL_TAC] THEN
  REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s0:armstate`) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE hdefs) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV THENC
      ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV THENC
             ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s1:armstate` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `m':num` THEN
    REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_hmac_frame]) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (maychange_term o concl)) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    DISCH_TAC THEN S2N_TKF_FRAME_TAC];;

let S2N_TLS13_KEYS_FREE_CV_CONTRACT_GCC13_O2 = prove
 (S2N_TKF_DISTINCT_VARIANT S2N_TKF_CONTRACT_HYPS
    s2n_tls13_keys_free_contract_gcc13_O2,
  S2N_TKF_CONTRACT_TAC s2n_tls13_keys_free_contract_gcc13_O2
   [s2n_tls13_keys_hash_gcc13_O2; s2n_tls13_keys_state_gcc13_O2]
   [`i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`]
   [`i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`]);;

let S2N_TLS13_KEYS_FREE_SHRRT_CONTRACT_GCC13_O2 = prove
 (S2N_TKF_DISTINCT_VARIANT S2N_TKF_CONTRACT_HYPS
    s2n_shrrt_keys_free_contract_gcc13_O2,
  S2N_TKF_CONTRACT_TAC s2n_shrrt_keys_free_contract_gcc13_O2
   [s2n_shrrt_keys_hash_gcc13_O2; s2n_shrrt_keys_state_gcc13_O2] []
   (map (fun k -> mk_comb(S2N_TKF_BYTES64 (mk_comb(mk_comb(
      `word_add:int64->int64->int64`,`keys:int64`),
      mk_comb(`word:num->int64`,mk_small_numeral k))),`s:armstate`))
    [176; 232; 288; 344]));;
