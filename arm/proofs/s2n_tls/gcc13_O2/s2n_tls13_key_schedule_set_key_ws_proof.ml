(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_key_schedule_set_key_ws_spec.ml: that   *)
(* of s2n_tls13_key_schedule_set_key_proof.ml with the decoders pkv and kv   *)
(* of the private keys and the key exchange objects of AWS-LC carried to     *)
(* the end. Split on the NULL tests of the connection, its crypto            *)
(* parameters and cipher (the NULL paths of                                  *)
(* s2n_tls13_key_schedule_get_keying_material), on the mode md (1 or 0,      *)
(* substituted, which selects the frame of the fields of md) and on the      *)
(* mode of the connection; each path runs to its end, through the callback   *)
(* where it is reached (its contract), and the objects of AWS-LC at the end  *)
(* come from the frames of the keying material (ko is kept) and of the       *)
(* callback (ko' is kept) through the ties of the two views and those of     *)
(* pkv and kv (the lemmas WORLD1 and WORLD2). Last, the statement of         *)
(* s2n_tls13_key_schedule_set_key_spec.ml as a corollary: pkv and kv the     *)
(* functions with the value NONE make the four new ties true, and the two    *)
(* new conjuncts of the postcondition are dropped.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_key_schedule_set_key"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (as in s2n_hmac_new_proof.ml).          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TKW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TKW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TKW_CONTAINED_TAC");;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKW_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TKW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKW_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TKW_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TKW_FLIP (MATCH_MP S2N_TKW_SUBREGION
                         (CONJ (S2N_TKW_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TKW_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TKW_STACK_BOUND = prove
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

let S2N_TKW_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TKW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TKW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption (a callee's postcondition).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TKW_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement (the callback): its window          *)
(* (word_sub (word_add stackpointer (word j)) (word sk),sk + l) (NORM), and  *)
(* the facts about the window (GWINDOW_TAC) and about the frame of the       *)
(* caller above it (ABOVE2_TAC), as in s2n_custom_hkdf_extract_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TKW_GWINDOW = prove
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

let S2N_TKW_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TKW_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TKW_FLIP (MATCH_MP th (S2N_TKW_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TKW_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TKW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC (mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral k))
        `2 EXP 64`) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV THENC
                       DEPTH_CONV NUM_SUB_CONV)) THEN
    DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The fact read wr s = v for a 32-bit register (WREG); the state of a       *)
(* postcondition; a 64-bit read of the frame; the removal of the facts       *)
(* about a callee's window after its call (DROP).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TKW_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_TKW_POST_STATE" | s::_ -> s;;

let S2N_TKW_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* Remove the facts about a callee's stack window after its call (stores     *)
(* check each memory fact against every fact of disjointness)                *)

let S2N_TKW_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* Frame subsumption for frames whose leaves have a length bounded by an     *)
(* assumption (as in s2n_tls13_key_schedule_get_keying_material_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_LEAF2_TAC =
  let cont_tac =
    S2N_TKW_CONTAINED_TAC ORELSE
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) when a = b ->
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN
          REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           FIRST_ASSUM(fun th ->
             if concl th = mk_neg(mk_binop `(<):num->num->bool` n m)
             then MP_TAC th THEN ARITH_TAC else NO_TAC))
      | _ -> NO_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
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

let S2N_TKW_SUBSUMED2_TAC =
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
      | _ -> S2N_TKW_LEAF2_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* ------------------------------------------------------------------------- *)
(* Zero extensions (as in s2n_server_hello_write_message_proof.ml).          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_TKW_ZX_CONV =
  SIMP_CONV[S2N_TKW_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_TKW_ZX_NORM_TAC =
  let is_zz t = match t with
      Comb(Const("word_zx",_),Comb(Const("word_zx",_),_)) -> true
    | _ -> false in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && can (find_term is_zz) (rand(concl th))
    then CONV_RULE(RAND_CONV S2N_TKW_ZX_CONV) th else th);;

let S2N_TKW_ZX8V = prove
 (`!k:byte. val(word_zx k:int32) = val k`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC: the digest frame of the keying material and the    *)
(* AEAD frame of the callback composed through the ties of the two views.    *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_WORLD1 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option)
    (kv:num->int64->kex_obj option) m m1.
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> pkv m1 = pkv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> kv m1 = kv m2) /\
     evp_md_ctx_frame mdr ko m (word 0) m1
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
         aeadv m1 = aeadv m /\ blkv m1 = blkv m /\ cipv m1 = cipv m /\
         pkv m1 = pkv m /\ kv m1 = kv m`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_TKW_WORLD2 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option)
    (kv:num->int64->kex_obj option) (ko':num->L) m m1 m2 actx.
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> pkv m1 = pkv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> kv m1 = kv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> pkv m1 = pkv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> kv m1 = kv m2) /\
     evp_md_ctx_frame mdr ko m (word 0) m1 /\
     aead_frame aeadv blkv cipv ko' m1 {actx} {} {} m2
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         (!p. ~(p = actx) ==> aeadv m2 p = aeadv m p) /\
         blkv m2 = blkv m /\ cipv m2 = cipv m /\
         pkv m2 = pkv m /\ kv m2 = kv m`,
  REWRITE_TAC[evp_md_ctx_frame; aead_frame; IN_SING; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(aeadv:num->int64->(num#byte list)option) m1 = aeadv m /\
    (blkv:num->int64->num option) m1 = blkv m /\
    (cipv:num->int64->C option) m1 = cipv m /\
    (mdr:num->int64->num->byte list->bool) m2 = mdr m1 /\
    (pkv:num->int64->num option) m1 = pkv m /\
    (kv:num->int64->kex_obj option) m1 = kv m /\
    pkv m2 = pkv m1 /\ kv m2 = kv m1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* The 8 bytes of a zeroed region as a 64-bit word                           *)

let S2N_TKW_ZERO8 = prove
 (`!(a:int64) s. read (memory :> bytes(a,8)) s = 0
                 ==> read (memory :> bytes64 a) s = word 0`,
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the callees for the stack pointers of their calls.        *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_AT1664 th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = `word_add stackpointer (word 1664):int64` in
  GENL vs (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV)
            (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKW_BI_TH =
  S2N_TKW_AT1664 S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TKW_GSC_TH =
  S2N_TKW_AT1664
    S2N_CONNECTION_GET_SECURE_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* s2n_connection_get_sequence_number for the mode mdv (word 1 or word 0)    *)

let S2N_TKW_SEQ_TH mdv =
  let th = S2N_TKW_AT1664
   S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let mv = find (fun v -> fst(dest_var v) = "md") vs in
  GENL (filter ((<>) mv) vs)
   (REWRITE_RULE[ARITH_EQ]
     (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)
       (INST [mdv,mv] (SPEC_ALL th))));;

let S2N_TKW_BZ_TH =
  let th = S2N_TKW_AT1664 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let th1 = INST [`word 8:int32`,`size:int32`;
                  `word 0:int32`,`allocated:int32`]
                 (SPEC_ALL th) in
  let th2 = CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      DEPTH_CONV NUM_MAX_CONV) th1 in
  GENL (filter (fun v -> not(mem (fst(dest_var v)) ["size"; "allocated"])) vs)
       th2;;

(* s2n_tls13_key_schedule_get_keying_material for the blobs of the frame:    *)
(* the key buffer of 48 bytes and the IV of 12 bytes; the sums of numerals   *)
(* in its addresses folded, as in the assumptions                            *)

let S2N_TKW_GKM_TH =
  let th = S2N_TKW_REBASE 1664
   S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let vs = fst(strip_forall(concl th)) in
  let kv = find (fun v -> fst(dest_var v) = "ksize") vs
  and iv = find (fun v -> fst(dest_var v) = "isize") vs in
  GENL (filter (fun v -> v <> kv && v <> iv) vs)
   (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
              DEPTH_CONV NUM_ADD_CONV)
     (INST [`word 48:int32`,kv; `word 12:int32`,iv] (SPEC_ALL th)));;

(* The callback, from its contract (an assumption), for the stack pointer of *)
(* the call: its window is (stackpointer + 1632 - sk, sk + 32)               *)

let S2N_TKW_CB_TH cth =
  let th0 = REWRITE_RULE[s2n_tls13_set_key_cb_contract_gcc13_O2] cth in
  let vs = fst(strip_forall(concl th0)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let th1 = INST [`word_add stackpointer (word(1632 + 32)):int64`,spv]
                 (SPEC_ALL th0) in
  GENL (filter ((<>) spv) vs)
       (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[S2N_TKW_NORM] th1));;

(* ------------------------------------------------------------------------- *)
(* Registers, ghosts and the hypotheses discharged as the cases are split    *)
(* (as in s2n_tls13_key_schedule_get_keying_material_proof.ml).              *)
(* ------------------------------------------------------------------------- *)

(* The 32-bit argument in the register wr (read W1 or read W2) at s0 as the  *)
(* zero extension of the ghost x of the 64-bit register                      *)

let S2N_TKW_WGHOST_TAC wr w x =
  let l = mk_comb(wr,`s0:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`word_zx:int64->int32`,x),w)) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = l)) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && rand(concl th) = x
                          then REWRITE_TAC[WREG_EXPAND_CLAUSES;
                                 READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                                 th]
                          else NO_TAC) THEN
    MESON_TAC[];
    ALL_TAC];;

let S2N_TKW_DISCH_TAC =
  let decided asl a =
    forall (fun c -> exists (fun (_,th) -> concl th = c) asl) (conjuncts a) in
  let rec tac (asl,w) =
    try let th = snd(find (fun (_,th) ->
          is_imp(concl th) &&
          (let a = lhand(concl th) in
           forall (fun c -> is_neg c && is_eq(dest_neg c) &&
                            rand(dest_neg c) = `word 0:int64`)
                  (conjuncts a) &&
           decided asl a)) asl) in
        let thc c = snd(find (fun (_,t) -> concl t = c) asl) in
        let ath = end_itlist CONJ (map thc (conjuncts(lhand(concl th)))) in
        (UNDISCH_THEN (concl th) (fun th ->
           STRIP_ASSUME_TAC(MP th ath)) THEN tac) (asl,w)
    with Failure _ -> ALL_TAC (asl,w) in
  tac;;

let S2N_TKW_FLIP_STACK_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          ASSUME_TAC(S2N_TKW_FLIP th)
      | _ -> ALL_TAC) ths);;

let S2N_TKW_VAL_TAC p =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The run of a path for the mode mdv (md itself on the NULL paths), with    *)
(* the calls; the callback (through BLR, at an address that is not in the    *)
(* image) is simulated where the run stops at it (CB_TAC).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_VALUE asl c s =
  let l = mk_comb(c,s) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                      asl)));;

let S2N_TKW_ZERO8_TAC =
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP S2N_TKW_ZERO8 th) with Failure _ -> ALL_TAC)
    ths);;

let S2N_TKW_RUN_TAC mdv =
  let ex = S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let aws = [`sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let ivb = `word_add stackpointer (word 1736):int64`
  and keyb = `word_add stackpointer (word 1760):int64`
  and seqb = `word_add stackpointer (word 1784):int64`
  and buf = `word_add stackpointer (word 1808):int64` in
  let bi_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let x0 = S2N_TKW_VALUE asl `read X0:armstate->int64` s in
      let sz = if x0 = ivb then `word 12:int32` else `word 48:int32` in
      S2N_TKW_WREG_TAC `read W2` sz THEN
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKW_BI_TH)
       [x0; `read X1 s`; sz; `pc:num`; `read X30 s`;
        `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k THEN
      REPEAT S2N_TKW_COND_TAC)
  and gkm_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let idata = S2N_TKW_VALUE asl
        (S2N_TKW_BYTES64_COMP `stackpointer:int64` 1736) s in
      S2N_TKW_WREG_TAC `read W1` `ty:int32` THEN
      S2N_TKW_WREG_TAC `read W2` mdv THEN
      S2N_TKW_STACK_TAC 1856 1664 THEN S2N_TKW_SUBSTACK_TAC 1856 1664 THEN
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKW_GKM_TH)
       ([`conn:int64`; `ty:int32`; mdv; ivb; keyb; `sec:int64`;
         `cs:int64`; `ra:int64`; `ciph:int64`; `prf:int32`; `kms:byte`;
         `est:int32`; `slot:int64`; `sv:byte list`; buf; idata;
         `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`;
         `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
         `stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
         `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
         `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`] @ aws) k THEN
      S2N_TKW_DROP_TAC `word_sub (stackpointer:int64) (word sk),sk + 1664`
      THEN REPEAT S2N_TKW_COND_TAC THEN S2N_TKW_ZX_NORM_TAC)
  and gsc_tac k =
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKW_GSC_TH)
     [`conn:int64`; `word_add stackpointer (word 1728):int64`;
      `sec:int64`; `cs:int64`; `ra:int64`; `ciph:int64`; `pc:num`;
      `read X30 s`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k THEN
    REPEAT S2N_TKW_COND_TAC
  and seq_tac k =
    S2N_TKW_WREG_TAC `read W1` mdv THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKW_SEQ_TH mdv)
     [`conn:int64`; seqb; `sec:int64`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] k THEN
    REPEAT S2N_TKW_COND_TAC
  and bz_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let data = S2N_TKW_VALUE asl
        (S2N_TKW_BYTES64_COMP `stackpointer:int64` 1784) s in
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKW_BZ_TH)
       [seqb; data; `pc:num`; `read X30 s`; `stackpointer:int64`;
        `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
      REPEAT S2N_TKW_COND_TAC THEN S2N_TKW_ZERO8_TAC) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bi_tac;
    layout "s2n_tls13_key_schedule_get_keying_material", gkm_tac;
    layout "s2n_connection_get_secure_cipher", gsc_tac;
    layout "s2n_connection_get_sequence_number", seq_tac;
    layout "s2n_blob_zero", bz_tac]);;

(* ------------------------------------------------------------------------- *)
(* The callback at the current PC f (fenc or fdec), from its contract among  *)
(* the assumptions, for the key blob of the frame: the facts about its       *)
(* window first, and the AEAD context (still one) in the memory of AWS-LC    *)
(* after the keying material (WORLD1).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_IS_TIE n c th =
  is_forall(concl th) &&
  (let _,b = strip_forall(concl th) in
   is_imp b && is_eq(lhand b) &&
   (match lhand(lhand b) with
      Comb(Var(n',_),_) -> n' = n | _ -> false) &&
   (let r = rand b in
    let r1 = if is_conj r then lhand r else r in
    is_eq r1 &&
    (match lhand r1 with
       Comb(Var(c',_),_) -> c' = c | _ -> false)));;

let S2N_TKW_IS_EVP th =
  match strip_comb(concl th) with
    (Const("evp_md_ctx_frame",_),[_;_;a;_;_]) -> a = `m:num`
  | _ -> false;;

let S2N_TKW_KDATA_TAC =
  let buf = `word_add stackpointer (word 1808):int64` in
  let win = `word_sub (word_add stackpointer (word 1632)) (word sk):int64,
             sk + 32` in
  let mk_no a b = mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  a),b) in
  MAP_EVERY (fun r ->
    SUBGOAL_THEN (mk_no (mk_pair(buf,`val(kms:byte)`)) r) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_TKW_SUBREGION THEN EXISTS_TAC `48` THEN
      ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      ALL_TAC]) [win; `ka:int64,kl:num`];;

let S2N_TKW_CB_TAC =
  let ex = S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let s = rand w in
    let sn = fst(dest_var s) in
    let k = int_of_string(String.sub sn 1 (String.length sn - 1)) + 1 in
    let f = S2N_TKW_VALUE asl `read PC:armstate->int64` s in
    let keyp = S2N_TKW_VALUE asl `read X0:armstate->int64` s in
    let ths = map snd asl in
    let cth = find (fun th -> match strip_comb(concl th) with
        (Const("s2n_tls13_set_key_cb_contract_gcc13_O2",_),f'::_) -> f' = f
      | _ -> false) ths in
    let actx = S2N_TKW_VALUE asl
      (mk_comb(`read:(armstate,int64)component->armstate->int64`,
         mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                             (int64->byte,int64)component->
                             (armstate,int64)component`,`memory`),
           mk_comb(`bytes64:int64->(int64->byte,int64)component`,
             rhs(concl(NORMALIZE_RELATIVE_ADDRESS_CONV
               (mk_comb(mk_comb(`word_add:int64->int64->int64`,keyp),
                        `word 8:int64`)))))))) s in
    let evp = find S2N_TKW_IS_EVP ths
    and l1 = find (S2N_TKW_IS_TIE "ko" "aeadv") ths
    and lp1 = find (S2N_TKW_IS_TIE "ko" "pkv") ths
    and lk1 = find (S2N_TKW_IS_TIE "ko" "kv") ths in
    let w1 = MATCH_MP S2N_TKW_WORLD1 (end_itlist CONJ [l1; lp1; lk1; evp]) in
    let eq = el 1 (CONJUNCTS w1) in
    let hyp = find (fun th -> match concl th with
        Comb(Const("~",_),
             Comb(Comb(Const("=",_),
                       Comb(Comb(Var("aeadv",_),Var("m",_)),a)),_)) ->
          a = actx
      | _ -> false) ths in
    let th0 = S2N_TKW_CB_TH cth in
    let vs = fst(strip_forall(concl th0)) in
    let kv = find (fun v -> fst(dest_var v) = "ksize") vs in
    let th1 = GENL (filter ((<>) kv) vs)
      (REWRITE_RULE[S2N_TKW_ZX8V]
        (INST [`word_zx(kms:byte):int32`,kv] (SPEC_ALL th0))) in
    ASSUME_TAC(REWRITE_RULE[GSYM eq] hyp) THEN
    S2N_TKW_GWINDOW_TAC 1632 32 1856 THEN
    S2N_TKW_ABOVE2_TAC 1632 32 1856 THEN
    S2N_TKW_KDATA_TAC THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,th1)
     [keyp; `word_add stackpointer (word 1760):int64`; actx;
      `word_add stackpointer (word 1808):int64`;
      `tls_hkdf_expand_label
         (s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list)
            (val(prf:int32)))
         (s2n_hmac_block_gcc13_O2 (val prf)) hl (sv:byte list)
         (tls_ascii "key") [] (val(kms:byte))`;
      `read (memory :> bytes(ka,kl)) s`; `read X30 s`] k THEN
    S2N_TKW_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 1632)) (word sk)`);;

(* A branch on the mode (cmp w2,#1 and cmp w1,w20): the condition of the PC  *)
(* decided by the assumptions (the ghost of md, the case of cmode)           *)

let S2N_TKW_MODE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let asms = map snd (filter (fun (_,t) -> not(concl t = concl th)) asl) in
    let cc = REWRITE_CONV ([WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] @
                           asms) THENC
             DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[] in
    let th' = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV cc)) THENC
                                  REWRITE_CONV[COND_CLAUSES])) th in
    if is_cond(rand(concl th')) then
      failwith "S2N_TKW_MODE_TAC: branch not decided"
    else
      UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC th');;

(* The run of a path to its end: the run stops at the branches on the mode   *)
(* and at the callback                                                       *)

let S2N_TKW_DRIVE_TAC mdv =
  let rec drive n g =
    if n = 0 then failwith "S2N_TKW_DRIVE_TAC: too many stops" else
    (S2N_TKW_RUN_TAC mdv THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pc = S2N_TKW_VALUE asl `read PC:armstate->int64` s in
       if is_cond pc then
         (if free_in `cmode:int32` pc
          then ASM_CASES_TAC (mk_eq(`cmode:int32`,mdv)) else ALL_TAC) THEN
         S2N_TKW_MODE_TAC THEN drive (n - 1)
       else if is_var pc && not(pc = `returnaddress:int64`) then
         S2N_TKW_CB_TAC THEN drive (n - 1)
       else ALL_TAC)) g in
  drive 6;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the objects of AWS-LC from the frames of the keying    *)
(* material and of the callback (WORLD1, WORLD2), or unchanged.              *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_FRAME2_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TKW_SUBSUMED2_TAC;;

let S2N_TKW_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let v =
      if is_eq c1 && rand c1 = x then lhand c1 else
      S2N_TKW_VALUE asl `read (memory :> bytes(ka:int64,kl))`
        (S2N_TKW_POST_STATE w) in
    let ths = map snd asl in
    let evp = try Some(find S2N_TKW_IS_EVP ths) with Failure _ -> None in
    let aed = try Some(find (fun th -> match strip_comb(concl th) with
        (Const("aead_frame",_),_) -> true | _ -> false) ths)
      with Failure _ -> None in
    let l1 = find (S2N_TKW_IS_TIE "ko" "aeadv") ths
    and lp1 = find (S2N_TKW_IS_TIE "ko" "pkv") ths
    and lk1 = find (S2N_TKW_IS_TIE "ko" "kv") ths
    and l2 = find (S2N_TKW_IS_TIE "ko'" "mdr") ths
    and lp2 = find (S2N_TKW_IS_TIE "ko'" "pkv") ths
    and lk2 = find (S2N_TKW_IS_TIE "ko'" "kv") ths in
    let fin = ASM_REWRITE_TAC[] THEN MESON_TAC[] in
    let ltac =
      match evp,aed with
        None,_ -> fin
      | Some e,None ->
          MP_TAC(MATCH_MP S2N_TKW_WORLD1
                   (end_itlist CONJ [l1; lp1; lk1; e])) THEN
          SIMP_TAC[] THEN fin
      | Some e,Some a ->
          MP_TAC(MATCH_MP S2N_TKW_WORLD2
                   (end_itlist CONJ [l1; lp1; lk1; l2; lp2; lk2; e; a]))
          THEN SIMP_TAC[] THEN fin in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN ltac);;

let S2N_TKW_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_TKW_ZX8V] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKW_FRAME2_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKW_KA_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The setup and the preparation of a path.                                  *)
(* ------------------------------------------------------------------------- *)

(* The pc-relative form of the GOT slot of __tls_get_addr, the only memory   *)
(* the code itself reads relative to pc (in the PLT stub); the callees take  *)
(* the other facts in the form word(pc + n) (as S2N_PCREL_MEMORY_TAC, which  *)
(* would double the memory facts that each store checks)                     *)

let S2N_TKW_PCREL_TAC =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  let g = mk_small_numeral(layout "got_tls_get_addr") in
  let conv t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k))
        when k = g -> REWR_CONV wth t
    | _ -> failwith "S2N_TKW_PCREL_TAC" in
  let is_memfact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
     | _ -> false) &&
    can (find_term (fun t -> can conv t)) (lhand tm) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if is_memfact (concl th)
      then ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV conv)) th)
      else ALL_TAC) ths);;

let S2N_TKW_PREP_TAC mdv =
  S2N_TKW_FLIP_STACK_TAC THEN
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1856):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `1856`; `word pc:int64`;
                `libs2n_size:num`] S2N_TKW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `1856`; mk_small_numeral k]
      S2N_TKW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) [1728; 1736; 1760; 1784; 1808] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_TKW_WGHOST_TAC `read W1` `ty:int32` `x1:int64` THEN
  S2N_TKW_WGHOST_TAC `read W2` mdv `x2:int64` THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if can (find_term (fun t -> match t with
                Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),n))
                  -> n = `0` | _ -> false)) (concl th) &&
         is_eq(concl th)
      then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC) ths) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_TKW_PCREL_TAC;;

let S2N_TKW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ty:int32`; `md:int32`; `sec:int64`; `cs:int64`;
    `ra:int64`; `ciph:int64`; `prf:int32`; `kms:byte`; `est:int32`;
    `slot:int64`; `sv:byte list`; `cmode:int32`; `fenc:int64`;
    `fdec:int64`; `calg:num`; `actxc:int64`; `actxs:int64`; `fips:byte`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1856 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `agf5:int64`;
    `agf6:int64`; `agf7:int64`; `itf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `pkv:num->int64->num option`; `kv:num->int64->kex_obj option`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* The length hl of the digests of the PRF (32 or 48)                        *)

let S2N_TKW_HL = prove
 (`!prf:int32. val prf = 4 \/ val prf = 5
               ==> EL (val prf) s2n_hmac_digest_sizes_gcc13_O2 <= 48 /\
                   ~(EL (val prf) s2n_hmac_digest_sizes_gcc13_O2 = 0)`,
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_TKW_MAIN_FACTS_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `val(prf:int32) = 4 \/ val prf = 5`
    then STRIP_ASSUME_TAC(MATCH_MP S2N_TKW_HL th) else NO_TAC) THEN
  ABBREV_TAC `hl = EL (val(prf:int32)) s2n_hmac_digest_sizes_gcc13_O2`;;

(* Addresses in the crypto parameters sec that the code passes on: not NULL  *)

let S2N_TKW_SEC_FACTS_TAC =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`sec:int64`; `s2n_crypto_parameters_size:num`;
                  mk_small_numeral k] S2N_TKW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) [8; 24; 904; 920; 936; 944];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKW_PATH_TAC mdv =
  S2N_TKW_PREP_TAC mdv THEN S2N_TKW_DRIVE_TAC mdv THEN S2N_TKW_END_TAC;;

(* The paths for the mode mdv: NULL pointers of the cipher, then the main    *)
(* path (split at the branch on the mode of the connection)                  *)

let S2N_TKW_MD_TAC mdv =
  let split p =
    ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
     [S2N_TKW_PATH_TAC mdv; S2N_TKW_VAL_TAC p THEN S2N_TKW_DISCH_TAC] in
  split `cs:int64` THEN split `ra:int64` THEN split `ciph:int64` THEN
  S2N_TKW_MAIN_FACTS_TAC THEN S2N_TKW_PATH_TAC mdv;;

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let split p =
    ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
     [S2N_TKW_PATH_TAC `md:int32`;
      S2N_TKW_VAL_TAC p THEN S2N_TKW_DISCH_TAC] in
  let numeral_conv = DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV in
  S2N_TKW_SETUP_TAC THEN split `conn:int64` THEN split `sec:int64` THEN
  S2N_TKW_SEC_FACTS_TAC THEN
  SUBGOAL_THEN `md:int32 = word 1 \/ md = word 0` MP_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC numeral_conv THEN
    UNDISCH_TAC `val(md:int32) <= 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_EQ] o CONV_RULE numeral_conv) THEN
  CONV_TAC numeral_conv THEN REWRITE_TAC[ARITH_EQ] THENL
   [S2N_TKW_MD_TAC `word 1:int32`; S2N_TKW_MD_TAC `word 0:int32`]);;

(* ------------------------------------------------------------------------- *)
(* The statement of s2n_tls13_key_schedule_set_key_spec.ml from the theorem: *)
(* pkv and kv the functions with the value NONE make the four new ties       *)
(* true, and the two new conjuncts of the postcondition are dropped. The     *)
(* theorem has the hypotheses of the one above.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  let stmt =
    S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs = fst(strip_forall stmt) in
  let pk = `(\m p. NONE):num->int64->num option`
  and kk = `(\m p. NONE):num->int64->kex_obj option` in
  prove(stmt,
    MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
    MP_TAC(SPECL (vs @ [pk; kk])
      S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      match concl th with
        Comb(Comb(Comb(Comb(Const("ensures",_),_),p),q),c) ->
          MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
          CONJ_TAC THENL
           [GEN_TAC THEN BETA_TAC THEN
            ASM_CASES_TAC `conn:int64 = word 0 \/ sec:int64 = word 0` THEN
            ASM_REWRITE_TAC[];
            ACCEPT_TAC th]
      | _ -> failwith "set_key corollary"));;
