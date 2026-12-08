(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_map_lookup_regs_spec.ml, the adaptation of    *)
(* that of s2n_map_lookup_proof.ml to the map given by its pieces: the error *)
(* reports for a NULL map and a mutable one, the call of s2n_map_slot (with  *)
(* its theorem for the stack pointer of the call, REBASE) and the probing    *)
(* loop, proved by the lemma S2N_MLR_LOOP about the loop from its header, by *)
(* induction on the number of entries left: an iteration either ends the     *)
(* search at a free entry (where the invariant of linear probing shows that  *)
(* the key is not in the map), or finds the key (memcmp, then the value by   *)
(* s2n_blob_init), or goes on with the next entry, back to the header with   *)
(* one entry less (the induction hypothesis as a big step) unless it is back *)
(* at the slot after cap entries (the key is not in the map). The table is   *)
(* read through the representation of the map, whose guard is instantiated   *)
(* at the states where its facts are needed, with the addresses of the       *)
(* loads: the state fact s2n_map_in_gcc13_O2 (the pieces have their          *)
(* contents) is not carried by the simulation, so it is kept from the        *)
(* precondition to such a state by the frame of the steps in between         *)
(* (S2N_MIF_UPDATE_TAC of s2n_map_in_frame.ml, from the apartness of every   *)
(* piece from the frame). The stack region has the symbolic size sk + 352,   *)
(* with the tactics of s2n_hmac_digest_proof.ml.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_in_frame.ml";;

let S2N_MAP_LOOKUP_REGS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_map_lookup"; "plt_tls_get_addr"; "plt_memcmp"];;

let S2N_MLR_EXEC = S2N_MAP_LOOKUP_REGS_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), the leaves of a frame with it, the frame at the end of a      *)
(* path, and the stack windows (copies of the tactics of                     *)
(* s2n_hmac_digest_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_MLR_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_MLR_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_MLR_CONTAINED_TAC");;

let S2N_MLR_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_MLR_CONTAINED_TAC in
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

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_SUBSUMED_TAC =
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
      | _ -> S2N_MLR_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_MLR_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_MLR_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_MLR_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_MLR_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_MLR_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_MLR_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_MLR_FLIP (MATCH_MP S2N_MLR_SUBREGION
                         (CONJ (S2N_MLR_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_MLR_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_MLR_STACK_BOUND = prove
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

(* The facts above for the stack region of size sk + n with the callee's     *)
(* region of size sk + d                                                     *)

let S2N_MLR_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_MLR_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_MLR_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;


(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement (the window word_sub (word_add      *)
(* stackpointer (word j)) (word sk)): its theorem for the stack pointer      *)
(* word_add stackpointer (word(j + l)) with that region (REBASE2), and the   *)
(* facts about it (GWINDOW_TAC) and about the frame of the caller above it   *)
(* (ABOVE2_TAC).                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_MLR_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_MLR_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_MLR_GWINDOW = prove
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

let S2N_MLR_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_MLR_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_MLR_FLIP (MATCH_MP th (S2N_MLR_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_MLR_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_MLR_STACK_ABOVE) THEN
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
(* The contract of memcmp for two byte lists of the 32-bit length n (in X2   *)
(* zero-extended), as in s2n_protocol_preferences_contain_proof.ml: the low  *)
(* half of the result is 0 exactly if they are equal.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_MLR_FIRST_DIFF = prove
 (`!x y:A list.
     LENGTH x = LENGTH y /\ ~(x = y)
     ==> ?k. k < LENGTH x /\ (!i. i < k ==> EL i x = EL i y) /\
             ~(EL k x = EL k y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. k < LENGTH(x:A list) /\ ~(EL k x = EL k y)` MP_TAC THENL
   [ASM_MESON_TAC[LIST_EQ]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_MESON_TAC[LT_TRANS]);;

let S2N_MLR_MEMCMP = prove
 (`!f ea el ev.
     s2n_cipher_suite_from_iana_memcmp_contract f ea el ev
     ==> !p q (n:int32) x y returnaddress.
           ensures arm
            (\s. read PC s = f /\
                 read X30 s = returnaddress /\
                 C_ARGUMENTS [p; q; word_zx n] s /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytelist(p,val n)) s = x /\
                 read (memory :> bytelist(q,val n)) s = y)
            (\s. read PC s = returnaddress /\
                 ?r. read X0 s = r /\ (val(word_zx r:int32) = 0 <=> x = y))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30])`,
  REWRITE_TAC[s2n_cipher_suite_from_iana_memcmp_contract] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_zx(n:int32):int64) = val n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(x:byte list) = val(n:int32) /\
                 LENGTH(y:byte list) = val n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:int64`; `q:int64`; `word_zx(n:int32):int64`; `x:byte list`;
      `y:byte list`; `returnaddress:int64`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
    X_GEN_TAC `s:armstate` THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `read X0 s` THEN REWRITE_TAC[VAL_EQ_0] THEN
    EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`x:byte list`; `y:byte list`]
      S2N_MLR_FIRST_DIFF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ASM_MESON_TAC[S2N_MLR_BYTELIST_LENGTH]]);;

(* ------------------------------------------------------------------------- *)
(* Linear probing: the slot is below the capacity; each entry is at the      *)
(* offset (i + cap - start) MOD cap from the slot start; a key is not in the *)
(* map if the probes from its slot meet a free entry (NOTFOUND_EMPTY, by the *)
(* invariant) or visit every entry (NOTFOUND_ALL) without finding it.        *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_SLOT_LT = prove
 (`!(H:num->byte list->byte list) cap k.
     0 < cap ==> s2n_map_slot_gcc13_O2 H cap k < cap`,
  REWRITE_TAC[s2n_map_slot_gcc13_O2] THEN
  MESON_TAC[MOD_LT_EQ; LT_NZ]);;

let S2N_MLR_OFFSET = prove
 (`!cap start i. start < cap /\ i < cap
                 ==> (start + (i + cap - start) MOD cap) MOD cap = i`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `start:num <= i` THENL
   [SUBGOAL_THEN `(i + cap - start) MOD cap = i - start` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `start + i - start = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]];
    SUBGOAL_THEN `(i + cap - start) MOD cap = i + cap - start` SUBST1_TAC
    THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC]);;

let S2N_MLR_NOTFOUND_EMPTY = prove
 (`!(h:byte list->num) cap keys kb t.
     s2n_map_probing_gcc13_O2 h cap keys /\ h kb < cap /\ t < cap /\
     (!j. j < t ==> ~(keys((h kb + j) MOD cap) = []) /\
                    ~(keys((h kb + j) MOD cap) = kb)) /\
     keys((h kb + t) MOD cap) = []
     ==> ~(?i. i < cap /\ ~(keys i = []) /\ keys i = kb)`,
  REWRITE_TAC[s2n_map_probing_gcc13_O2] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = (i + cap - h(kb:byte list)) MOD cap` THEN
  SUBGOAL_THEN `d < cap /\ (h(kb:byte list) + d) MOD cap = i`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_MLR_OFFSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t < d \/ t = d \/ d < t` STRIP_ASSUME_TAC THENL
   [ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `t:num`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      not(can (find_term ((=) `i = j:num`)) (concl th)))) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `keys((h(kb:byte list) + t) MOD cap) = []:byte list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `t:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_MLR_NOTFOUND_ALL = prove
 (`!cap (keys:num->byte list) kb start.
     start < cap /\ (!j. j < cap ==> ~(keys((start + j) MOD cap) = kb))
     ==> ~(?i. i < cap /\ ~(keys i = []) /\ keys i = kb)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(i + cap - start) MOD cap`) THEN
  ASM_SIMP_TAC[S2N_MLR_OFFSET] THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 32-bit arithmetic of the loop: the remainder that UDIV and MSUB       *)
(* compute (as in s2n_hmac_reset_proof.ml), the next index and when it is    *)
(* the slot again, the zero extensions of the index and of the sizes.        *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_REM = prove
 (`!x y:N word. iword(ival x - ival(word_udiv x y) * ival y):N word =
                word(val x MOD val y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ] THEN
  MP_TAC(ISPEC `x:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `y:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `word_udiv x y:N word` IVAL_VAL_CONG) THEN
  REWRITE_TAC[VAL_WORD_UDIV] THEN
  MP_TAC(SPECL [`val(x:N word)`; `val(y:N word)`]
    (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

let S2N_MLR_NEXT_MOD = prove
 (`!cap start t. 0 < cap
                 ==> ((start + t) MOD cap + 1) MOD cap =
                     (start + t + 1) MOD cap`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`start + t:num`; `1`; `cap:num`] (GSYM MOD_ADD_MOD)) THEN
  ASM_SIMP_TAC[GSYM ADD_ASSOC; LE_1; MOD_MOD_REFL] THEN
  ASM_CASES_TAC `cap = 1` THEN ASM_REWRITE_TAC[MOD_1] THEN
  SUBGOAL_THEN `1 MOD cap = 1` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_MLR_WRAP = prove
 (`!cap start t. start < cap /\ t < cap
                 ==> ((start + t + 1) MOD cap = start <=> t + 1 = cap)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_CASES_TAC `start + t + 1 < cap` THENL
     [ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(start + t + 1) MOD cap = (start + t + 1) - cap`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    DISCH_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    ASM_ARITH_TAC]);;

let S2N_MLR_NEXT = prove
 (`!i cap start.
     i < cap /\ cap < 2 EXP 32 /\ start < cap
     ==> val(word_add (word_zx(word i:int64):int32) (word 1)) = i + 1 /\
         val(word cap:int32) = cap /\
         word_zx(word start:int64):int32 = word start /\
         word_zx(word((i + 1) MOD cap):int32):int64 = word((i + 1) MOD cap) /\
         (word((i + 1) MOD cap):int32 = word start <=>
          (i + 1) MOD cap = start)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i + 1) MOD cap < cap` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `i < 2 EXP 32 /\ i < 2 EXP 64 /\ i + 1 < 2 EXP 32 /\ 1 < 2 EXP 32 /\
    start < 2 EXP 32 /\ start < 2 EXP 64 /\
    (i + 1) MOD cap < 2 EXP 32 /\ (i + 1) MOD cap < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cap < 2 EXP 32` THEN UNDISCH_TAC `i < cap` THEN
    UNDISCH_TAC `start < cap` THEN UNDISCH_TAC `(i + 1) MOD cap < cap` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_32; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_MLR_ZX_IDX = prove
 (`!i. i < 2 EXP 32 ==> val(word_zx(word i:int64):int32) = i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
    DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `i < 2 EXP 32` THEN ARITH_TAC;
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]]);;

let S2N_MLR_LEN0 = prove
 (`!l:byte list.
     LENGTH l < 2 EXP 32
     ==> (val(word_zx(word_zx(word(LENGTH l):int32):int64):int32) = 0 <=>
          l = [])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_WORD; DIMINDEX_32;
    GSYM LENGTH_EQ_NIL] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_MLR_ZX_SMALL = prove
 (`!x. x < 2 EXP 32 ==> word_zx(word x:int32):int64 = word x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `x MOD 2 EXP 32 = x /\ x MOD 2 EXP 64 = x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `x < 2 EXP 32` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table at a state: the guard of the representation instantiated at the *)
(* state sn (GUARD: the pieces fact is first kept to sn from an earlier      *)
(* state by the frame), and the facts of the entry i with the addresses of   *)
(* the loads (ENTRY).                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_GUARD_TAC sn =
  let sv = mk_var(sn,`:armstate`) in
  S2N_MIF_UPDATE_TAC sv THEN
  FIRST_ASSUM(MP_TAC o SPEC sv o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:armstate` &&
    can (find_term ((=) `mvr:int64#num->num`)) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_map_table_gcc13_O2; WORD_ADD_0];;

let S2N_MLR_ENTRY_TAC sn =
  S2N_MLR_GUARD_TAC sn THEN
  DISCH_THEN(fun th ->
    let c,rest = CONJ_PAIR th in
    let t,ents = CONJ_PAIR rest in
    ASSUME_TAC c THEN ASSUME_TAC t THEN
    MP_TAC(SPEC `i:num` ents)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `48 * i = i * 48`; ADD_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tools for the loop: the current state, the 32-bit argument of a callee,   *)
(* the induction hypothesis, the invariant (!j. j < tm ==> ...), and the     *)
(* exit when the key is not found (with the lemma that shows it).            *)
(* ------------------------------------------------------------------------- *)

let s2n_ml_state_number w =
  match w with
    Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_ml_state_number";;

let S2N_MLR_WREG_TAC wr k t =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let rd = `read:((armstate,int32)component)->armstate->int32` in
  SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(rd,wr),s),t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC;
    ALL_TAC];;

let S2N_MLR_IS_IH th =
  is_forall(concl th) &&
  type_of(fst(dest_forall(concl th))) = `:num` &&
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

let S2N_MLR_IS_INV tm th =
  is_forall(concl th) &&
  (let v,b = dest_forall(concl th) in
   is_imp b && lhand b = mk_binop `(<):num->num->bool` v tm);;

(* The pieces fact at the current state (the goal eventually arm Q sN)       *)

let S2N_MLR_KEEP_TAC =
  W(fun (asl,w) -> S2N_MIF_UPDATE_TAC (rand w));;

let S2N_MLR_NOTFOUND_TAC lemma_tac =
  S2N_RUN_TAC (S2N_MLR_EXEC,[]) THEN S2N_MLR_KEEP_TAC THEN
  (SUBGOAL_THEN
    `~(?i. i < cap /\ ~((keys:num->byte list) i = []) /\ keys i = kb)`
    (fun th -> REWRITE_TAC[th]) THENL [lemma_tac; ALL_TAC]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The branch on the size of the key of the entry i                          *)

let S2N_MLR_LEN0_TAC =
  FIRST_ASSUM(fun th ->
    if concl th <> `LENGTH((keys:num->byte list) i) < 2 EXP 32` then NO_TAC
    else S2N_PC_TAC[MATCH_MP S2N_MLR_LEN0 th]);;

(* ------------------------------------------------------------------------- *)
(* The next entry, from the label of the advance in the loop, for an entry i *)
(* that is not free and does not have the key kb (~(keys i = kb) among the   *)
(* assumptions): the invariant for t + 1, the steps to the back edge, the    *)
(* index (i + 1) MOD cap, and then either the end of the search (back at the *)
(* slot after cap entries) or the induction hypothesis as a big step.        *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_ADVANCE_TAC =
  SUBGOAL_THEN
   `!j. j < t + 1
        ==> ~((keys:num->byte list)((start + j) MOD cap) = []) /\
            ~(keys((start + j) MOD cap) = kb)`
   ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `j:num = t` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (S2N_MLR_IS_INV `t:num`))
      THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(fun (asl,w) -> let k = s2n_ml_state_number w in
    ARM_STEPS_TAC S2N_MLR_EXEC ((k+1)--(k+7))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_MLR_REM]) THEN
  SUBGOAL_THEN
   `val(word_add (word_zx(word i:int64):int32) (word 1)) = i + 1 /\
    val(word cap:int32) = cap /\
    word_zx(word start:int64):int32 = word start /\
    word_zx(word((i + 1) MOD cap):int32):int64 = word((i + 1) MOD cap) /\
    (word((i + 1) MOD cap):int32 = word start <=> (i + 1) MOD cap = start)`
   (fun nth -> RULE_ASSUM_TAC(REWRITE_RULE[nth; VAL_EQ_0; WORD_SUB_EQ_0]) THEN
               RULE_ASSUM_TAC(REWRITE_RULE[nth])) THENL
   [MATCH_MP_TAC S2N_MLR_NEXT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(i + 1) MOD cap = (start + t + 1) MOD cap`
   (fun eth -> RULE_ASSUM_TAC(REWRITE_RULE[eth])) THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_MLR_NEXT_MOD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(start + t + 1) MOD cap = start <=> t + 1 = cap`
   (fun wth -> RULE_ASSUM_TAC(REWRITE_RULE[wth])) THENL
   [MATCH_MP_TAC S2N_MLR_WRAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `t + 1 = cap` THEN S2N_PC_TAC[] THENL
   [(* Back at the slot: the key is not in the map *)
    S2N_MLR_NOTFOUND_TAC
     (MATCH_MP_TAC S2N_MLR_NOTFOUND_ALL THEN
      EXISTS_TAC `start:num` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (S2N_MLR_IS_INV `t + 1`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]);
    (* The next entry: the induction hypothesis *)
    FIRST_X_ASSUM(MP_TAC o SPEC `t + 1` o check S2N_MLR_IS_IH) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [S2N_VAL_ARITH_TAC; S2N_VAL_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    W(fun (asl,w) -> S2N_MIF_UPDATE_TAC (rand(rand w))) THEN
    W(fun (asl,w) -> let k = s2n_ml_state_number (rand w) in
      ARM_BIGSTEP_TAC S2N_MLR_EXEC ("s"^string_of_int(k+1))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* An entry with a key of the size ks: memcmp of the bytes, and then the     *)
(* value (s2n_blob_init, whose outcomes are split before the call; the blob  *)
(* at value is not NULL) when they are equal (FOUND), or the next entry.     *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_FOUND_TAC =
  let blob_sim = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_MLR_EXEC,
     S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let vt = `mdata((keys:num->byte list) i):int64`
  and zt = `word(LENGTH((mval:byte list->byte list)
                ((keys:num->byte list) i))):int32` in
  W(fun (asl,w) -> let k = s2n_ml_state_number w in
    ARM_STEPS_TAC S2N_MLR_EXEC ((k+1)--(k+4)) THEN
    S2N_MLR_WREG_TAC `W2` (k+5) zt THEN
    ASM_CASES_TAC (mk_conj(mk_neg(mk_eq(zt,`word 0:int32`)),
                           mk_eq(vt,`word 0:int64`))) THEN
    blob_sim [`value:int64`; vt; zt; `pc:num`; `read X30 s`; `sp:int64`;
              `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             (k+5) THEN
    S2N_RUN_TAC (S2N_MLR_EXEC,[]) THEN S2N_MLR_KEEP_TAC THEN
    (SUBGOAL_THEN
      `?i'. i' < cap /\ ~((keys:num->byte list) i' = []) /\ keys i' = kb`
      ASSUME_TAC THENL
      [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `?i'. i' < cap /\ ~((keys:num->byte list) i' = []) /\ keys i' = keys i`
      ASSUME_TAC THENL
      [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_MLR_EQSIZE_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `LENGTH((keys:num->byte list) i) = val(ks:int32)`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `ks:int32 = word(LENGTH((keys:num->byte list) i))`)) THEN
  ARM_STEPS_TAC S2N_MLR_EXEC (8--11) THEN S2N_PLT_TAC S2N_MLR_EXEC 11 THEN
  FIRST_ASSUM(fun leq ->
    if concl leq <> `LENGTH((keys:num->byte list) i) = val(ks:int32)`
    then failwith "leq" else
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[leq] o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(keys:num->byte list) i` &&
      is_comb(lhand(concl th)) && rand(lhand(concl th)) = `s15:armstate`)))
  THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  S2N_CALL_TAC "memcmp" S2N_MLR_EXEC
   [`kd:int64`; `(kp:num->int64) i`; `ks:int32`; `kb:byte list`;
    `(keys:num->byte list) i`; `read X30 s`] 16 THEN
  ARM_STEPS_TAC S2N_MLR_EXEC [17] THEN
  ASM_CASES_TAC `kb:byte list = keys(i:num)` THEN
  S2N_PC_TAC[] THENL
   [S2N_MLR_FOUND_TAC;
    SUBGOAL_THEN `~((keys:num->byte list) i = kb)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    S2N_MLR_ADVANCE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header (the label loop1) with the index (start + t)    *)
(* MOD cap in w19 after t entries without the key, none of them free, the    *)
(* slot start in w26, the table in x27, 48 in w28, the result 0 of           *)
(* s2n_map_slot in w22 and the saved registers in the frame at sp, to the    *)
(* return, by induction on the number n of entries left.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_LOOP_STMT =
 `!pc map key value found kd ks kb cap tbl keys kp mdata mval mvr
   (H:num->byte list->byte list) sp tga mcf tlsb ea el ev
   x19v x20v x21v x22v x23v x24v x25v x26v x27v x28v x29v x30v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     0 < cap /\ cap < 2 EXP 32 /\
     (!i. i < cap ==> LENGTH(keys i) < 2 EXP 32) /\
     s2n_map_probing_gcc13_O2 (s2n_map_slot_gcc13_O2 H cap) cap keys /\
     (!s. s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s
          ==> s2n_map_table_gcc13_O2 map cap tbl keys kp mdata mval s) /\
     ALL (nonoverlapping (word_sub sp (word 16),128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; key,12; kd,val ks;
          value,24; found,1] /\
     ALL (nonoverlapping (word_sub sp (word 16),128))
         (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; key,12; kd,val ks; value,24; found,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (value,24))
         (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (found,1))
         (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) /\
     ALL (nonoverlapping (value,24))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; found,1] /\
     ALL (nonoverlapping (found,1))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ~(value = word 0)
     ==> !n t.
         t < cap /\ t + n = cap /\
         (!j. j < t
              ==> ~(keys((s2n_map_slot_gcc13_O2 H cap kb + j) MOD cap) =
                    []) /\
                  ~(keys((s2n_map_slot_gcc13_O2 H cap kb + j) MOD cap) =
                    kb))
         ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_map_lookup_loop1) /\
               read SP s = sp /\
               read X19 s =
               word((s2n_map_slot_gcc13_O2 H cap kb + t) MOD cap) /\
               read X20 s = map /\ read X21 s = key /\ read X22 s = word 0 /\
               read X23 s = value /\ read X24 s = found /\
               read X26 s = word(s2n_map_slot_gcc13_O2 H cap kb) /\
               read X27 s = tbl /\ read X28 s = word 48 /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
               read (memory :> bytes64 key) s = kd /\
               read (memory :> bytes32(word_add key (word 8))) s = ks /\
               read (memory :> bytelist(kd,val ks)) s = kb /\
               read (memory :> bytes64 sp) s = x29v /\
               read (memory :> bytes64(word_add sp (word 8))) s = x30v /\
               read (memory :> bytes64(word_add sp (word 16))) s = x19v /\
               read (memory :> bytes64(word_add sp (word 24))) s = x20v /\
               read (memory :> bytes64(word_add sp (word 32))) s = x21v /\
               read (memory :> bytes64(word_add sp (word 40))) s = x22v /\
               read (memory :> bytes64(word_add sp (word 48))) s = x23v /\
               read (memory :> bytes64(word_add sp (word 56))) s = x24v /\
               read (memory :> bytes64(word_add sp (word 64))) s = x25v /\
               read (memory :> bytes64(word_add sp (word 72))) s = x26v /\
               read (memory :> bytes64(word_add sp (word 80))) s = x27v /\
               read (memory :> bytes64(word_add sp (word 88))) s = x28v /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcmp))) s = mcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = x30v /\
               read SP s = word_add sp (word 112) /\
               read X19 s = x19v /\ read X20 s = x20v /\
               read X21 s = x21v /\ read X22 s = x22v /\
               read X23 s = x23v /\ read X24 s = x24v /\
               read X25 s = x25v /\ read X26 s = x26v /\
               read X27 s = x27v /\ read X28 s = x28v /\
               read X29 s = x29v /\ read X30 s = x30v /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
               (read X0 s = word 0 /\
                (if ?i. i < cap /\ ~(keys i = []) /\ keys i = kb
                 then read (memory :> bytes8 found) s = word 1 /\
                      read (memory :> bytes64 value) s = mdata kb /\
                      read (memory :> bytes32(word_add value (word 8))) s =
                      word(LENGTH(mval kb))
                 else read (memory :> bytes8 found) s = word 0) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(value,24); memory :> bytes(found,1);
                      memory :> bytes(word_add sp (word 108),4);
                      memory :> bytes(word_sub sp (word 16),16);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_MLR_SETUP_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memcmp" (MATCH_MP S2N_MLR_MEMCMP mcc) THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `t < cap` THEN
    UNDISCH_TAC `t + 0 = cap` THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ABBREV_TAC `start = s2n_map_slot_gcc13_O2 H cap kb` THEN
  ABBREV_TAC `i = (start + t) MOD cap` THEN
  SUBGOAL_THEN `start < cap /\ i < cap` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["start"; "i"] THEN
    ASM_SIMP_TAC[S2N_MLR_SLOT_LT; MOD_LT_EQ; LE_1] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_zx(word i:int64):int32) = i` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MLR_ZX_IDX THEN UNDISCH_TAC `i < cap` THEN
    UNDISCH_TAC `cap < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH((keys:num->byte list) i) < 2 EXP 32` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_MLR_BYTELIST_LENGTH o
    check (fun th -> is_eq(concl th) && rand(concl th) = `kb:byte list`)) THEN
  ARM_STEPS_TAC S2N_MLR_EXEC (1--2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `val(word_zx(word i:int64):int32) = i`;
                              ADD_CLAUSES]) THEN
  S2N_MLR_ENTRY_TAC "s2" THEN
  ARM_STEPS_TAC S2N_MLR_EXEC (3--4);;

let S2N_MLR_LOOP_TAC =
  S2N_MLR_SETUP_TAC THEN
  ASM_CASES_TAC `(keys:num->byte list) i = []` THENL
   [(* A free entry: the key is not in the map *)
    S2N_MLR_LEN0_TAC THEN
    S2N_MLR_NOTFOUND_TAC
     (MATCH_MP_TAC S2N_MLR_NOTFOUND_EMPTY THEN
      MAP_EVERY EXISTS_TAC [`s2n_map_slot_gcc13_O2 H cap`; `t:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);
    (* An entry with a key: the size of its key *)
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
       lhand(concl th) = `~((keys:num->byte list) i = [])`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    S2N_MLR_LEN0_TAC THEN ARM_STEPS_TAC S2N_MLR_EXEC (5--7) THEN
    ASM_CASES_TAC `ks:int32 = word(LENGTH((keys:num->byte list) i))` THENL
     [S2N_MLR_EQSIZE_TAC;
      S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
      SUBGOAL_THEN `~((keys:num->byte list) i = kb)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(ks:int32 = word(LENGTH((keys:num->byte list) i)))` THEN
        ASM_REWRITE_TAC[WORD_VAL];
        ALL_TAC] THEN
      S2N_MLR_ADVANCE_TAC]];;

let S2N_MLR_LOOP = prove
 (S2N_MLR_LOOP_STMT, S2N_MLR_LOOP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The struct of the map is the first piece: it is apart from every region   *)
(* that the pieces are apart from; the simulation keeps its fields, such as  *)
(* the immutable flag, across the stores of the frame with these facts       *)
(* (STRUCT).                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_MEM_STRUCT = prove
 (`!(map:int64) cap tbl keys kp mdata mval.
     MEM (map,24) (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)`,
  REWRITE_TAC[s2n_map_pieces_gcc13_O2; MEM_APPEND; MEM]);;

let S2N_MLR_ALL_MEM_NOV = prove
 (`!(x:int64#num) (y:int64#num) l.
     ALL (nonoverlapping x) l /\ MEM y l ==> nonoverlapping x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_MLR_STRUCT_TAC =
  let memth = SPECL [`map:int64`; `cap:num`; `tbl:int64`;
                     `keys:num->byte list`; `kp:num->int64`;
                     `mdata:byte list->int64`; `mval:byte list->byte list`]
                    S2N_MLR_MEM_STRUCT in
  let pl = rand(concl memth) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l)
          when l = pl ->
          let th1 = MATCH_MP S2N_MLR_ALL_MEM_NOV (CONJ th memth) in
          ASSUME_TAC th1 THEN ASSUME_TAC (MATCH_MP S2N_MIF_NOV_SYM th1)
      | _ -> ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths: the error reports (END) and the paths with the     *)
(* call of s2n_map_slot (MAIN_END); the bytes of the value of the key kb at  *)
(* the state sn, from the guard (VALUE).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_MLR_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_MLR_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
         CONV_TAC NUM_REDUCE_CONV THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_MLR_MAIN_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_MLR_FRAME_TAC;
         REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_MLR_VALUE_TAC sn =
  FIRST_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
                     can (find_term ((=) `kb:byte list`)) (concl th))) THEN
  S2N_MLR_GUARD_TAC sn THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MLR_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let slot_sim = S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
      (S2N_MLR_REBASE 240
         S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 352):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    MAP_EVERY (fun n ->
      ENSURES_PRESERVED_TAC ("x"^string_of_int n^"_init")
        (mk_const("X"^string_of_int n,[])))
     (19--28) THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`map:int64`; `key:int64`; `value:int64`;
    `found:int64`; `kd:int64`; `ks:int32`; `kb:byte list`; `imm:int32`;
    `cap:num`; `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
    `mvr:int64#num->num`; `mfound:byte list->bool`;
    `mdata:byte list->int64`; `mval:byte list->byte list`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 352 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mcf:int64`;
    `nwf:int64`; `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `fcf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL map *)
  ASM_CASES_TAC `map:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN ARM_STEPS_TAC ex (1--4) THEN
    S2N_PC_TAC[VAL_EQ_0] THEN run THEN S2N_MLR_END_TAC;
    ALL_TAC] THEN
  (* The representation of the map and the apartness of its pieces *)
  RULE_ASSUM_TAC(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(map:int64 = word 0)`
    then MP th (ASSUME `~(map:int64 = word 0)`) else th) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[s2n_map_regs_gcc13_O2] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_map_regs_gcc13_O2")) (concl th))) THEN
  S2N_MIF_SPLIT_TAC THEN S2N_MLR_STRUCT_TAC THEN
  (* A mutable map *)
  ASM_CASES_TAC `imm:int32 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN
    S2N_PC_TAC[VAL_EQ_0] THEN run THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
    run THEN S2N_MLR_END_TAC;
    ALL_TAC] THEN
  (* The call of s2n_map_slot, with the slot in the frame *)
  ASM_REWRITE_TAC[] THEN
  S2N_MLR_STACK_TAC 352 240 THEN
  S2N_MLR_SUBSTACK_TAC 352 240 THEN
  SUBGOAL_THEN `~(word cap:int32 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_32] THEN
    SUBGOAL_THEN `cap MOD 2 EXP 32 = cap` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `0 < cap` THEN ARITH_TAC];
    ALL_TAC] THEN
  prep THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ARM_STEPS_TAC ex (1--4) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (5--10) THEN S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC ex (11--15) THEN
  S2N_MLR_GUARD_TAC "s15" THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  slot_sim [`map:int64`; `key:int64`; `word_add stackpointer (word 348):int64`;
    `word cap:int32`; `kd:int64`; `ks:int32`; `kb:byte list`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`; `m:num`;
    `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`; `nwf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `fcf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 16 THENL
   [(* The slot: the loop from its header with t = 0 *)
    ARM_STEPS_TAC ex (17--24) THEN
    SUBGOAL_THEN `val(word cap:int32) = cap` (fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64])) THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `s2n_map_slot_gcc13_O2 H cap kb < cap` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_MLR_SLOT_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_zx(word(s2n_map_slot_gcc13_O2 H cap kb):int32):int64 =
      word(s2n_map_slot_gcc13_O2 H cap kb)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC S2N_MLR_ZX_SMALL THEN
      UNDISCH_TAC `s2n_map_slot_gcc13_O2 H cap kb < cap` THEN
      UNDISCH_TAC `cap < 2 EXP 32` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `map:int64`; `key:int64`; `value:int64`;
      `found:int64`; `kd:int64`; `ks:int32`; `kb:byte list`; `cap:num`;
      `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `mvr:int64#num->num`; `H:num->byte list->byte list`;
      `word_add stackpointer (word 240):int64`; `tga:int64`; `mcf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `x19_init:int64`;
      `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
      `x23_init:int64`; `x24_init:int64`; `x25_init:int64`;
      `x26_init:int64`; `x27_init:int64`; `x28_init:int64`;
      `x29_init:int64`; `returnaddress:int64`] S2N_MLR_LOOP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      REPEAT CONJ_TAC THEN
      (S2N_MIF_ALL_NOV_TAC ORELSE NONOVERLAPPING_TAC ORELSE
       ALIGNED_WORD_TAC);
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`cap:num`; `0`]) THEN
    REWRITE_TAC[ADD_CLAUSES; LT] THEN
    SUBGOAL_THEN `s2n_map_slot_gcc13_O2 H cap kb MOD cap =
                  s2n_map_slot_gcc13_O2 H cap kb` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    W(fun (asl,w) -> S2N_MIF_UPDATE_TAC (rand(rand w))) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ARM_BIGSTEP_TAC ex "s25" THENL
     [(* Found or not *)
      ASM_CASES_TAC
       `?i. i < cap /\ ~((keys:num->byte list) i = []) /\ keys i = kb` THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [S2N_MLR_VALUE_TAC "s25" THEN S2N_MLR_MAIN_END_TAC;
        S2N_MLR_MAIN_END_TAC];
      (* An error in the loop: the result -1 *)
      S2N_MLR_MAIN_END_TAC];
    (* s2n_map_slot fails: the result -1 *)
    run THEN S2N_MLR_MAIN_END_TAC]);;
