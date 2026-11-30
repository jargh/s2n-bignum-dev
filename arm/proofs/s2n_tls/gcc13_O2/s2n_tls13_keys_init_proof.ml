(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the two theorems of s2n_tls13_keys_init_spec.ml.                *)
(*                                                                           *)
(* S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 follows s2n_hmac_new_proof.ml (the       *)
(* stack, the frame and the calls of s2n_hash_new are handled by copies of   *)
(* its helpers, with the prefix S2N_TKI_): the hash states that a path has   *)
(* not reached keep the zero implementation and context of the zeroed state  *)
(* (BYTES64_ZERO), and at the end of every path the four frames of the calls *)
(* made (padded with empty ones) give the relations, the freshness and the   *)
(* difference of the contexts and the frame of the whole call (CHAIN4).      *)
(*                                                                           *)
(* S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT: the error report   *)
(* for NULL keys, the error of s2n_hmac_hash_alg for an algorithm above 8,   *)
(* and for each algorithm from 0 to 8 (a case split, so that the hash        *)
(* algorithm and the length are numerals) the calls of s2n_hmac_hash_alg,    *)
(* s2n_hash_digest_size, s2n_blob_init (twice) and s2n_hmac_new, with the    *)
(* theorems of the first three specialized to the numerals and the theorem   *)
(* above for the last; the witnesses of the postcondition are read from the  *)
(* memory facts of the last state (WITNESS_TAC).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TKI_HMAC_NEW_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_new"; "plt_tls_get_addr"];;

let S2N_TLS13_KEYS_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_keys_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TKI_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TKI_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TKI_CONTAINED_TAC");;

let S2N_TKI_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TKI_CONTAINED_TAC in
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

let S2N_TKI_SUBSUMED_TAC =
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
      | _ -> S2N_TKI_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TKI_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TKI_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKI_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TKI_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKI_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TKI_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TKI_FLIP (MATCH_MP S2N_TKI_SUBREGION
                         (CONJ (S2N_TKI_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TKI_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TKI_STACK_BOUND = prove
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

let S2N_TKI_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TKI_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TKI_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption (a callee's postcondition).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TKI_COND_TAC =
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
(* Zero bytes inside a zeroed region.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_BYTES_ZERO = prove
 (`!(a:int64) n k l s.
     read (memory :> bytes(a,n)) s = 0 /\ k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s = 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `n = k + l + (n - (k + l))` (fun th -> ONCE_REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN SIMP_TAC[]);;

let S2N_TKI_BYTES64_ZERO = prove
 (`!(a:int64) n k s.
     read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s = word 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `k:num`; `8`; `s:armstate`]
    S2N_TKI_BYTES_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

(* The facts read (memory :> bytes64(word_add a (word k))) s = word 0 for    *)
(* the offsets ks, from the assumption read (memory :> bytes(a,n)) s = 0     *)

let S2N_TKI_ZERO_FIELDS_TAC a n ks =
  let s0 = `s0:armstate` in
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [a; mk_small_numeral n; mk_small_numeral k; s0]
                 S2N_TKI_BYTES64_ZERO) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
      DISCH_TAC]) ks;;

(* ------------------------------------------------------------------------- *)
(* The frames of four calls of s2n_hash_new that return each a new context   *)
(* or NULL (a path with fewer calls is padded with empty frames): the frame  *)
(* of the whole, the relations of the new contexts, that they are new, and   *)
(* that those that are not NULL are different.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_CHAIN4 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 m3 m4
    r1 r2 r3 r4.
     evp_md_ctx_frame mdr ko m r1 m1 /\
     (~(r1 = word 0) ==> (!a bs. ~mdr m r1 a bs) /\ mdr m1 r1 0 []) /\
     evp_md_ctx_frame mdr ko m1 r2 m2 /\
     (~(r2 = word 0) ==> (!a bs. ~mdr m1 r2 a bs) /\ mdr m2 r2 0 []) /\
     evp_md_ctx_frame mdr ko m2 r3 m3 /\
     (~(r3 = word 0) ==> (!a bs. ~mdr m2 r3 a bs) /\ mdr m3 r3 0 []) /\
     evp_md_ctx_frame mdr ko m3 r4 m4 /\
     (~(r4 = word 0) ==> (!a bs. ~mdr m3 r4 a bs) /\ mdr m4 r4 0 [])
     ==> evp_md_ctx_frame mdr ko m (word 0) m4 /\
         (r1 = word 0 \/ mdr m4 r1 0 []) /\
         (r2 = word 0 \/ mdr m4 r2 0 []) /\
         (r3 = word 0 \/ mdr m4 r3 0 []) /\
         (r4 = word 0 \/ mdr m4 r4 0 []) /\
         ALL (\c. c = word 0 \/ !a bs. ~mdr m c a bs) [r1; r2; r3; r4] /\
         s2n_tls13_keys_distinct_gcc13_O2 [r1; r2; r3; r4]`,
  let mdrt = `mdr:num->int64->num->byte list->bool` in
  let kept mt = mk_forall(`q:int64`,mk_forall(`a:num`,
    mk_forall(`bs:byte list`,
      mk_imp(mk_conj(`~(q:int64 = word 0)`,
                     list_mk_comb(mdrt,[`m:num`;`q:int64`;`a:num`;
                                        `bs:byte list`])),
             list_mk_comb(mdrt,[mt;`q:int64`;`a:num`;`bs:byte list`]))))) in
  let rel mt r = mk_imp(mk_neg(mk_eq(r,`word 0:int64`)),
                        list_mk_comb(mdrt,[mt;r;`0`;`[]:byte list`])) in
  let ne r q = mk_imp(mk_neg(mk_eq(r,`word 0:int64`)),mk_neg(mk_eq(r,q))) in
  REWRITE_TAC[evp_md_ctx_frame; s2n_tls13_keys_distinct_gcc13_O2;
              PAIRWISE; ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
                       [ASM_MESON_TAC[]; ALL_TAC])
   [ne `r1:int64` `r2:int64`; rel `m2:num` `r1:int64`;
    ne `r1:int64` `r3:int64`; ne `r2:int64` `r3:int64`;
    rel `m3:num` `r1:int64`; rel `m3:num` `r2:int64`;
    ne `r1:int64` `r4:int64`; ne `r2:int64` `r4:int64`;
    ne `r3:int64` `r4:int64`;
    kept `m1:num`; kept `m2:num`; kept `m3:num`; kept `m4:num`] THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

(* The antecedent of CHAIN4 for an empty frame                               *)

let S2N_TKI_EMPTY_FRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m.
     evp_md_ctx_frame mdr ko m (word 0) m /\
     (~(word 0:int64 = word 0) ==> (!a bs. ~mdr m (word 0) a bs) /\
                                   mdr m (word 0) 0 [])`,
  REWRITE_TAC[EVP_MD_CTX_FRAME_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path. The last state is the only one in the postcondition    *)
(* (POST_STATE); EXISTS_TAC gives the witnesses of an existential            *)
(* postcondition as the values of the given components in the assumptions    *)
(* about it (one that is not a variable if there is one); ZERO_SUBST         *)
(* substitutes the case facts r = word 0 of the NULL results; CHAIN_TAC      *)
(* applies CHAIN4 to the chain of the frames of the calls from the contents  *)
(* m of AWS-LC's region before the function.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TKI_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_TKI_POST_STATE" | s::_ -> s;;

let S2N_TKI_EXISTS_TAC comps =
  W(fun (asl,w) ->
    let s = S2N_TKI_POST_STATE w in
    let value c =
      let l = mk_comb(c,s) in
      let vs = mapfilter (fun (_,th) ->
        if is_eq(concl th) && lhand(concl th) = l then rand(concl th)
        else fail()) asl in
      if vs = [] then failwith "S2N_TKI_EXISTS_TAC: no value" else
      try find (fun v -> not(is_var v)) vs with Failure _ -> hd vs in
    MAP_EVERY (fun c -> EXISTS_TAC(value c)) comps);;

let S2N_TKI_ZERO_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(lhand c) && rand c = `word 0:int64`
    then SUBST_ALL_TAC th else NO_TAC));;

let S2N_TKI_CHAIN_TAC =
  W(fun (asl,w) ->
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,(p,b))
      | _ -> fail()) asl in
    let rec chain m =
      try let (p,b) = assoc m frs in (p,b)::chain b with Failure _ -> [] in
    let l = chain `m:num` in
    let lm = if l = [] then `m:num` else snd(last l) in
    let l4 = l @ replicate (`word 0:int64`,lm) (4 - length l) in
    let rs = map fst l4 and ms = map snd l4 in
    MP_TAC(ISPECL ([`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                    `m:num`] @ ms @ rs) S2N_TKI_CHAIN4) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL]; ALL_TAC] THEN
    REWRITE_TAC[ALL; s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE;
                s2n_tls13_keys_new_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN STRIP_ASSUME_TAC));;

(* The component read (memory :> bytes64(word_add b (word k)))               *)

let S2N_TKI_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* The postcondition of S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 for a non-NULL st   *)

let S2N_TKI_HN_POST_TAC =
  W(fun (asl,w) -> if not(is_exists w) then NO_TAC else
    S2N_TKI_CHAIN_TAC THEN
    S2N_TKI_EXISTS_TAC
     (map (S2N_TKI_BYTES64_COMP `st:int64`)
          [16; 72; 128; 184; 48; 104; 160; 216] @
      [`read (memory :> bytes(ka,kl))`]) THEN
    REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    ASM_REWRITE_TAC[]);;

let S2N_TKI_HN_END_TAC =
  S2N_TKI_ZERO_SUBST_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKI_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKI_HN_POST_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 = prove
 (S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2_STMT,
  let ex = S2N_TKI_HMAC_NEW_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let hn = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_TKI_REBASE 32
      (REWRITE_RULE[s2n_hash_state_gcc13_O2; LENGTH]
        S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hash_new",
     (fun k -> hn [`read X0 s`; `read (memory :> bytes(ka,kl)) s`;
                   `pc:num`; `read X30 s`; `stackpointer:int64`;
                   `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`;
                   `kl:num`; `mdr:num->int64->num->byte list->bool`;
                   `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k THEN
               S2N_TKI_COND_TAC)]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TKI_STACK_TAC 64 32 THEN S2N_TKI_SUBSTACK_TAC 64 32 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`;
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
  (* A NULL state *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_TKI_HN_END_TAC;
    ALL_TAC] THEN
  (* The four hash states, which are not NULL, and their zero fields *)
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_TKI_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 72; 128; 184] THEN
  prep THEN
  S2N_TKI_ZERO_FIELDS_TAC `st:int64` 432
    [16; 48; 72; 104; 128; 160; 184; 216] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `read (memory :> bytes(st,432)) s0 = 0`)) THEN
  run THEN S2N_TKI_HN_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT.       *)
(* ------------------------------------------------------------------------- *)

(* The HMAC algorithms from 0 to 8                                           *)

let S2N_TKI_ALG_CASES = prove
 (`!alg:int32. ~(8 < val alg)
     ==> alg = word 0 \/ alg = word 1 \/ alg = word 2 \/ alg = word 3 \/
         alg = word 4 \/ alg = word 5 \/ alg = word 6 \/ alg = word 7 \/
         alg = word 8`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(8 < n) <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/
                          n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[th] (ISPEC `alg:int32` WORD_VAL))]));;

(* A callee theorem th specialized to the value t of its variable v, with    *)
(* the algorithm tables, val of numerals and the comparisons of numerals     *)
(* evaluated                                                                 *)

let S2N_TKI_SPEC_RULE (v,t) th =
  let vs = fst(strip_forall(concl th)) in
  let v' = find (fun x -> fst(dest_var x) = v) vs in
  let vs' = filter ((<>) v') vs in
  let th1 = INST [t,v'] (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th1 in
  let th3 = REWRITE_RULE[s2n_hmac_hash_algs_gcc13_O2;
                         s2n_hash_digest_sizes_gcc13_O2] th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV EL_CONV THENC
                      DEPTH_CONV NUM_LT_CONV THENC
                      DEPTH_CONV WORD_RED_CONV) th3 in
  GENL vs' (REWRITE_RULE[] th4);;

(* The fact read wr s = v for a 32-bit register wr of the current state s,   *)
(* from the facts about the 64-bit register                                  *)

let S2N_TKI_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* The fact word_zx x1 = word k from read W1 s0 = word k                     *)

let S2N_TKI_WARG1_TAC =
  let state_fact t th = is_eq(concl th) && lhand(concl th) = t in
  FIRST_ASSUM(fun th ->
    if state_fact `read W1 s0` th then
      FIRST_ASSUM(fun xth ->
        if state_fact `read X1 s0` xth then
          ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES;
            READ_COMPONENT_COMPOSE; READ_ZEROTOP_32; xth] th)
        else NO_TAC)
    else NO_TAC);;

(* The theorem above for the call, at the stack pointer of keys_init's       *)
(* frame, with the offsets of its postcondition added up                     *)

let S2N_TKI_HMAC_NEW_TH =
  S2N_TKI_REBASE 64
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
       S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2));;

(* The predicates of the postcondition of a call expanded into their facts   *)
(* (the disjunctions as single facts), so that the next steps keep them      *)

let S2N_TKI_EXPAND_TAC =
  let defs = [s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2] in
  let names = map (fun th -> fst(dest_const(fst(strip_comb(lhs(snd
                  (strip_forall(concl th)))))))) defs in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV
            NORMALIZE_RELATIVE_ADDRESS_CONV) (REWRITE_RULE defs th)))
    | _ -> NO_TAC));;

(* The end of a path of keys_init: the witnesses of the postcondition are    *)
(* the implementations and contexts of the four hash states and the contents *)
(* of AWS-LC's region in the last state                                      *)

let S2N_TKI_KI_POST_TAC =
  W(fun (asl,w) -> if not(is_exists w) then NO_TAC else
    S2N_TKI_EXISTS_TAC
     (map (S2N_TKI_BYTES64_COMP `keys:int64`)
          [176; 232; 288; 344; 208; 264; 320; 376] @
      [`read (memory :> bytes(ka,kl))`]) THEN
    REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
                s2n_tls13_keys_gcc13_O2; s2n_hmac_hash_algs_gcc13_O2;
                s2n_hmac_digest_sizes_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; ARITH] THEN
    CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[s2n_tls13_keys_new_gcc13_O2;
                s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL]);;

let S2N_TKI_KI_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKI_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKI_KI_POST_TAC];;

(* The path for the HMAC algorithm k, with its hash algorithm h and the      *)
(* length d of its digests                                                   *)

let S2N_TKI_ALG_RUN_TAC k =
  let ex = S2N_TLS13_KEYS_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let h = el k [0;1;2;3;4;5;6;1;2] and d = el k [0;16;20;28;32;48;64;16;20] in
  let mkw n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let kw = mkw k and hw = mkw h and dw = mkw d in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let tha = S2N_TKI_SPEC_RULE ("alg",kw)
              S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and thd = S2N_TKI_SPEC_RULE ("alg",hw)
              S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and thb = S2N_TKI_SPEC_RULE ("size",dw)
              S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let std = [`pc:num`; `read X30 s`; `word_add stackpointer (word 64):int64`;
             `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_hash_alg",
     (fun k -> S2N_TKI_WREG_TAC `read W0` kw THEN
               S2N_SUBROUTINE_SIM_TAC (lth,ex,tha)
                 (`word_add keys (word 4):int64`::std) k);
     layout "s2n_hash_digest_size_fn",
     (fun k -> S2N_TKI_WREG_TAC `read W0` hw THEN
               S2N_SUBROUTINE_SIM_TAC (lth,ex,thd)
                 (`word_add keys (word 8):int64`::std) k);
     layout "s2n_blob_init",
     (fun k -> S2N_TKI_WREG_TAC `read W2` dw THEN
               S2N_SUBROUTINE_SIM_TAC (lth,ex,thb)
                 ([`read X0 s`; `read X1 s`] @ std) k);
     layout "s2n_hmac_new",
     (fun k -> S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TKI_HMAC_NEW_TH)
                 [`word_add keys (word 160):int64`;
                  `read (memory :> bytes(ka,kl)) s`; `pc:num`;
                  `read X30 s`; `stackpointer:int64`; `tga:int64`;
                  `nwf:int64`; `sk:num`; `ka:int64`; `kl:num`;
                  `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
               S2N_TKI_EXPAND_TAC)]);;

let S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_KEYS_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TKI_STACK_TAC 96 64 THEN S2N_TKI_SUBSTACK_TAC 96 64 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and drop_zero =
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `read (memory :> bytes(keys,592)) s0 = 0`)) in
  let run_null = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)])
  and run_bad = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_hash_alg",
     (fun k -> S2N_TKI_WREG_TAC `read W0` `word_zx(x1:int64):int32` THEN
       S2N_SUBROUTINE_SIM_TAC (lth,ex,
         S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
        [`word_zx(x1:int64):int32`; `word_add keys (word 4):int64`;
         `pc:num`; `read X30 s`; `word_add stackpointer (word 64):int64`;
         `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  let alg_of w =
    let t = find_term (fun t -> is_eq t &&
              (match lhand t with
                 Comb(Comb(Const("read",_),Const("W1",_)),_) -> true
               | _ -> false)) w in
    dest_small_numeral(rand(rand t)) in
  MAP_EVERY X_GEN_TAC
   [`keys:int64`; `alg:int32`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`;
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
   [ASM_REWRITE_TAC[] THEN prep THEN run_null THEN S2N_TKI_KI_END_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(keys:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(keys:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`keys:int64`; `592`; mk_small_numeral k]
                 S2N_TKI_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [4; 8; 16; 40; 64; 112; 160] THEN
  ASM_CASES_TAC `8 < val(alg:int32)` THENL
   [(* An algorithm above 8: the error of s2n_hmac_hash_alg, with the hash *)
    (* states still zero                                                   *)
    ASM_REWRITE_TAC[] THEN prep THEN S2N_WARG_TAC `alg:int32` `x1:int64` THEN
    S2N_TKI_ZERO_FIELDS_TAC `keys:int64` 592
     [176; 208; 232; 264; 288; 320; 344; 376] THEN
    drop_zero THEN run_bad THEN S2N_TKI_KI_END_TAC;
    ALL_TAC] THEN
  (* The algorithms from 0 to 8, with the HMAC state still zero at the call *)
  (* of s2n_hmac_new                                                        *)
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_TKI_ALG_CASES) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_LT_CONV) THEN REWRITE_TAC[] THEN
  W(fun (_,w) ->
    let k = alg_of w in
    prep THEN S2N_TKI_WARG1_TAC THEN
    MP_TAC(SPECL [`keys:int64`; `592`; `160`; `432`; `s0:armstate`]
      S2N_TKI_BYTES_ZERO) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                                    CONV_TAC NUM_REDUCE_CONV]; DISCH_TAC] THEN
    drop_zero THEN S2N_TKI_ALG_RUN_TAC k THEN S2N_TKI_KI_END_TAC));;
