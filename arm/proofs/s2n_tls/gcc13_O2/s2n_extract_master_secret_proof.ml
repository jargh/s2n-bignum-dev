(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extract_master_secret_spec.ml: for each of    *)
(* the two PRFs (a case split, so that the digest length is a numeral) and   *)
(* the cases of the type of the extract secret, the calls of s2n_blob_init,  *)
(* s2n_derive_secret_without_context, s2n_hmac_digest_size and               *)
(* s2n_extract_secret with their theorems specialized to the numerals        *)
(* (SPEC_RULE); the stack region of s2n_extract_secret is a window of that   *)
(* of the statement (REBASE2, GWINDOW_TAC), the zero bytes are read as a     *)
(* list (ZEROS), and the frames of AWS-LC's region are chained (CHAIN_TAC).  *)
(* The generic helpers are copies of those of                                *)
(* s2n_derive_secret_without_context_proof.ml and                            *)
(* s2n_derive_secret_proof.ml, with the prefix S2N_EMS_.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_master_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EXTRACT_MASTER_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extract_master_secret"];;


(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_EMS_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_EMS_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_EMS_CONTAINED_TAC");;

let S2N_EMS_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_EMS_CONTAINED_TAC in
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

let S2N_EMS_SUBSUMED_TAC =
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
      | _ -> S2N_EMS_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EMS_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EMS_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_EMS_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_EMS_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_EMS_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_EMS_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_EMS_FLIP (MATCH_MP S2N_EMS_SUBREGION
                         (CONJ (S2N_EMS_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_EMS_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_EMS_STACK_BOUND = prove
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

let S2N_EMS_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_EMS_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_EMS_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_NONZERO = prove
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

let S2N_EMS_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_EMS_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_EMS_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_EMS_GWINDOW = prove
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

let S2N_EMS_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_EMS_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_EMS_FLIP (MATCH_MP th (S2N_EMS_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_EMS_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_EMS_STACK_ABOVE) THEN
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
(* A callee theorem specialized to numerals for some of its variables, with  *)
(* val of numerals, the tables of digest lengths and the comparisons of      *)
(* numerals evaluated (leaving 2 EXP 64 alone); addresses in the writable    *)
(* data of the library are not NULL; the fact read wr s = v for a 32-bit     *)
(* register, and the substitution of a 32-bit argument.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_SPEC_RULE ilist th =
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

let S2N_EMS_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_EMS_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_EMS_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_EMS_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_EMS_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_EMS_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_EMS_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_EMS_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_EMS_WARG_TAC r w x =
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

let S2N_EMS_KA_TAC =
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

let S2N_EMS_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_EMS_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_EMS_KA_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The frames of AWS-LC's region composed (CHAIN), the end of a path, and    *)
(* the removal of the facts about a callee's stack window after its call.    *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

let rec S2N_EMS_CHAIN_TAC (asl,w) =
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
       CONJ_TAC THENL [ACCEPT_TAC th; S2N_EMS_CHAIN_TAC]) (asl,w)
  | _ -> failwith "S2N_EMS_CHAIN_TAC";;

let S2N_EMS_KA2_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    (REWRITE_TAC[UNWIND_THM1] THEN S2N_EMS_CHAIN_TAC) ORELSE
    W(fun (asl,w) ->
     let x,body = dest_exists w in
     let c1 = fst(dest_conj body) in
     let s = rand(lhand c1) in
     let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
     let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = ka) asl))) in
     EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN S2N_EMS_CHAIN_TAC));;

let S2N_EMS_END2_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_EMS_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_EMS_KA2_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The first n of the 48 zero bytes, as the list of n zero bytes.            *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_REPLICATE0 = prove
 (`!n. bytelist_of_num n 0 = REPLICATE n (word 0:byte)`,
  INDUCT_TAC THEN REWRITE_TAC[bytelist_of_num; REPLICATE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_EMS_ZEROS = prove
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
    REWRITE_TAC[READ_BYTES_EQ_BYTELIST; S2N_EMS_REPLICATE0] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The calls, for the PRF a with digests of hl bytes.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_BI_TH =
  S2N_EMS_SPEC_RULE ["size",`word 48:int32`]
    S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EMS_WD0 =
  S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EMS_WD_TH a =
  S2N_EMS_REBASE 1696
   (CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC
              ONCE_DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2;
                   s2n_tls13_label_gcc13_O2]
       (S2N_EMS_SPEC_RULE
         ["ist",`word 2:int32`; "olen",`48`;
          "alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
         S2N_EMS_WD0)));;

let S2N_EMS_HDS_TH a =
  S2N_EMS_SPEC_RULE ["alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EMS_ES_TH a hl =
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  S2N_EMS_REBASE2 848 848
   (S2N_EMS_SPEC_RULE ["alg",w32 a; "ssize",w32 hl; "ksize",w32 hl;
                      "psize",w32 hl]
     S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* The current contents of AWS-LC's region (the variable of the last         *)
(* callee's postcondition), as the ghost of the next callee that changes it, *)
(* so that the frames chain (a state term there would be dropped).           *)
(* ------------------------------------------------------------------------- *)

let S2N_EMS_KAV asl =
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),c),_) -> c = `memory :> bytes(ka:int64,kl)`
     | _ -> false)) asl)));;

let S2N_EMS_RUN_TAC a hl =
  let ex = S2N_EXTRACT_MASTER_SECRET_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let wd = S2N_EMS_WD_TH a and hds = S2N_EMS_HDS_TH a
  and es = S2N_EMS_ES_TH a hl in
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let g = mk_comb(mk_comb(`s2n_hmac_hash_gcc13_O2`,
                          `H:num->byte list->byte list`),
                  mk_small_numeral a)
  and b = mk_comb(`s2n_hmac_block_gcc13_O2`,mk_small_numeral a) in
  let derived = list_mk_comb(`tls_derive_secret`,
             [g; b; mk_small_numeral hl; `sb:byte list`;
              `tls_ascii "derived"`; `[]:(byte list)list`]) in
  let zeros = mk_comb(mk_comb(`REPLICATE:num->byte->byte list`,
                              mk_small_numeral hl),`word 0:byte`) in
  let zaddr = mk_comb(mk_comb(`word_add:int64->int64->int64`,`word pc:int64`),
                mk_comb(`word:num->int64`,
                        mk_small_numeral(layout "data_zero_value_bytes"))) in
  S2N_RUN_TAC (ex,
   [layout "s2n_blob_init",
    (fun k -> S2N_EMS_WREG_TAC `read W2` `word 48:int32` THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_EMS_BI_TH)
               [`word_add stackpointer (word 1752):int64`;
                `word_add stackpointer (word 1824):int64`; `pc:num`;
                `read X30 s`; `word_add stackpointer (word 1696):int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_derive_secret_without_context",
    (fun k -> S2N_EMS_WREG_TAC `read W1` `word 2:int32` THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,wd)
               [`conn:int64`; `word_add stackpointer (word 1752):int64`;
                `sec:int64`; `cs:int64`; `est:int32`; `sb:byte list`;
                `word_add stackpointer (word 1824):int64`; `word 48:int32`;
                `fips:byte`; `mds:num->int64`;
                `H:num->byte list->byte list`; `HL:num->num`; `m:num`;
                `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
                `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
                `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
                `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
                `ka:int64`; `kl:num`;
                `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_hmac_digest_size_fn",
    (fun k -> S2N_EMS_WREG_TAC `read W0` (w32 a) THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,hds)
               [`read X1 s`; `pc:num`; `read X30 s`;
                `word_add stackpointer (word 1696):int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_extract_secret",
    (fun k -> S2N_EMS_WREG_TAC `read W0` (w32 a) THEN
              S2N_EMS_GWINDOW_TAC 848 848 1872 THEN
              S2N_EMS_ABOVE2_TAC 848 848 1872 THEN
              W(fun (asl,_) -> let mv = S2N_EMS_KAV asl in
              S2N_SUBROUTINE_SIM_TAC (lth,ex,es)
               [`word_add stackpointer (word 1752):int64`;
                `word_add stackpointer (word 1776):int64`;
                `word_add stackpointer (word 1800):int64`;
                `word_add stackpointer (word 1824):int64`; derived;
                zaddr; zeros;
                `word_add conn (word s2n_tls13_secret_extract):int64`;
                `fips:byte`; `mds:num->int64`;
                `H:num->byte list->byte list`; `HL:num->num`;
                mv;
                `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
                `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
                `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
                `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
                `ka:int64`; `kl:num`;
                `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
              S2N_EMS_DROP_TAC
                `word_sub (word_add (stackpointer:int64) (word 848))
                          (word sk)`)]);;

(* ------------------------------------------------------------------------- *)
(* The proof: the cases of the type of the extract secret and of the PRF.    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep hl =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1872):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_EMS_STACK_TAC 1872 1696 THEN S2N_EMS_SUBSTACK_TAC 1872 1696 THEN
    S2N_EMS_SPNONZERO_TAC 1872 [1751; 1752; 1776; 1800; 1824] THEN
    S2N_EMS_PCNONZERO_TAC (layout "data_s2n_tls13_label_derived_secret") THEN
    SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         `read (memory :> bytes(word_add (word pc) (word 1221856),48)) s0`
      then ASSUME_TAC(MP (SPECL [`word_add (word pc) (word 1221856):int64`;
                                 mk_small_numeral hl; `s0:armstate`]
                               S2N_EMS_ZEROS)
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
  let path a hl = prep hl THEN S2N_EMS_RUN_TAC a hl THEN S2N_EMS_END2_TAC in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
    `sb:byte list`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1872 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASM_CASES_TAC `est:int32 = word 2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
  FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC
   (REWRITE_RULE[th] (ISPEC `alg:int32` (GSYM WORD_VAL)))) THEN
  alg_tac THENL [path 4 32; path 5 48; path 4 32; path 5 48]);;
