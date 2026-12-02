(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_extract_secret_spec.ml, in two lemmas.  *)
(*                                                                           *)
(* S2N_TES_OLD_LEMMA, for the cases other than est below 2 and stype 2 or 3: *)
(* the cases of the type (0, 1, 2, 3 or above) and of the current type (0 to *)
(* 3), with the 32-bit type given by facts about the ghost of the register   *)
(* (WFACT), or substituted (WARG) for the types above 3; on the two steps    *)
(* covered, the calls of s2n_extract_early_secret_for_schedule (in a window  *)
(* of the stack region, REBASE2) and s2n_extract_master_secret through the   *)
(* relocated slots of the table, split on the cases of their                 *)
(* postconditions. Its generic helpers are copies of those of                *)
(* s2n_derive_secret_without_context_proof.ml and s2n_derive_secret_proof.ml *)
(* with the prefix S2N_TES_.                                                 *)
(*                                                                           *)
(* S2N_TES_HS_LEMMA, for est below 2 and stype 2 or 3: the cases of est,     *)
(* stype and, for est 0, of the pre-shared key (none, of the PRF, or of      *)
(* another HMAC algorithm), with the stack region in the form of the heap    *)
(* tactics of utils/alloc_call.ml (a window of sk + 1872 bytes below the     *)
(* frame of 48). The calls: s2n_extract_early_secret_for_schedule and        *)
(* s2n_extract_master_secret by S2N_SUBROUTINE_SIM_TAC, with the separation  *)
(* facts of their windows added for the call only (WIN), and                 *)
(* s2n_extract_handshake_secret through the heap (SUB_TAC, with the snapshot *)
(* of the allocator), whose outcomes are split after the call. The facts     *)
(* about the initial state that are conditional on pointers not being NULL   *)
(* are dropped by the simulation; they are kept aside and rebuilt at the     *)
(* call from the frame of the steps since the initial state (SAVE and        *)
(* RECOVER). The helpers are copies of those of                              *)
(* s2n_extract_handshake_secret_proof.ml with the prefix S2N_TESH_.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_extract_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_extract_secret"; "plt_tls_get_addr"];;




(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TES_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TES_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TES_CONTAINED_TAC");;

let S2N_TES_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TES_CONTAINED_TAC in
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

let S2N_TES_SUBSUMED_TAC =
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
      | _ -> S2N_TES_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TES_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TES_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TES_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TES_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TES_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TES_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TES_FLIP (MATCH_MP S2N_TES_SUBREGION
                         (CONJ (S2N_TES_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TES_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TES_STACK_BOUND = prove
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

let S2N_TES_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TES_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TES_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_NONZERO = prove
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

let S2N_TES_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TES_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_TES_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_TES_GWINDOW = prove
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

let S2N_TES_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TES_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TES_FLIP (MATCH_MP th (S2N_TES_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TES_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TES_STACK_ABOVE) THEN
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

let S2N_TES_SPEC_RULE ilist th =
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

let S2N_TES_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_TES_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_TES_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_TES_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_TES_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_TES_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TES_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_TES_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TES_WARG_TAC r w x =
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

let S2N_TES_KA_TAC =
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

let S2N_TES_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TES_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TES_KA_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The facts word_zx x = v for a 32-bit register given by a fact read Wn s0  *)
(* = v with a numeral v; the folded forms of the comparisons with 3.         *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_WFACT_TAC r x =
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

let S2N_TES_HI3 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The entry addresses of functions of the image (offsets k with 0 < k <     *)
(* libs2n_size) are not NULL (CODENZ), for the tests of the methods read     *)
(* from the table.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_CODENONZERO = prove
 (`!pc k. pc + libs2n_size <= 2 EXP 64 /\ ~(k = 0) /\ k < libs2n_size
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `pc + k < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT; th]) THEN
  ASM_ARITH_TAC);;

let S2N_TES_CODENZ_TAC names =
  MAP_EVERY (fun n ->
    MP_TAC(SPECL [`pc:num`; mk_small_numeral(layout n)]
                 S2N_TES_CODENONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) names;;

(* ------------------------------------------------------------------------- *)
(* The calls of the methods, at the stack pointer of the frame.              *)
(* ------------------------------------------------------------------------- *)

(* Remove the facts about a callee's stack window after its call             *)

let S2N_TES_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

let S2N_TES_EESS_TH =
  S2N_TES_REBASE2 880 992 (REWRITE_RULE[WORD_ADD_0]
   S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TES_EMS_TH =
  S2N_TES_REBASE 1872
   (CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2;
                   s2n_tls13_label_gcc13_O2; WORD_ADD_0]
       S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_TES_AWS =
  [`tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_TES_RUN_TAC =
  let ex = S2N_TLS13_EXTRACT_SECRET_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_extract_early_secret_for_schedule",
    (fun k -> S2N_TES_GWINDOW_TAC 880 992 1920 THEN
              S2N_TES_ABOVE2_TAC 880 992 1920 THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TES_EESS_TH)
               ([`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`;
                 `mode:int32`; `eds:int32`; `psk:int64`; `palg:int32`;
                 `edata:int64`; `esize:int32`; `eb:byte list`; `fips:byte`;
                 `mds:num->int64`; `H:num->byte list->byte list`;
                 `HL:num->num`; `m:num`; `pc:num`; `read X30 s`;
                 `stackpointer:int64`] @ S2N_TES_AWS) k THEN
              S2N_TES_DROP_TAC
                `word_sub (word_add (stackpointer:int64) (word 880))
                          (word sk)`);
    layout "s2n_extract_master_secret",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TES_EMS_TH)
               ([`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`;
                 `word 2:int32`; `sb:byte list`; `fips:byte`;
                 `mds:num->int64`; `H:num->byte list->byte list`;
                 `HL:num->num`; `m:num`; `pc:num`; `read X30 s`;
                 `stackpointer:int64`] @ S2N_TES_AWS) k)]);;

let S2N_TES_LOOP_TAC =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                               is_cond(rand(concl th))) asl
      then S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                       NOCARRY_WORD_SUB; S2N_TES_HI3] THEN
           S2N_TES_RUN_TAC THEN loop (n - 1)
      else ALL_TAC) in
  S2N_TES_RUN_TAC THEN loop 6;;

(* ------------------------------------------------------------------------- *)
(* The end of a path, with the frames of AWS-LC's region.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_END2_TAC = S2N_TES_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)


let s2n_tesh_hidden = ref ([]:thm list);;

(* Writes into part of a live block that the snapshot does not record (as    *)
(* in s2n_tls13_compute_pq_shared_secret_proof.ml): the snapshot stays       *)
(* (S2N_TESH_SNAPSHOT_ASSIGNS_SUB, the version of ALLOC_SNAPSHOT_ASSIGNS of  *)
(* utils/alloc_call.ml for a range inside a live block b), and the range is  *)
(* inside the owned regions (S2N_TESH_EX_CONTAINED_SUB).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_SNAPSHOT_ASSIGNS_SUB = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont b a k.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM b (live h) /\ contained (a,k) b /\
     ALL (nonoverlapping (a,k)) blocks
     ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                ASSIGNS (memory :> bytes(a,k)) s s'
                ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let S2N_TESH_EX_CONTAINED_SUB = prove
 (`!b a k (l:(int64#num)list).
     EX (contained b) l /\ contained (a,k) b ==> EX (contained (a,k)) l`,
  REWRITE_TAC[FORALL_PAIR_THM; GSYM EX_MEM] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* Linear arithmetic on the values of 32-bit and 64-bit words, with their    *)
(* bounds and the bounds among the assumptions                               *)

let S2N_TESH_VAL_ARITH_TAC =
  REWRITE_TAC[VAL_WORD_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
              ADD_CLAUSES; LE_REFL] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) ->
      let c = concl th in
      if (is_binary "<" c || is_binary "<=" c) && type_of(lhand c) = `:num` &&
         not(can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "read")) c)
      then th else fail()) asl in
    let vb = map (fun v -> CONV_RULE(ONCE_DEPTH_CONV DIMINDEX_CONV)
                             (ISPEC (rand v) VAL_BOUND))
      (setify(find_terms (fun t -> match t with
          Comb(Const("val",_),v) -> is_var v
        | _ -> false) w)) in
    let facts = map (CONV_RULE NUM_REDUCE_CONV) (bnds @ vb) in
    POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC facts THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    ASM_ARITH_TAC);;

(* contained (word_add q (word w),k) (q,n) or contained (q,k) (q,n) from the *)
(* arithmetic facts among the assumptions                                    *)

let S2N_TESH_SUBCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),k)),
           Comb(Comb(Const(",",_),q),n)) ->
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        (if a = q then
           REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES]
         else
           REWRITE_TAC[WORD_RULE `word_sub (word_add q x) q:int64 = x`]) THEN
        S2N_TESH_VAL_ARITH_TAC
    | _ -> failwith "S2N_TESH_SUBCONTAINED_TAC");;

(* The blocks b with EX (contained b) regions among the assumptions          *)

let s2n_tesh_ex_blocks asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),
           Var("regions",_)) -> b
    | _ -> fail()) asl;;

(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml, with writes into parts   *)
(* of the candidate blocks as a third case                                   *)

let S2N_TESH_SNAPSHOT_FRAME_TAC =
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
    let ins = term_match [] pat snap in
    let th1 = INSTANTIATE ins th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let sub_th =
      let bv = genvar `:int64#num` and av = genvar `:int64`
      and kv = genvar `:num` in
      let th = INSTANTIATE ins
                (INST [bv,`b:int64#num`; av,`a:int64`; kv,`k:num`]
                  (SPEC_ALL S2N_TESH_SNAPSHOT_ASSIGNS_SUB)) in
      let th' = REWRITE_RULE[IMP_CONJ]
                 (INST [regions,`regions:(int64#num)list`] th) in
      GENL [bv; av; kv]
       (REWRITE_RULE[IMP_IMP] (MP (MP th' model_th) blocks_th)) in
    let cands = s2n_tesh_ex_blocks asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let sub_side_tac =
      MATCH_MP_TAC sub_th THEN
      FIRST(map (fun b ->
        EXISTS_TAC b THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[MEM] THEN NO_TAC;
          S2N_TESH_SUBCONTAINED_TAC;
          ALL_NONOVERLAPPING_TAC]) cands) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
                     sub_side_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL
                      [SUBSUMED_ASSIGNS_TAC;
                       (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
                       sub_side_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_TESH_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
      | r -> (try leaf_tac g with Failure msg ->
                failwith(msg ^ " at " ^ string_of_term r)) in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV(ALLOC_FRAME_CANON_CONV THENC
                             REWRITE_CONV[VAL_WORD_0; WORD_ADD_0])))))) THEN
    tac);;

let S2N_TESH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_TESH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The contents of the live blocks with a new block in front                 *)

let S2N_TESH_ALL_COND = prove
 (`!(f:int64#num->num) g p n v l.
     ALL (\(q,m). ~(q = p)) l /\ ALL (\b. f b = g b) l
     ==> ALL (\b. f b = (if b = (p,n) then v else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The state of the allocator and the contents function of the snapshot      *)

let s2n_tesh_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_tesh_snapshot";;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, inside the window of  *)
(* sk + 1872 bytes of the stack region: the facts about them from those      *)
(* about that window.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_WINDOW_CONTAINED = prove
 (`!(sp:int64) sk c.
     c <= sk + 1872 /\ (sk + 1872) + 48 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 1872)),sk + 1872)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 1872))):int64 =
    word((sk + 1872) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 1872) - c) MOD 2 EXP 64 = (sk + 1872) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TESH_SUB_NONOV = prove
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

(* contained (word_sub sp (word c),m) (word_sub sp (word d),n), for the      *)
(* windows of fixed size of the callees inside the stack region              *)

let S2N_TESH_WCONTAINED = prove
 (`!(sp:int64) c d m n.
     c <= d /\ d < 2 EXP 64 /\ (d - c) + m <= n
     ==> contained (word_sub sp (word c),m) (word_sub sp (word d),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
    word(d - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(d - c) MOD 2 EXP 64 = d - c` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TESH_WCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),
                Comb(Comb(Const(",",_),
                          Comb(Comb(Const("word_sub",_),sp),
                               Comb(Const("word",_),c))),m)),
           Comb(Comb(Const(",",_),
                     Comb(Comb(Const("word_sub",_),sp'),
                          Comb(Const("word",_),d))),n)) when sp = sp' ->
        MATCH_MP_TAC S2N_TESH_WCONTAINED THEN
        REPEAT CONJ_TAC THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num` &&
            not(can (find_term (fun t -> is_const t &&
                       mem (fst(dest_const t)) ["read"; "val"])) c)))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_TESH_WCONTAINED_TAC");;

let s2n_tesh_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_CONTAINED_TAC =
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
    | _ -> failwith "S2N_TESH_CONTAINED_TAC");;

let S2N_TESH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_TESH_CONTAINED_TAC ORELSE
     S2N_TESH_WCONTAINED_TAC) in
  let sub_tac (asl,w as g) =
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     MATCH_MP_TAC S2N_TESH_EX_CONTAINED_SUB THEN
     FIRST(map (fun b ->
       EXISTS_TAC b THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; S2N_TESH_SUBCONTAINED_TAC])
       (s2n_tesh_ex_blocks asl))) g in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (sub_tac THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_TESH_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_TESH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TESH_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_TESH_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_TESH_ALLOC_FINAL_STATE_TAC sv =
  S2N_TESH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_TESH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_FRAME_SPLIT_CONV =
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

let S2N_TESH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_TESH_FRAME_SPLIT_CONV tm in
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

let S2N_TESH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_TESH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_TESH_FINAL_TAC sv =
  S2N_TESH_IDEMPOT_TAC THEN S2N_TESH_ALLOC_FINAL_STATE_TAC sv;;

let S2N_TESH_STACK_BOUND = prove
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

let S2N_TESH_STACK_NORM_CONV =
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

let S2N_TESH_SNAPSHOT_TAC sv =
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

let S2N_TESH_SUB_NONOV_MOD = prove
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

(* A goal about the window of a callee, from a fact about the stack region   *)
(* (or its part below the stack pointer) by containment                      *)

let S2N_TESH_WINDOW_CONTAINED2 = prove
 (`!(sp:int64) sk c.
     c <= sk + 1872 /\ (sk + 1872) + 48 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 1872)),(sk + 1872) + 48)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 1872))):int64 =
    word((sk + 1872) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 1872) - c) MOD 2 EXP 64 = (sk + 1872) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TESH_WIN_GOAL_TAC =
  let win t = match t with
      Comb(Comb(Const(",",_),Comb(Const("val",_),
           Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
                Comb(Const("word",_),c)))),c') when c = c' -> c
    | _ -> failwith "win" in
  W(fun (asl,w) ->
    let x,y = match w with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),x),y) -> x,y
      | _ -> failwith "S2N_TESH_WIN_GOAL_TAC" in
    let left,c = try true,win x with Failure _ -> false,win y in
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 1872) + 48 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1872`) in
    let cths = map (fun th -> MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`;
                                                c] th) (CONJ cle bth))
                   [S2N_TESH_WINDOW_CONTAINED; S2N_TESH_WINDOW_CONTAINED2] in
    let m = (if left then CONJUNCT1 else CONJUNCT2) S2N_TESH_SUB_NONOV_MOD in
    FIRST(map (fun cth -> FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MATCH_MP m (CONJ cth th)))) cths));;

let S2N_TESH_RESOLVE_TAC =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    MAP_EVERY (fun th ->
      if is_imp(concl th) && mem (lhand(concl th)) cs
      then STRIP_ASSUME_TAC(MP th (ASSUME(lhand(concl th))))
      else ALL_TAC) !s2n_tesh_hidden) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let rec S2N_TESH_SIDE_TAC g =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  (CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
   ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
   TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
    W(fun (asl,w) ->
      if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
    S2N_TESH_WIN_GOAL_TAC ORELSE
    NONOVERLAPPING_TAC ORELSE
    (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                          NO_TAC) ORELSE
    W(fun (asl,w) ->
      if is_imp w
      then DISCH_TAC THEN S2N_TESH_RESOLVE_TAC THEN S2N_TESH_SIDE_TAC
      else NO_TAC) ORELSE
    FAIL_TAC "SIDE_TAC")) g;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

(* Writes of no bytes, in the frames of callees for empty blobs              *)

let S2N_TESH_ASSIGNS_EMPTY = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; bytes] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  MP_TAC(EXTENSIONALLY_VALID_COMPONENT_CONV
   `extensionally_valid_component (memory:(armstate,int64->byte)component)`)
  THEN REWRITE_TAC[EXTENSIONALLY_VALID_COMPONENT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]));;
let S2N_TESH_MAYCHANGE_EMPTY = prove
 (`!a:int64 l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_TESH_ASSIGNS_EMPTY; SEQ_ID]);;

(* word_add (word_add x (word a)) (word b) as word_add x (word(a + b)),      *)
(* the form of the simulation (the callee's fields at offsets of a struct    *)
(* inside the connection)                                                    *)

let S2N_TESH_ADDR_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]) in
  TOP_DEPTH_CONV
   (REWR_CONV lemma THENC RAND_CONV(RAND_CONV(TRY_CONV NUM_ADD_CONV)));;

let S2N_TESH_SUB_TAC (execth,subth) =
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
    S2N_TESH_IDEMPOT_TAC THEN
    S2N_TESH_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; VAL_WORD_0;
                   S2N_TESH_MAYCHANGE_EMPTY; READ_MEMORY_BYTES_TRIVIAL;
                   fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_TESH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_TESH_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_TESH_ADDR_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      TRY(MATCH_MP_TAC S2N_TESH_ALL_COND THEN ASM_REWRITE_TAC[] THEN
          NO_TAC) THEN
      FAIL_TAC "SUB_TAC: precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_TESH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_TESH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Val forms of the facts that pointers are not NULL, and the implications   *)
(* of a postcondition resolved by the facts (as in                           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;
(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, added just before a   *)
(* call and removed after it (every store checks the memory facts against    *)
(* all the separation facts): their facts from those (in the modular form of *)
(* NONOVERLAPPING_CLAUSES) of the window of sk + 1872 bytes.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_WINDOW_MOD_TAC c =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 1872) + 48 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1872`) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                         S2N_TESH_WINDOW_CONTAINED) (CONJ cle bth) in
    let m1,m2 = CONJ_PAIR S2N_TESH_SUB_NONOV_MOD in
    let r2 = CONJUNCT2 S2N_TESH_SUB_NONOV in
    let reg = `(word_sub stackpointer (word(sk + 1872)):int64,sk + 1872)` in
    let vreg =
      `(val(word_sub stackpointer (word(sk + 1872)):int64),sk + 1872)` in
    let cs = map (concl o snd) asl in
    let add th = if mem (concl th) cs then ALL_TAC else ASSUME_TAC th in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
          when r = vreg -> add(MATCH_MP m1 (CONJ cth th))
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
          when r = vreg -> add(MATCH_MP m2 (CONJ cth th))
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = reg -> add(MATCH_MP r2 (CONJ cth th))
      | _ -> ALL_TAC) asl);;

let S2N_TESH_UNWINDOW_TAC c =
  let wt = mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                           `stackpointer:int64`),
                   mk_comb(`word:num->int64`,c)) in
  let is_sep tm =
    match tm with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),_) -> true
    | Comb(Comb(Const("nonoverlapping",_),_),_) -> true
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_sep(concl th) && free_in wt (concl th))));;

let S2N_TESH_WINDOWED c tac k =
  if c = `sk + 1872` then tac k else
  S2N_TESH_WINDOW_MOD_TAC c THEN tac k THEN S2N_TESH_UNWINDOW_TAC c;;
let S2N_TESH_RUN_UNTIL_TAC =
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

let s2n_tesh_model_th asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),
           _),_),_),_),_) -> true | _ -> false) asl);;

let s2n_tesh_is_regions_fact tm =
  match tm with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),
         Var("regions",_)) -> true
  | _ -> false;;

let S2N_TESH_HIDE_TAC =
  let t = `word_sub stackpointer (word(sk + 1872)):int64` in
  let hide th =
    free_in t (concl th) && not(s2n_tesh_is_regions_fact(concl th)) in
  W(fun (asl,w) ->
    let hs = filter (fun (_,th) -> hide th) asl in
    s2n_tesh_hidden := map snd hs;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check hide)));;


let S2N_TESH_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* The stack region (the frame of 48 bytes above the window), in the form    *)
(* of the separation facts                                                   *)

let s2n_tesh_stack_reg =
  `(val(word_sub stackpointer (word(sk + 1872)):int64),(sk + 1872) + 48)`;;

let S2N_TESH_WIN_FACTS c =
  let reg = `(word_sub stackpointer (word(sk + 1872)):int64,sk + 1872)` in
  let vreg =
    `(val(word_sub stackpointer (word(sk + 1872)):int64),sk + 1872)` in
  let sreg = s2n_tesh_stack_reg in
  let full = (c = `sk + 1872`) in
  let win th = match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),r') ->
        r = vreg || r' = vreg || (not full && (r = sreg || r' = sreg))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) -> r = reg
    | _ -> false in
  let ths = filter win !s2n_tesh_hidden in
  let bth = ASSUME `(sk + 1872) + 48 <= 2 EXP 64` in
  let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1872`) in
  let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                       S2N_TESH_WINDOW_CONTAINED) (CONJ cle bth) in
  let cth2 = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                        S2N_TESH_WINDOW_CONTAINED2) (CONJ cle bth) in
  let m1,m2 = CONJ_PAIR S2N_TESH_SUB_NONOV_MOD in
  let r2 = CONJUNCT2 S2N_TESH_SUB_NONOV in
  map (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
        when r = sreg -> MATCH_MP m1 (CONJ cth2 th)
    | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
        when r = sreg -> MATCH_MP m2 (CONJ cth2 th)
    | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
        when r = vreg -> if full then th else MATCH_MP m1 (CONJ cth th)
    | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
        when r = vreg -> if full then th else MATCH_MP m2 (CONJ cth th)
    | _ -> if full then th else MATCH_MP r2 (CONJ cth th)) ths;;

let S2N_TESH_WIN_TAC c tac k =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let added = filter (fun th -> not(mem (concl th) cs))
                       (S2N_TESH_WIN_FACTS c) in
    let acs = map concl added in
    MAP_EVERY ASSUME_TAC added THEN
    tac k THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> mem (concl th) acs))));;


let s2n_tesh_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;


let S2N_TESH_SPLIT_OUTCOME_TAC sv =
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && vfree_in sv (concl th)));;


(* ------------------------------------------------------------------------- *)
(* Facts about the initial state that are conditional (an implication whose  *)
(* conclusion reads the state): the simulation drops them at the first step, *)
(* so they are kept aside (SAVE) and rebuilt for a later state from the      *)
(* frame of the steps since the initial state (RECOVER), each read by a      *)
(* frame invariant proved component by component (READ_FRAME_TAC), with the  *)
(* separation facts that the conditions give.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_READ_FRAME_TAC =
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
    | _ -> failwith "S2N_TESH_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let s2n_tesh_cond0 = ref ([]:thm list);;

let S2N_TESH_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    s2n_tesh_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th else fail()) asl;
    ALL_TAC);;

let s2n_tesh_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

(* The separation facts of a structure from the stack region, for the        *)
(* windows of the callees inside it (whose frames the steps include)         *)

let S2N_TESH_STACK_WINS asl ths =
  let bth = snd(find (fun (_,th) ->
    concl th = `(sk + 1872) + 48 <= 2 EXP 64`) asl) in
  let m1,m2 = CONJ_PAIR S2N_TESH_SUB_NONOV_MOD in
  let cont c =
    MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                    S2N_TESH_WINDOW_CONTAINED2)
     (CONJ (ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1872`)) bth) in
  let wins = [`sk + 992`; `sk + 1872`] in
  flat(map (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
        when r = s2n_tesh_stack_reg ->
        map (fun c -> MATCH_MP m2 (CONJ (cont c) th)) wins
    | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
        when r = s2n_tesh_stack_reg ->
        map (fun c -> MATCH_MP m1 (CONJ (cont c) th)) wins
    | _ -> []) ths);;

let rec S2N_TESH_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl @ !s2n_tesh_hidden) in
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
        | _ -> fail()) (map snd asl @ !s2n_tesh_hidden)) blks) in
    let wins = S2N_TESH_STACK_WINS asl rths in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons @ wins) @ asl in
    DISCH c (S2N_TESH_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (S2N_TESH_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (S2N_TESH_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if s2n_tesh_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (S2N_TESH_KEEP_RULE asl tr_th l2))
  else if s2n_tesh_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),S2N_TESH_READ_FRAME_TAC) in
    let pth = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ pth tr_th))
  else th;;

let S2N_TESH_RECOVER_TAC sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(S2N_TESH_KEEP_RULE asl tr_th th))
              !s2n_tesh_cond0);;

(* kv and rest after digest calls; the freeable keys at the new contents     *)

let S2N_TESH_KV_FRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m p m1.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m p m1
     ==> kv m1 = kv m /\ rest m1 = rest m`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let S2N_TESH_FREEABLE_EQ = prove
 (`!(kv:num->int64->kex_obj option) m m1 ks.
     kv m1 = kv m
     ==> (s2n_evp_keys_freeable kv m ks <=> s2n_evp_keys_freeable kv m1 ks)`,
  SIMP_TAC[s2n_evp_keys_freeable]);;

(* At the state s, with the contents m1 of AWS-LC's region after the digest  *)
(* calls: the facts about kv m restated for kv m1                            *)

let S2N_TESH_KV_TAC =
  W(fun (asl,w) ->
    let fr = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;_;_]) -> m = `m:num`
      | _ -> false) asl) in
    let dth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    let kth = CONJUNCT1(MATCH_MP S2N_TESH_KV_FRAME (CONJ dth fr)) in
    let kvm = rhs(concl kth) in
    RULE_ASSUM_TAC(fun th ->
      if free_in kvm (concl th) then REWRITE_RULE[SYM kth] th else th) THEN
    RULE_ASSUM_TAC(fun th ->
      match strip_comb(concl th) with
        (Const("s2n_evp_keys_freeable",_),[_;m;ks]) when m = `m:num` ->
          EQ_MP (SPEC ks (MATCH_MP S2N_TESH_FREEABLE_EQ kth)) th
      | _ -> th));;


let s2n_tesh_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_tesh_snapshot";;


let S2N_TESH_FRAME_MD = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m (word 0) m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame;
              s2n_ehs_frame_gcc13_O2; MEM; ALL] THEN
  MESON_TAC[]);;

let S2N_TESH_FRAME_KEX0 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_kex_frame kv ko2 m (word 0) m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_kex_frame;
              s2n_ehs_frame_gcc13_O2; MEM; ALL] THEN
  MESON_TAC[]);;

let S2N_TESH_FRAME_KEYS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m ks m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     s2n_evp_keys_frame kv ko2 m ks m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; s2n_evp_keys_frame;
              s2n_ehs_frame_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_TESH_FRAME_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) kv (rest:num->K) m ks m1 ks' m2.
     s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m1 /\
     s2n_ehs_frame_gcc13_O2 mdr kv rest m1 ks' m2
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m (APPEND ks ks') m2`,
  REWRITE_TAC[s2n_ehs_frame_gcc13_O2; MEM_APPEND; ALL_APPEND;
              GSYM ALL_MEM] THEN
  MESON_TAC[]);;


let s2n_tesh_norm_live hh =
  W(fun (asl,w) ->
    try
      let lth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
        | _ -> false) asl) in
      RULE_ASSUM_TAC(fun th -> if concl th = concl lth then th
                               else REWRITE_RULE[lth] th)
    with Failure _ -> ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The postcondition at the final state: the frames of AWS-LC's region       *)
(* composed into s2n_ehs_frame_gcc13_O2 from m, the contents of the region   *)
(* and the state of the allocator as the witnesses, and the facts.           *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_FRAMES_TAC =
  W(fun (asl,w) ->
    let dth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    let conv th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;p;_]) when p = `word 0:int64` ->
          MATCH_MP S2N_TESH_FRAME_MD (CONJ dth th)
      | (Const("evp_kex_frame",_),[_;_;_;p;_]) when p = `word 0:int64` ->
          MATCH_MP S2N_TESH_FRAME_KEX0 (CONJ dth th)
      | (Const("s2n_evp_keys_frame",_),_) ->
          MATCH_MP S2N_TESH_FRAME_KEYS (CONJ dth th)
      | (Const("s2n_ehs_frame_gcc13_O2",_),_) -> th
      | _ -> failwith "conv" in
    let fs = mapfilter (conv o snd) asl in
    let src th = match strip_comb(concl th) with
        (_,[_;_;_;m;_;_]) -> m | _ -> failwith "src"
    and dst th = rand(concl th) in
    let rec chain th =
      match filter (fun th' -> src th' = dst th) fs with
        th'::_ -> chain(REWRITE_RULE[APPEND; APPEND_NIL]
                         (MATCH_MP S2N_TESH_FRAME_TRANS (CONJ th th')))
      | [] -> th in
    let starts = filter (fun th -> src th = `m:num`) fs in
    if starts = [] then ALL_TAC else ASSUME_TAC(chain(hd starts)));;

let S2N_TESH_POST_TAC =
  S2N_TESH_FRAMES_TAC THEN
  W(fun (asl,w) ->
    let sv = rand(lhand(fst(dest_conj w))) in
    let mv = s2n_tesh_value asl `read (memory :> bytes(ka:int64,kl:num))` sv in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s) -> s = sv
      | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    REWRITE_TAC[s2n_tcss_wiped_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN
    TRY(EXISTS_TAC mv) THEN TRY(EXISTS_TAC hv) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(EXPAND_TAC "cw") THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The steps through the Handshake Secret (est below 2, stype 2 or 3): the   *)
(* statement of the case, its set-up with the stack region of the heap       *)
(* tactics, the calls of the three methods and the end of a path.            *)
(* ------------------------------------------------------------------------- *)

let s2n_tes_case_stmt neg =
  let vs,bod = strip_forall
    S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let c = `val(est:int32) < 2 /\ 2 <= val(stype:int32) /\ val stype <= 3` in
  list_mk_forall(vs,mk_imp((if neg then mk_neg c else c),bod));;

let s2n_tesh_vars1 =
  [`conn:int64`; `stype:int32`; `sec:int64`; `cs:int64`; `alg:int32`;
   `est:int32`; `hs:int64`; `sb:byte list`; `mode:int32`; `eds:int32`;
   `psk:int64`; `palg:int32`; `edata:int64`; `esize:int32`;
   `eb:byte list`; `fips:byte`; `mds:num->int64`;
   `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
   `returnaddress:int64`];;

let s2n_tesh_vars2 =
  [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
   `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
   `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
   `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
   `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
   `config:int64`; `override:int64`; `cpolicy:int64`; `prefs:int64`;
   `scurve:int64`; `spkey:int64`; `ccurve:int64`; `cpkey:int64`;
   `own:int64`; `peer:int64`; `iana:int16`; `g:num`; `k:num`;
   `pp:byte list`; `kssd:int64`; `kssz:int32`; `kss:byte list`;
   `kg:int64`; `kem:int64`; `curve:int64`; `kfirst:byte`; `ksl:int16`;
   `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
   `spiana:int16`; `cpiana:int16`; `pcurve:int64`; `hown:int64`;
   `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`;
   `hg:num`; `hk:num`; `hpp:byte list`; `b1:num`; `b2:num`; `b3:num`;
   `b4:num`; `b5:num`; `b6:num`; `ad:int64`; `asz:int32`; `aal:int32`;
   `ag:byte`; `len:int32`; `es:int32`; `ss:byte list`; `h:H`;
   `cont:int64#num->num`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `gkf:int64`; `kff:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`;
   `kdf:int64`; `spf:int64`; `dvf:int64`; `cff:int64`; `pff:int64`;
   `kv:num->int64->kex_obj option`; `ko2:num->K`; `rest:num->K`;
   `dh:num->num->byte list->byte list`];;

(* The set-up: the case assumed, its conditional parts resolved, the stack   *)
(* region as the frame of 48 bytes with the window of sk + 1872 bytes below  *)

let s2n_tesh_setup_tac =
  MAP_EVERY X_GEN_TAC s2n_tesh_vars1 THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC s2n_tesh_vars2 THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(est:int32) < val(stype:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `sk + 1920 = (sk + 1872) + 48`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS; WORD_ADD_0] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 15 th [] in
    MAP_EVERY ASSUME_TAC fs THEN S2N_TLS_CONTRACTS_TAC (el 3 fs) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 1872) + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_TESH_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  (let t = `word_sub (word_add stackpointer (word 48)) (word(sk + 1872)):int64`
   in REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        free_in t (concl th))))) THEN
  (SUBGOAL_THEN `EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <= 48`
   ASSUME_TAC THENL
    [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
       concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
     REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
     CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
     ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The callees: s2n_extract_early_secret_for_schedule and                    *)
(* s2n_extract_master_secret at the stack pointer of the calls, with the     *)
(* state predicates of their preconditions expanded, and                     *)
(* s2n_extract_handshake_secret through the heap tactics.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TESH_EXPAND th =
  REWRITE_RULE[WORD_ADD_0]
   (CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2]
       th));;

let S2N_TESH_EESS_TH =
  S2N_TESH_EXPAND
   S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TESH_EMS_TH =
  S2N_TESH_EXPAND S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TESH_EHS_TH =
  S2N_TESH_EXPAND
   S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_tesh_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;
let s2n_tesh_ex = S2N_TLS13_EXTRACT_SECRET_GCC13_O2_EXEC;;

let S2N_TESH_AWS =
  [`tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let s2n_tesh_extract_value asl s =
  s2n_tesh_value asl
   `read (memory :> bytelist(word_add conn (word 184),hl))` s;;

let s2n_tesh_eess k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  W(fun (asl,w) ->
    let mv = s2n_tesh_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    S2N_TESH_WIN_TAC `sk + 992`
     (S2N_SUBROUTINE_SIM_TAC (s2n_tesh_lth,s2n_tesh_ex,S2N_TESH_EESS_TH)
       ([`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `mode:int32`;
         `eds:int32`; `psk:int64`; `palg:int32`; `edata:int64`;
         `esize:int32`; `eb:byte list`; `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`; mv; `pc:num`;
         `read X30 s`; `stackpointer:int64`] @ S2N_TESH_AWS)) k) THEN
  TRY(S2N_TESH_SPLIT_OUTCOME_TAC s') THEN
  (* the key's early secret of the length of the digests *)
  TRY(FIRST_ASSUM(fun eth ->
        if concl eth = `val(esize:int32) = hl`
        then RULE_ASSUM_TAC(fun th ->
               if vfree_in s' (concl th) &&
                  free_in `val(esize:int32)` (concl th)
               then REWRITE_RULE[eth] th else th)
        else NO_TAC));;

let s2n_tesh_ems k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  W(fun (asl,w) ->
    let mv = s2n_tesh_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    let sbv = s2n_tesh_extract_value asl s in
    S2N_TESH_WIN_TAC `sk + 1872`
     (S2N_SUBROUTINE_SIM_TAC (s2n_tesh_lth,s2n_tesh_ex,S2N_TESH_EMS_TH)
       ([`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`;
         `word 2:int32`; sbv; `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`; mv; `pc:num`;
         `read X30 s`; `stackpointer:int64`] @ S2N_TESH_AWS)) k) THEN
  TRY(S2N_TESH_SPLIT_OUTCOME_TAC s');;

let s2n_tesh_ehs_args sbv mv hh cc =
  [`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `word 1:int32`; sbv;
   `config:int64`; `override:int64`; `cpolicy:int64`; `prefs:int64`;
   `scurve:int64`; `spkey:int64`; `ccurve:int64`; `cpkey:int64`;
   `mode:int32`; `own:int64`; `peer:int64`; `iana:int16`; `g:num`; `k:num`;
   `pp:byte list`; `kssd:int64`; `kssz:int32`; `kss:byte list`;
   `kg:int64`; `kem:int64`; `curve:int64`; `kfirst:byte`; `ksl:int16`;
   `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
   `spiana:int16`; `cpiana:int16`; `pcurve:int64`; `hown:int64`;
   `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`;
   `hg:num`; `hk:num`; `hpp:byte list`; `b1:num`; `b2:num`; `b3:num`;
   `b4:num`; `b5:num`; `b6:num`; `ad:int64`; `asz:int32`; `aal:int32`;
   `ag:byte`; `len:int32`; `es:int32`; `ss:byte list`; `fips:byte`;
   `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`; mv; hh;
   cc; `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`;
   `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
   `cpf:int64`; `mmf:int64`; `msf:int64`; `gkf:int64`; `kff:int64`;
   `kcf:int64`; `eff:int64`; `cxf:int64`; `kdf:int64`; `spf:int64`;
   `dvf:int64`; `cff:int64`; `pff:int64`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
   `kv:num->int64->kex_obj option`; `ko2:num->K`; `rest:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`];;

(* After s2n_extract_handshake_secret: the outcome (already split into its   *)
(* three cases by the call), the wiped key shares as facts, and the          *)
(* snapshot of the allocator again (the kept blocks under the contents cw,   *)
(* or the blocks of h under cont)                                            *)

let S2N_TESH_EHS_OUTCOME_TAC k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_tcss_wiped_gcc13_O2]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && vfree_in s' (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  W(fun (asl,w) ->
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),sv) -> sv = s'
      | _ -> false) asl) in
    let hh = rand(rator(concl hth)) in
    let lhh = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
      | _ -> false) asl) in
    let mth = s2n_tesh_model_th asl in
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),s)),_))),_) -> s = s'
      | _ -> false) asl) in
    let pr,l = dest_comb(concl ath) in
    let b,bod = dest_abs(rand pr) in
    let r = rand bod in
    (if is_cond r then
       let f = mk_abs(b,r) in
       let g = vsubst [s',`s:armstate`; hh,`hh:H`]
         `ALL (\b. read (memory :> bytes b) (s:armstate) =
                   (cw:int64#num->num) b) (live(hh:H))` in
       ABBREV_TAC(mk_eq(`cw:int64#num->num`,f)) THEN
       SUBGOAL_THEN g ASSUME_TAC THENL
        [EXPAND_TAC "cw" THEN REWRITE_TAC[] THEN
         (if l = mk_comb(`live:H->(int64#num)list`,hh) then ACCEPT_TAC ath
          else REWRITE_TAC[lhh] THEN ACCEPT_TAC ath);
         ALL_TAC]
     else
       ASSUME_TAC(REWRITE_RULE[SYM lhh] ath)) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth))) THEN
    S2N_TESH_SNAPSHOT_TAC s');;

let s2n_tesh_ehs k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_TESH_RECOVER_TAC s THEN TRY S2N_TESH_KV_TAC THEN
  W(fun (asl,w) ->
    let hh,cc = s2n_tesh_snapshot asl in
    let mv = s2n_tesh_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    let sbv = s2n_tesh_extract_value asl s in
    S2N_TESH_WIN_TAC `sk + 1872`
     (S2N_TESH_SUB_TAC (s2n_tesh_ex,S2N_TESH_EHS_TH)
       (s2n_tesh_ehs_args sbv mv hh cc)) k) THEN
  S2N_TESH_EHS_OUTCOME_TAC k;;

(* The run, with the branches of the loop resolved                           *)

let S2N_TESH_WFACT_TAC r x =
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

let S2N_TESH_RUN1_TAC =
  S2N_TESH_RUN_UNTIL_TAC (s2n_tesh_ex,
   [layout "s2n_extract_early_secret_for_schedule", s2n_tesh_eess;
    layout "s2n_extract_handshake_secret", s2n_tesh_ehs;
    layout "s2n_extract_master_secret", s2n_tesh_ems], []);;

let S2N_TESH_RUN_TAC =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                               is_cond(rand(concl th))) asl
      then S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                       NOCARRY_WORD_SUB; S2N_TES_HI3] THEN
           S2N_TESH_RUN1_TAC THEN loop (n - 1)
      else ALL_TAC) in
  S2N_TESH_RUN1_TAC THEN loop 8;;

(* The frame of 48 bytes inside the stack region, and the separation facts   *)
(* of the frame from those of the stack region (which HIDE_TAC hides)        *)

let S2N_TESH_FRAME_CONTAINED = prove
 (`!(sp:int64) sk.
     (sk + 1872) + 48 <= 2 EXP 64
     ==> contained (sp,48) (word_sub sp (word(sk + 1872)),(sk + 1872) + 48)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (sp:int64) (word_sub sp x) = x`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 1872) MOD 2 EXP 64 = sk + 1872` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let s2n_tesh_setify_thms l =
  let rec go seen l = match l with
      [] -> []
    | th::t -> if mem (concl th) seen then go seen t
               else th :: go (concl th :: seen) t in
  go [] l;;

let S2N_TESH_FRAMEPART_TAC =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 1872) + 48 <= 2 EXP 64`) asl) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`]
                         S2N_TESH_FRAME_CONTAINED) bth in
    let m1,m2 = CONJ_PAIR S2N_TESH_SUB_NONOV_MOD in
    let sreg = s2n_tesh_stack_reg in
    let cs = map (concl o snd) asl in
    let ths = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
          when r = sreg -> MATCH_MP m1 (CONJ cth th)
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
          when r = sreg -> MATCH_MP m2 (CONJ cth th)
      | _ -> fail()) (!s2n_tesh_hidden @ map snd asl) in
    let news = filter (fun th -> not(mem (concl th) cs)) ths in
    MAP_EVERY ASSUME_TAC (s2n_tesh_setify_thms news));;

let s2n_tesh_init =
  S2N_TESH_VALS_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_TESH_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_TESH_HIDE_TAC THEN S2N_TESH_FRAMEPART_TAC THEN
  S2N_TES_CODENZ_TAC ["s2n_extract_early_secret_for_schedule";
                      "s2n_extract_handshake_secret";
                      "s2n_extract_master_secret"] THEN
  S2N_TESH_WFACT_TAC `read W1 s0` `x1:int64` THEN
  S2N_TESH_SAVE_TAC;;

(* The contents of the kept blocks, from the fact about cw over the live     *)
(* blocks of the final heap                                                  *)

let S2N_TESH_CW_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),_),
             Comb(Var("cw",_),_)))),_) -> true
      | _ -> false)) THEN
  EXPAND_TAC "cw" THEN REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let eqs = filter (fun (_,th) -> is_eq(concl th) &&
      (match lhand(concl th) with Comb(Var("live",_),_) -> true
                                | _ -> false)) asl in
    REWRITE_TAC (map snd eqs)) THEN
  TRY(DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let s2n_tesh_fin =
  W(fun (asl,w) -> S2N_TESH_FINAL_TAC (rand w)) THEN
  S2N_TESH_POST_TAC THEN
  TRY(S2N_TESH_CW_TAC THEN NO_TAC);;

(* The cases of est (0 or 1), stype (2 or 3) and, for est 0, of the key      *)

(* ------------------------------------------------------------------------- *)
(* The steps through the Handshake Secret: the cases of est (0 or 1), stype  *)
(* (2 or 3) and, for est 0, of the pre-shared key (none, of the PRF, or of   *)
(* another HMAC algorithm, which s2n_extract_early_secret_for_schedule       *)
(* rejects).                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_tesh_red_tac =
  REWRITE_TAC[s2n_tes_secret_gcc13_O2; s2n_tes_next_gcc13_O2; LET_DEF;
              LET_END_DEF] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                      NUM_LE_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[] o
                 CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                                      NUM_EQ_CONV))) THEN
  REWRITE_TAC[];;

let s2n_tesh_hl_tac =
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2`;;

let s2n_tesh_resolve t =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC));;

let s2n_tesh_esize_tac =
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `val(esize:int32) = hl`
    then RULE_ASSUM_TAC(fun th' -> if concl th' = concl th then th'
                                   else REWRITE_RULE[th] th') THEN
         REWRITE_TAC[th]
    else NO_TAC));;

let S2N_TES_HS_LEMMA = prove
 (s2n_tes_case_stmt false,
  let wsub v t = SUBST_ALL_TAC(REWRITE_RULE[t] (ISPEC v (GSYM WORD_VAL))) in
  let path = s2n_tesh_init THEN S2N_TESH_RUN_TAC THEN s2n_tesh_fin in
  let est0 =
    ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [path;
      s2n_tesh_resolve `~(psk:int64 = word 0)` THEN s2n_tesh_esize_tac THEN
      ASM_CASES_TAC `palg:int32 = alg` THEN ASM_REWRITE_TAC[] THEN path] in
  s2n_tesh_setup_tac THEN
  SUBGOAL_THEN `val(est:int32) = 0 \/ val est = 1` MP_TAC THENL
   [UNDISCH_TAC
     `val(est:int32) < 2 /\ 2 <= val(stype:int32) /\ val stype <= 3` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (wsub `est:int32`)) THEN
  (SUBGOAL_THEN `val(stype:int32) = 2 \/ val stype = 3` MP_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_conj(concl th) && free_in `val(stype:int32)` (concl th))) THEN
     ARITH_TAC;
     ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN (wsub `stype:int32`)) THEN
  s2n_tesh_red_tac THEN s2n_tesh_hl_tac THENL
   [est0; est0; path; path]);;

(* ------------------------------------------------------------------------- *)
(* The other cases: the proof of the earlier statement, with the variables   *)
(* of the steps through the Handshake Secret (which it does not use).        *)
(* ------------------------------------------------------------------------- *)

let S2N_TES_OLD_LEMMA = prove
 (s2n_tes_case_stmt true,
  let prep warg =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1920):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TES_STACK_TAC 1920 1872 THEN S2N_TES_SUBSTACK_TAC 1920 1872 THEN
    SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(sec:int64) = 0) /\
                  ~(val(cs:int64) = 0) /\ ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_TES_CODENZ_TAC ["s2n_extract_early_secret_for_schedule";
                       "s2n_extract_master_secret"] THEN
    (if warg then S2N_TES_WARG_TAC `read W1 s0` `stype:int32` `x1:int64`
     else S2N_TES_WFACT_TAC `read W1 s0` `x1:int64`) in
  let path warg = prep warg THEN S2N_TES_LOOP_TAC THEN S2N_TES_END2_TAC in
  let wsub v t = SUBST_ALL_TAC(REWRITE_RULE[t] (ISPEC v (GSYM WORD_VAL))) in
  let red_tac =
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                        NUM_LE_CONV)) THEN
    REWRITE_TAC[] in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `stype:int32`; `sec:int64`; `cs:int64`; `alg:int32`;
    `est:int32`; `hs:int64`; `sb:byte list`; `mode:int32`; `eds:int32`;
    `psk:int64`; `palg:int32`; `edata:int64`; `esize:int32`;
    `eb:byte list`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1920 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  MAP_EVERY X_GEN_TAC (snd(chop_list 22 s2n_tesh_vars2)) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MAP] THEN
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
  (SUBGOAL_THEN `EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <= 48`
   ASSUME_TAC THENL
    [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
       concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
     REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
     CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
     ALL_TAC]) THEN
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2` THEN
  (* The type 0 and the types above 3 *)
  ASM_CASES_TAC `val(stype:int32) = 0` THENL
   [FIRST_X_ASSUM(wsub `stype:int32`) THEN red_tac THEN path false;
    ALL_TAC] THEN
  ASM_CASES_TAC `3 < val(stype:int32)` THENL
   [SUBGOAL_THEN `3 <= val(stype:int32) /\ ~(stype = word 3) /\
                  ~(stype = word 0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN path true;
    ALL_TAC] THEN
  (* The types 1 to 3, and the current types 0 to 3 *)
  SUBGOAL_THEN `val(stype:int32) = 1 \/ val stype = 2 \/ val stype = 3`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (wsub `stype:int32`)) THEN
  red_tac THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `val(est:int32) <= 3`))
  THEN REWRITE_TAC[ARITH_RULE
   `n <= 3 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (wsub `est:int32`)) THEN
  red_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[] o
                 CONV_RULE(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                                      NUM_EQ_CONV))) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  (* The cases of the key for the Early Secret *)
  W(fun (asl,w) ->
    if can (find_term ((=) `psk:int64 = word 0`)) (rand(rator w)) then
      ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
       [ALL_TAC;
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
          lhand(concl th) = `~(psk:int64 = word 0)`)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_CASES_TAC `palg:int32 = alg` THEN ASM_REWRITE_TAC[]]
    else ALL_TAC) THEN
  path false);;

(* ------------------------------------------------------------------------- *)
(* The theorem, from the two lemmas.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `val(est:int32) < 2 /\ 2 <= val(stype:int32) /\ val stype <= 3` THENL
   [FIRST_ASSUM(ACCEPT_TAC o MP (SPEC_ALL S2N_TES_HS_LEMMA));
    FIRST_ASSUM(ACCEPT_TAC o MP (SPEC_ALL S2N_TES_OLD_LEMMA))]);;
