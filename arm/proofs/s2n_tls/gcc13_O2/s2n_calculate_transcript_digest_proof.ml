(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_calculate_transcript_digest_spec.ml. After    *)
(* the NULL checks, the representation of the handshake hashes is expanded   *)
(* into the fields of its hash states (at the addresses that the simulation  *)
(* computes, hs + k), and the cases of the PRF prf (above 8, or one of 0, 1, *)
(* 2, 3, 4, 5, 7 and 8, which give the hash algorithm h) and of the length   *)
(* HL h of its digests (above s2n's length d or not) are paths simulated     *)
(* with S2N_RUN_TAC, the callees' theorems being specialized to the values   *)
(* of the case (S2N_HCTD_SPEC_RULE). After the calls on the workspace's      *)
(* context, the relations of the other contexts are carried to the new       *)
(* contents of AWS-LC's region (S2N_HCTD_RELS_TAC), and the frames of the    *)
(* two calls are combined (S2N_HCTD_TRANS_TAC). The stack is handled as in   *)
(* s2n_hash_copy_proof.ml (the helpers are copies of those there).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_transcript_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_calculate_transcript_digest"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions (as in s2n_hash_copy_proof.ml), and   *)
(* the leaves of a frame with it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HCTD_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HCTD_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HCTD_CONTAINED_TAC");;

let S2N_HCTD_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HCTD_CONTAINED_TAC in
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
(* assumption) and R subsumed by the frame of the statement.                 *)

let S2N_HCTD_SUBSUMED_TAC =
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
      | _ -> S2N_HCTD_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HCTD_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HCTD_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)
(* (REBASE), and the facts about that region from those about the caller's  *)
(* larger one (SUBSTACK_TAC), with SUBREGION and FLIP.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HCTD_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HCTD_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HCTD_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HCTD_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HCTD_FLIP (MATCH_MP S2N_HCTD_SUBREGION
                         (CONJ (S2N_HCTD_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HCTD_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HCTD_STACK_BOUND = prove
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

let S2N_HCTD_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HCTD_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HCTD_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HCTD_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HCTD_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HCTD_PC_COND g then
          (S2N_HCTD_PC_TAC ths THEN
           (fun g' -> if S2N_HCTD_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;
(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), EL k of the       *)
(* tables of digest sizes and HMAC hash algorithms, comparisons and sums.    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  let el tm =
    match tm with
      Comb(Comb(Const("EL",_),k),l) when is_numeral k && can dest_list l ->
        EL_CONV tm
    | _ -> failwith "el" in
  DEPTH_CONV(val_word ORELSEC el ORELSEC NUM_EQ_CONV ORELSEC
             NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC
             NUM_MULT_CONV ORELSEC NUM_ADD_CONV);;

let S2N_HCTD_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[s2n_hash_digest_sizes_gcc13_O2;
                         s2n_hmac_hash_algs_gcc13_O2] th1 in
  let th3 = REWRITE_RULE[] (CONV_RULE S2N_HCTD_REDUCE_CONV th2) in
  GENL rest th3;;

(* The fact read Wn s = word_zx v, simplified, from read Xn s = v for the    *)
(* current state s, for a 32-bit argument in Wn.                             *)

let S2N_HCTD_WFACT_TAC n =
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

(* The relations that the contexts other than the one a call works on keep   *)
(* (EVP_MD_CTX_FRAME_OTHER), from the inequalities of the contexts.          *)

let S2N_HCTD_RELS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_frame th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false
    and is_rel th =
      match strip_comb(concl th) with
        (Var("mdr",_),[_;_;_;_]) -> true | _ -> false in
    let frames = filter is_frame ths and rels = filter is_rel ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let ne q p =
      try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
      with Failure _ ->
        let th = find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs in
        CONV_RULE(RAND_CONV SYM_CONV) th in
    let one fr r =
      let [_;_;m;p;m'] = snd(strip_comb(concl fr)) in
      let [mm;q;_;_] = snd(strip_comb(concl r)) in
      if mm <> m then failwith "one" else
      MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ (ne q p) r)) in
    let news = List.concat
      (map (fun fr -> mapfilter (fun r -> one fr r) rels) frames) in
    let news' = filter (fun th ->
      not(exists (fun t -> concl t = concl th) ths)) news in
    MAP_EVERY ASSUME_TAC news');;

(* The frames of two calls on the same context, as one                       *)

let S2N_HCTD_TRANS_TAC =
  W(fun (asl,w) ->
    let fr = filter (fun th -> is_comb(concl th) &&
               (match strip_comb(concl th) with
                  (Const("evp_md_ctx_frame",_),_) -> true | _ -> false))
             (map snd asl) in
    let pairs = List.concat (map (fun a -> map (fun b -> (a,b)) fr) fr) in
    MAP_EVERY (fun (a,b) ->
      try ASSUME_TAC(MATCH_MP EVP_MD_CTX_FRAME_TRANS (CONJ a b))
      with Failure _ -> ALL_TAC) pairs);;
(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the arguments given by   *)
(* the names of the callee's variables (so that variables that its           *)
(* specialization removes need no care), reporting the conditions of the     *)
(* callee that it cannot prove (it fails then).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_HCTD_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HCTD_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HCTD_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HCTD_SIM_TAC: subth vars do not match ilist0" in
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
           (W(fun (_,w) ->
              print_string "S2N_HCTD_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HCTD_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* Hash states carried through the simulation in a frozen form: the 40 bytes *)
(* of the fields of the state at st as one memory fact read (memory :>       *)
(* bytes(st,40)) s = v, and the state's predicate as the pure fact !s. read  *)
(* (memory :> bytes(st,40)) s = v ==> s2n_hash_state_gcc13_O2 ... s          *)
(* (S2N_HCTD_FREEZE_TAC), so that the simulation keeps one fact per state    *)
(* apart from the stores instead of five; S2N_HCTD_THAW_TAC gives the        *)
(* predicate back at the current state. After a call that changes AWS-LC's   *)
(* region from m to m' on a context p, S2N_HCTD_MOVE_TAC moves the frozen    *)
(* predicates of the states with other contexts to m'.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_SUBREAD = prove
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

let S2N_HCTD_SUBREADS = prove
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
  MATCH_MP_TAC S2N_HCTD_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCTD_STATE_FRAME = prove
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
             `s':armstate`] S2N_HCTD_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

let S2N_HCTD_STATE_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p st
    ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     evp_md_ctx_frame mdr ko m p m' /\ ~(ctx = p)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_MESON_TAC[EVP_MD_CTX_FRAME_OTHER]);;

let S2N_HCTD_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s0.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s`,
  MESON_TAC[S2N_HCTD_STATE_FRAME]);;

(* The context of a state and its initial relation                          *)

let S2N_HCTD_STATE_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let s2n_hctd_state_args tm =
  match strip_comb tm with
    (Const("s2n_hash_state_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_hctd_state_args";;

let s2n_hctd_frozen_state tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_hctd_state_args c); c;;

let s2n_hctd_region st =
  mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                      (int64->byte,num)component->(armstate,num)component`,
                    `memory`),
           mk_icomb(`bytes:int64#num->(int64->byte,num)component`,
                    mk_pair(st,`40`)));;

let s2n_hctd_freeze_count = ref 0;;

(* Freeze the predicates about the current state of the states at the       *)
(* addresses sts, dropping any frozen predicate there, and drop the other    *)
(* predicates about the current state.                                       *)

let S2N_HCTD_FREEZE_TAC sts =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_hctd_state_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let tofreeze = filter (fun th ->
      mem (el 4 (s2n_hctd_state_args(concl th))) sts) cur in
    let one th =
      let st = el 4 (s2n_hctd_state_args(concl th)) in
      let () = s2n_hctd_freeze_count := !s2n_hctd_freeze_count + 1 in
      let v = mk_var("fz"^string_of_int(!s2n_hctd_freeze_count),`:num`) in
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
        can s2n_hctd_frozen_state (concl th') &&
        el 4 (s2n_hctd_state_args
               (s2n_hctd_frozen_state(concl th'))) = st))) THEN
      ASSUME_TAC(MATCH_MP S2N_HCTD_FROZEN th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_hctd_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_hctd_state_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one tofreeze);;

(* The predicate of the frozen state at st at the current state              *)

let S2N_HCTD_THAW_TAC st =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) ->
      can s2n_hctd_frozen_state (concl th) &&
      el 4 (s2n_hctd_state_args(s2n_hctd_frozen_state(concl th))) = st) asl) in
    let lhs0 = list_mk_icomb "read" [s2n_hctd_region st; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* Move the frozen predicates through the frames evp_md_ctx_frame mdr ko m p *)
(* m' of the assumptions, for the states whose contexts are not p.           *)

let S2N_HCTD_MOVE_TAC =
  let rule fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP S2N_HCTD_STATE_MOVE
      (CONJ (MP (SPEC s fz) (ASSUME a)) (CONJ fr ne)))) in
  let rec tac g =
    let asl,_ = g in
    let ths = map snd asl in
    let frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let ne q p =
      try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
      with Failure _ ->
        CONV_RULE(RAND_CONV SYM_CONV)
         (find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs) in
    let try_one fz =
      let args = s2n_hctd_state_args(s2n_hctd_frozen_state(concl fz)) in
      let m = el 3 args and c = el 5 args in
      tryfind (fun fr ->
        let [_;_;m0;p;m1] = snd(strip_comb(concl fr)) in
        if m0 <> m || m1 = m0 then failwith "m"
        else (fz, rule fr (ne c p) fz)) frames in
    match mapfilter (fun th -> if can s2n_hctd_frozen_state (concl th)
                               then try_one th else failwith "x") ths with
      [] -> ALL_TAC g
    | (old,nw)::_ ->
        (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl old)) THEN
         ASSUME_TAC nw THEN tac) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* Addresses that are not NULL: offsets into the handshake hashes, which do  *)
(* not wrap around, and the outputs in the frame (not multiples of 16 from   *)
(* the aligned stack pointer).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HCTD_NZ = prove
 (`!(hs:int64) n k. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HCTD_SP_NZ = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(k MOD 16 = 0) /\ k < 2 EXP 64
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; DIVIDES_MOD; GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_64] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 16`) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP 64 = 16 * 2 EXP 60` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MOD_MOD; ARITH_EQ; MULT_EQ_0; EXP_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL; MOD_0]);;

let S2N_HCTD_NZ_TAC tm k =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; tm,`x:int64`]
                 `~(word_add x (word k):int64 = word 0)`) ASSUME_TAC THENL
   [FIRST [MATCH_MP_TAC S2N_HCTD_NZ THEN EXISTS_TAC `496` THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           MATCH_MP_TAC S2N_HCTD_SP_NZ THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];
    ALL_TAC];;

(* The context of a state that is consistent with something is a context     *)

let S2N_HCTD_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_HCTD_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_HCTD_END_TAC =
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC S2N_HCTD_REDUCE_CONV THEN S2N_HCTD_TRANS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
              WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID;
                  tls_transcript_hash] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HCTD_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; LENGTH;
                         tls_transcript_hash] THEN
         CONV_TAC(DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                             NUM_EQ_CONV)) THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path, for the PRF k (with its hash algorithm h and    *)
(* digest length d), with the callees' theorems specialized to them. The     *)
(* callees are called with the stack pointer stackpointer + 96, where        *)
(* stackpointer is the bottom of the 160 bytes above the window of sk bytes  *)
(* (WORD_FORALL_OFFSET_TAC); the frame has the hash algorithm at             *)
(* stackpointer + 132, the digest length at stackpointer + 131 and the blob  *)
(* of the digest at stackpointer + 136.                                      *)
(* ------------------------------------------------------------------------- *)

(* The addresses of the states of the algorithms 1 to 7 and of the          *)
(* workspace, and the facts of the workspace's fields from its predicate.    *)

let s2n_hctd_state_addr a =
  if a = 1 then `hs:int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`hs:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral(56 * (a - 1))));;

let ws = `word_add hs (word 440):int64`;;

let S2N_HCTD_WS_CTX_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) -> can s2n_hctd_state_args (concl th) &&
               el 4 (s2n_hctd_state_args(concl th)) = ws &&
               rand(concl th) = sv) asl) in
    STRIP_ASSUME_TAC(S2N_HCTD_ADDR_RULE
     (REWRITE_RULE[s2n_hash_state_gcc13_O2] th)));;

(* After the digest: the cases of the length HL h of the digests of AWS-LC  *)
(* against s2n's length d, in the callee's postcondition.                    *)

let S2N_HCTD_HL_TAC dt ht =
  let hl = mk_comb(`HL:num->num`,ht) in
  let lt = mk_binop `(<):num->num->bool` dt hl
  and le = mk_binop `(<=):num->num->bool` hl dt in
  let post_tac =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_cond(concl th) && rand(rator(rator(concl th))) = lt)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  ASM_CASES_TAC lt THENL
   [post_tac;
    SUBGOAL_THEN le ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN ARITH_TAC; post_tac]];;

let S2N_HCTD_PATH_TAC k =
  let ex = S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let wt n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let common =
    ["pc",`pc:num`; "returnaddress",`read X30 s`;
     "stackpointer",`word_add stackpointer (word 96):int64`;
     "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`;
     "el",`el:num`; "ev",`ev:num`] in
  let aws =
    ["stackpointer",`stackpointer:int64`; "sk",`sk:num`; "ka",`ka:int64`;
     "kl",`kl:num`; "mdr",`mdr:num->int64->num->byte list->bool`;
     "ko",`ko:num->K`; "mds",`mds:num->int64`;
     "m",`read (memory :> bytes(ka,kl)) s`; "cpf",`cpf:int64`;
     "mdf",`mdf:int64`; "szf",`szf:int64`; "fnf",`fnf:int64`;
     "xff",`xff:int64`; "H",`H:num->byte list->byte list`;
     "HL",`HL:num->num`] in
  let hmac = S2N_HCTD_SIM_TAC (lth, ex,
     S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     (["alg",`prf:int32`; "out",`word_add stackpointer (word 132):int64`]
      @ common) in
  let subs =
    match k with
      None -> []
    | Some hk ->
       let dk = List.nth [0;16;20;28;32;48;64;36;64] hk in
       let ht = mk_small_numeral hk and dt = mk_small_numeral dk in
       let ctxh = mk_comb(`ctx:num->int64`,ht)
       and bssh = mk_comb(`bss:num->byte list`,ht) in
       let dsz = S2N_HCTD_SIM_TAC (lth, ex,
         S2N_HCTD_SPEC_RULE ["alg", wt hk]
           S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
         (("out",`word_add stackpointer (word 131):int64`)::common)
       and binit = S2N_HCTD_SIM_TAC (lth, ex,
         S2N_HCTD_SPEC_RULE ["size", wt dk]
           S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
         (["b",`word_add stackpointer (word 136):int64`;
           "data",`word_add hs (word 392):int64`] @ common)
       and hcopy = S2N_HCTD_SIM_TAC (lth, ex,
         S2N_HCTD_ADDR_RULE (S2N_HCTD_REBASE 96
          (S2N_HCTD_SPEC_RULE ["alg", wt hk; "ready", `T`]
            S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)))
         (["conn",`conn:int64`; "copy",`word_add hs (word 440):int64`;
           "hs",`hs:int64`; "fctx",ctxh; "bs",bssh;
           "tctx",`(ctx:num->int64) 0`] @ aws @ common)
       and hdig = S2N_HCTD_SIM_TAC (lth, ex,
         S2N_HCTD_ADDR_RULE (S2N_HCTD_REBASE 96
          (S2N_HCTD_SPEC_RULE ["size", wt dk; "alg", ht; "ready", `T`]
            S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)))
         (["st",`word_add hs (word 440):int64`;
           "out",`word_add hs (word 392):int64`; "ctx",`(ctx:num->int64) 0`;
           "bs",bssh] @ aws @ common) in
       [layout "s2n_hash_digest_size_fn",
         (fun k -> S2N_HCTD_WFACT_TAC 0 THEN dsz k);
        layout "s2n_blob_init", (fun k -> S2N_HCTD_WFACT_TAC 2 THEN binit k);
        layout "s2n_handshake_copy_hash_state",
         (fun k -> (if hk = 0 then ALL_TAC
                    else S2N_HCTD_THAW_TAC (s2n_hctd_state_addr hk)) THEN
                   S2N_HCTD_THAW_TAC ws THEN S2N_HCTD_WS_CTX_TAC THEN
                   S2N_HCTD_WFACT_TAC 1 THEN hcopy k THEN
                   S2N_HCTD_MOVE_TAC THEN S2N_HCTD_FREEZE_TAC [ws]);
        layout "s2n_hash_digest",
         (fun k -> S2N_HCTD_THAW_TAC ws THEN S2N_HCTD_WFACT_TAC 2 THEN
                   hdig k THEN S2N_HCTD_HL_TAC dt ht THEN
                   S2N_HCTD_MOVE_TAC THEN S2N_HCTD_FREEZE_TAC [ws])] in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_hash_alg",
     (fun k -> S2N_HCTD_WFACT_TAC 0 THEN hmac k)] @ subs) in
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 160):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_HCTD_STACK_TAC 160 96 THEN S2N_HCTD_SUBSTACK_TAC 160 96 THEN
  MAP_EVERY (S2N_HCTD_NZ_TAC `stackpointer:int64`) [131; 132; 136] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
       REWRITE_RULE[s2n_handshake_hashes_gcc13_O2;
                    s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                    WORD_ADD_0] o
       check (fun th -> match strip_comb(concl th) with
                (Const("s2n_handshake_hashes_gcc13_O2",_),_) -> true
              | _ -> false))) THEN
  TRY(FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HCTD_STATE_LIVE o
       check (fun th -> can s2n_hctd_state_args (concl th) &&
                        el 4 (s2n_hctd_state_args(concl th)) = ws))) THEN
  S2N_HCTD_FREEZE_TAC (ws::map s2n_hctd_state_addr (1--7)) THEN
  S2N_HCTD_RUN_TAC run [VAL_EQ_0] THEN
  MAP_EVERY (fun a -> TRY(S2N_HCTD_THAW_TAC a))
   (ws::map s2n_hctd_state_addr (1--7)) THEN
  S2N_HCTD_END_TAC;;

(* The case of the hash algorithm hk of the PRF: h is hk, and the equation  *)
(* of the bytes of the state of h is turned around (so that the simulation  *)
(* does not rewrite with it).                                                *)

let S2N_HCTD_CASE_TAC hk =
  let ht = mk_small_numeral hk in
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = mk_eq(`h:num`,ht))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    is_comb(lhand(concl th)) &&
    rator(lhand(concl th)) = `bss:num->byte list`)) THEN
  CONV_TAC S2N_HCTD_REDUCE_CONV THEN REWRITE_TAC[] THEN
  S2N_HCTD_PATH_TAC (Some hk);;

(* The hash algorithms of the PRFs other than S2N_HMAC_SHA512 are at most 5  *)

let S2N_HCTD_HASH_ALG = prove
 (`!k. k <= 8 /\ ~(k = 6) ==> EL k s2n_hmac_hash_algs_gcc13_O2 <= 5`,
  REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2; ARITH_RULE `k <= 8 <=> k < 9`] THEN
  REWRITE_TAC[IMP_CONJ] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `hs:int64`; `sec:int64`; `cs:int64`; `prf:int32`;
    `h:num`; `ms:(byte list)list`; `ctx:num->int64`; `bss:num->byte list`;
    `wa:num`; `wr:bool`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `mdf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  (* NULL pointers *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN S2N_HCTD_PATH_TAC None;
    ALL_TAC] THEN
  ASM_CASES_TAC `hs:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN S2N_HCTD_PATH_TAC None;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[WORD_ADD_0] THEN
  MAP_EVERY (S2N_HCTD_NZ_TAC `hs:int64`)
   [56; 112; 168; 224; 280; 336; 392; 440] THEN
  (* The cases of the PRF *)
  ASM_CASES_TAC `8 < val(prf:int32)` THENL
   [ASM_REWRITE_TAC[] THEN S2N_HCTD_PATH_TAC None; ALL_TAC] THEN
  (* The cases of its hash algorithm *)
  SUBGOAL_THEN `EL (val(prf:int32)) s2n_hmac_hash_algs_gcc13_O2 = h`
   ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `h <= 5` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC S2N_HCTD_HASH_ALG THEN
    ASM_REWRITE_TAC[GSYM NOT_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun hk ->
    ASM_CASES_TAC (mk_eq(`h:num`,mk_small_numeral hk)) THENL
     [S2N_HCTD_CASE_TAC hk; ALL_TAC])
   [0; 1; 2; 3; 4; 5] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    (is_neg c && is_eq(dest_neg c) && lhand(dest_neg c) = `h:num`) ||
    c = `h <= 5`))) THEN
  ARITH_TAC);;
