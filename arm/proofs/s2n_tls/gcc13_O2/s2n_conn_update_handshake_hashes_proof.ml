(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_conn_update_handshake_hashes_spec.ml. The     *)
(* paths branch at each test of a required flag (s2n_handshake_is_hash_      *)
(* required, then a case split on the flag) and at each update (success or  *)
(* failure). To keep their number down the tail of the code from the test of *)
(* SHA-256 (the label join5) to the return is a lemma, S2N_CUHH_TAIL, for    *)
(* any bytes of the states so far, used as a big step at the end of the     *)
(* paths through the tests of MD5, SHA-1, MD5_SHA1 and SHA-224. The hash     *)
(* states are carried frozen (S2N_CUHH_FREEZE_TAC: one memory fact of each   *)
(* state's 40 bytes of fields and its predicate as a pure fact), thawed at   *)
(* the update of the state, and moved to the new contents of AWS-LC's region *)
(* after each update of another state (S2N_CUHH_MOVE_TAC); the frames of the *)
(* updates are composed into frames of the eight contexts                    *)
(* (S2N_CUHH_HHFRAME_TAC). The stack is handled as in s2n_hash_copy_proof.ml *)
(* and the calls as in s2n_calculate_transcript_digest_proof.ml (the helpers *)
(* are copies of those there).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_handshake_hashes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_conn_update_handshake_hashes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions (as in s2n_hash_copy_proof.ml), and   *)
(* the leaves of a frame with it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CUHH_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CUHH_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CUHH_CONTAINED_TAC");;

let S2N_CUHH_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CUHH_CONTAINED_TAC in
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

let S2N_CUHH_SUBSUMED_TAC =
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
      | _ -> S2N_CUHH_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CUHH_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CUHH_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)
(* (REBASE), and the facts about that region from those about the caller's  *)
(* larger one (SUBSTACK_TAC), with SUBREGION and FLIP.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_CUHH_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_CUHH_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CUHH_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_CUHH_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_CUHH_FLIP (MATCH_MP S2N_CUHH_SUBREGION
                         (CONJ (S2N_CUHH_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_CUHH_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CUHH_STACK_BOUND = prove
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

let S2N_CUHH_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_CUHH_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_CUHH_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_CUHH_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_CUHH_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_CUHH_PC_COND g then
          (S2N_CUHH_PC_TAC ths THEN
           (fun g' -> if S2N_CUHH_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;
(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), comparisons and   *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_REDUCE_CONV =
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

let S2N_CUHH_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_CUHH_REDUCE_CONV th1) in
  GENL rest th2;;

(* The fact read Wn s = word_zx v, simplified, from read Xn s = v for the    *)
(* current state s, for a 32-bit argument in Wn.                             *)

let S2N_CUHH_WFACT_TAC n =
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

let S2N_CUHH_RELS_TAC =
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

let S2N_CUHH_TRANS_TAC =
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

let S2N_CUHH_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_CUHH_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CUHH_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CUHH_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CUHH_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_CUHH_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CUHH_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* Hash states carried through the simulation in a frozen form: the 40 bytes *)
(* of the fields of the state at st as one memory fact read (memory :>       *)
(* bytes(st,40)) s = v, and the state's predicate as the pure fact !s. read  *)
(* (memory :> bytes(st,40)) s = v ==> s2n_hash_state_gcc13_O2 ... s          *)
(* (S2N_CUHH_FREEZE_TAC), so that the simulation keeps one fact per state    *)
(* apart from the stores instead of five; S2N_CUHH_THAW_TAC gives the        *)
(* predicate back at the current state. After a call that changes AWS-LC's   *)
(* region from m to m' on a context p, S2N_CUHH_MOVE_TAC moves the frozen    *)
(* predicates of the states with other contexts to m'.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_SUBREAD = prove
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

let S2N_CUHH_SUBREADS = prove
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
  MATCH_MP_TAC S2N_CUHH_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_CUHH_STATE_FRAME = prove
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
             `s':armstate`] S2N_CUHH_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

let S2N_CUHH_STATE_MOVE = prove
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

let S2N_CUHH_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s0.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s`,
  MESON_TAC[S2N_CUHH_STATE_FRAME]);;

(* The context of a state and its initial relation                          *)

let S2N_CUHH_STATE_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let s2n_cuhh_state_args tm =
  match strip_comb tm with
    (Const("s2n_hash_state_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_cuhh_state_args";;

let s2n_cuhh_frozen_state tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_cuhh_state_args c); c;;

let s2n_cuhh_region st =
  mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                      (int64->byte,num)component->(armstate,num)component`,
                    `memory`),
           mk_icomb(`bytes:int64#num->(int64->byte,num)component`,
                    mk_pair(st,`40`)));;

let s2n_cuhh_freeze_count = ref 0;;

(* Freeze the predicates about the current state of the states at the       *)
(* addresses sts, dropping any frozen predicate there, and drop the other    *)
(* predicates about the current state.                                       *)

let S2N_CUHH_FREEZE_TAC sts =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_cuhh_state_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let tofreeze = filter (fun th ->
      mem (el 4 (s2n_cuhh_state_args(concl th))) sts) cur in
    let one th =
      let st = el 4 (s2n_cuhh_state_args(concl th)) in
      let () = s2n_cuhh_freeze_count := !s2n_cuhh_freeze_count + 1 in
      let v = mk_var("fz"^string_of_int(!s2n_cuhh_freeze_count),`:num`) in
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
        can s2n_cuhh_frozen_state (concl th') &&
        el 4 (s2n_cuhh_state_args
               (s2n_cuhh_frozen_state(concl th'))) = st))) THEN
      ASSUME_TAC(MATCH_MP S2N_CUHH_FROZEN th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_cuhh_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_cuhh_state_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one tofreeze);;

(* The predicate of the frozen state at st at the current state              *)

let S2N_CUHH_THAW_TAC st =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) ->
      can s2n_cuhh_frozen_state (concl th) &&
      el 4 (s2n_cuhh_state_args(s2n_cuhh_frozen_state(concl th))) = st) asl) in
    let lhs0 = list_mk_icomb "read" [s2n_cuhh_region st; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* Move the frozen predicates through the frames evp_md_ctx_frame mdr ko m p *)
(* m' of the assumptions, for the states whose contexts are not p.           *)

let S2N_CUHH_MOVE_TAC =
  let rule fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP S2N_CUHH_STATE_MOVE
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
      let args = s2n_cuhh_state_args(s2n_cuhh_frozen_state(concl fz)) in
      let m = el 3 args and c = el 5 args in
      tryfind (fun fr ->
        let [_;_;m0;p;m1] = snd(strip_comb(concl fr)) in
        if m0 <> m || m1 = m0 then failwith "m"
        else (fz, rule fr (ne c p) fz)) frames in
    match mapfilter (fun th -> if can s2n_cuhh_frozen_state (concl th)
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

let S2N_CUHH_NZ = prove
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

let S2N_CUHH_SP_NZ = prove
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

let S2N_CUHH_NZ_TAC tm k =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; tm,`x:int64`]
                 `~(word_add x (word k):int64 = word 0)`) ASSUME_TAC THENL
   [FIRST [MATCH_MP_TAC S2N_CUHH_NZ THEN EXISTS_TAC `496` THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           MATCH_MP_TAC S2N_CUHH_SP_NZ THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];
    ALL_TAC];;

(* The context of a state that is consistent with something is a context     *)

let S2N_CUHH_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_CUHH_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The addresses of the hash states of the algorithms 1 to 7 and of the      *)
(* workspace in the handshake hashes at hs.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_cuhh_state_addr a =
  if a = 1 then `hs:int64`
  else if a = 0 then `word_add hs (word 440):int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`hs:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral(56 * (a - 1))));;

(* ------------------------------------------------------------------------- *)
(* The test of a required flag (tst w0, #0xff of its zero-extended byte).    *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_TST = prove
 (`(!b:byte. word_and (word_zx(word_zx b:int64):int32) (word 255) =
             word_zx b) /\
   (!b:byte. (word_zx b:int32 = word 0 <=> b = word 0)) /\
   (!b:byte. val(word_zx b:int32) = val b)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN
  MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_CUHH_THS = [VAL_EQ_0; S2N_CUHH_TST; WORD_ZX_ZX_32_64];;

(* ------------------------------------------------------------------------- *)
(* The frames of the calls on single contexts as frames of the eight         *)
(* contexts of the hashes, composed from m on.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_HHFRAME_TAC m0 =
  let ps = `s2n_handshake_hashes_ctxs_gcc13_O2 ctx` in
  let memth p = EQT_ELIM(REWRITE_CONV[MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
                  (mk_icomb(mk_icomb(`MEM:int64->int64 list->bool`,p),ps))) in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let evps = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;p;m']) -> m <> m' | _ -> false)
      ths in
    let hhs = mapfilter (fun th ->
      let [_;_;_;p;_] = snd(strip_comb(concl th)) in
      MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_EVP (CONJ th (memth p))) evps in
    let hh0 = filter (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m;p;m']) ->
          m <> m' && p = ps
      | _ -> false) ths in
    let refl = ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                       m0; ps] S2N_HANDSHAKE_HASHES_FRAME_REFL in
    let ends th = let l = snd(strip_comb(concl th)) in (el 2 l, el 4 l) in
    let rec close acc =
      let news = List.concat (map (fun a -> mapfilter (fun b ->
        let (x,y) = ends a and (y',z) = ends b in
        if y = y' && x = m0 &&
           not(exists (fun c -> ends c = (x,z)) acc)
        then MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_TRANS (CONJ a b)
        else failwith "close") acc) acc) in
      if news = [] then acc else close (acc @ news) in
    MAP_EVERY (fun th ->
      ASSUME_TAC th THEN
      ASSUME_TAC(REWRITE_RULE[s2n_handshake_hashes_ctxs_gcc13_O2] th))
     (close (refl::hhs @ hh0)));;

(* ------------------------------------------------------------------------- *)
(* The calls. A call of s2n_handshake_is_hash_required with the flag of the  *)
(* algorithm n (the value of X1), then the case of the flag unless it is     *)
(* known; a call of s2n_hash_update on the state at the address in X0 (with  *)
(* its predicate thawed and its implementation and context kept as facts),  *)
(* then the frozen states moved and the state frozen again.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_REQ_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let sv = rand w in
    let x1 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X1`; sv]) asl))) in
    let n = dest_small_numeral(rand x1) in
    let nt = mk_small_numeral n in
    let rqn = mk_comb(`rq:num->byte`,nt) in
    let th = S2N_CUHH_SPEC_RULE
      ["hash_alg", mk_comb(`word:num->int32`,nt); "b", rqn]
      S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    let z = mk_eq(rqn,`word 0:byte`) in
    let known = exists (fun (_,th) -> concl th = z || concl th = mk_neg z)
                       asl in
    S2N_CUHH_WFACT_TAC 1 THEN
    S2N_CUHH_SIM_TAC (lth, ex, th)
     ["handshake", `word_add conn (word 1872):int64`; "pc", `pc:num`;
      "returnaddress", `read X30 s`] k THEN
    (if known then ALL_TAC else ASM_CASES_TAC z));;

let S2N_CUHH_UPD_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let sv = rand w in
    let st = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X0`; sv]) asl))) in
    let fz = snd(find (fun (_,th) ->
      can s2n_cuhh_frozen_state (concl th) &&
      el 4 (s2n_cuhh_state_args(s2n_cuhh_frozen_state(concl th))) = st)
      asl) in
    let args = s2n_cuhh_state_args(s2n_cuhh_frozen_state(concl fz)) in
    let ctxa = el 5 args and alga = el 6 args and bsa = el 8 args in
    let th = S2N_CUHH_ADDR_RULE (S2N_CUHH_REBASE 80
      (S2N_CUHH_SPEC_RULE ["alg", alga; "ready", `T`]
        S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    let keep_tac =
      FIRST_ASSUM(fun th ->
        if can s2n_cuhh_state_args (concl th) &&
           el 4 (s2n_cuhh_state_args(concl th)) = st &&
           rand(concl th) = sv
        then let c = CONJUNCTS(REWRITE_RULE[s2n_hash_state_gcc13_O2] th) in
             ASSUME_TAC(el 0 c) THEN
             ASSUME_TAC(S2N_CUHH_ADDR_RULE (el 4 c))
        else NO_TAC) in
    S2N_CUHH_THAW_TAC st THEN keep_tac THEN S2N_CUHH_WFACT_TAC 2 THEN
    S2N_CUHH_SIM_TAC (lth, ex, th)
     ["st", st; "data", `bdata:int64`; "size", `bsize:int32`;
      "d", `d:byte list`; "ctx", ctxa; "bs", bsa; "mds", `mds:num->int64`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "mdf", `mdf:int64`; "duf", `duf:int64`;
      "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    S2N_CUHH_MOVE_TAC THEN S2N_CUHH_FREEZE_TAC [st]);;
(* The offsets word(k + a) of the flags, for numerals k and a, as numerals  *)

let S2N_CUHH_WORD_NUM_CONV =
  ONCE_DEPTH_CONV (fun t ->
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),a),b))
        when is_numeral a && is_numeral b -> RAND_CONV NUM_ADD_CONV t
    | _ -> failwith "S2N_CUHH_WORD_NUM_CONV");;

(* ------------------------------------------------------------------------- *)
(* Facts used on every path: the states' addresses are not NULL, the counts  *)
(* of bytes absorbed do not overflow, and the data is not NULL unless empty. *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_FACTS_TAC algs =
  MAP_EVERY (S2N_CUHH_NZ_TAC `hs:int64`)
   [56; 112; 168; 224; 280; 336; 440] THEN
  MAP_EVERY (fun a ->
    let at = mk_small_numeral a in
    SUBGOAL_THEN (subst [at,`a:num`]
      `~(2 EXP 64 <= LENGTH((bss:num->byte list) a) + val(bsize:int32))`)
     ASSUME_TAC THENL
     [REWRITE_TAC[NOT_LE] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) algs THEN
  SUBGOAL_THEN `~(~(bsize:int32 = word 0) /\ bdata:int64 = word 0)`
   ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC];;

(* The hash states at the initial state: their predicates frozen, with the   *)
(* inequalities of their contexts and the facts that they are contexts.      *)

let S2N_CUHH_INIT_STATES_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[s2n_handshake_hashes_gcc13_O2;
                  s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                  WORD_ADD_0] o
     check (fun th -> match strip_comb(concl th) with
              (Const("s2n_handshake_hashes_gcc13_O2",_),_) -> true
            | _ -> false)) THEN
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if can s2n_cuhh_state_args (concl th)
      then STRIP_ASSUME_TAC(MATCH_MP S2N_CUHH_STATE_LIVE th) else ALL_TAC)
     asl) THEN
  S2N_CUHH_FREEZE_TAC (map s2n_cuhh_state_addr (0--7));;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the states thawed, their implementation and context    *)
(* facts (for s2n_handshake_hashes_live_gcc13_O2), the frames composed from  *)
(* m0, and the postcondition with the representation expanded. The states   *)
(* that the tail lemma gives have conditional bytes, which the cases of the  *)
(* flags decide (S2N_CUHH_CASES_TAC).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_REPR_CONV =
  REWRITE_CONV[s2n_handshake_hashes_gcc13_O2;
               s2n_handshake_hashes_live_gcc13_O2;
               s2n_handshake_hash_live_gcc13_O2;
               s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL; WORD_ADD_0;
               s2n_conn_hash_updated_gcc13_O2] THENC
  DEPTH_CONV BETA_CONV THENC
  DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LE_CONV) THENC
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[];;

let S2N_CUHH_CASES_TAC =
  let is_case c =
    let c' = if is_neg c then dest_neg c else c in
    is_eq c' && is_comb(lhand c') && rator(lhand c') = `rq:num->byte` &&
    rand c' = `word 0:byte` in
  W(fun (asl,w) ->
    let cases = filter (is_case o concl) (map snd asl) in
    RULE_ASSUM_TAC(fun th ->
      if can s2n_cuhh_state_args (concl th) then REWRITE_RULE cases th
      else th));;

let S2N_CUHH_END_TAC m0 =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONV_RULE S2N_CUHH_REPR_CONV o
    check (fun th -> match strip_comb(concl th) with
             (Const(n,_),_) -> n = "s2n_handshake_hashes_gcc13_O2" ||
                               n = "s2n_handshake_hashes_live_gcc13_O2"
           | _ -> false))) THEN
  S2N_CUHH_CASES_TAC THEN
  MAP_EVERY (fun a -> TRY(S2N_CUHH_THAW_TAC (s2n_cuhh_state_addr a)))
   (0--7) THEN
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if can s2n_cuhh_state_args (concl th)
      then STRIP_ASSUME_TAC(S2N_CUHH_ADDR_RULE
             (REWRITE_RULE[s2n_handshake_hash_live_gcc13_O2]
               (MATCH_MP S2N_HANDSHAKE_HASH_LIVE th)))
      else ALL_TAC) asl) THEN
  S2N_CUHH_HHFRAME_TAC m0 THEN
  ENSURES_FINAL_STATE_TAC THEN CONV_TAC S2N_CUHH_REPR_CONV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_CUHH_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE];;
(* ------------------------------------------------------------------------- *)
(* The tail of the function, from the test of SHA-256 (the label join5) to   *)
(* the return, for any bytes bss of the states so far: the states of SHA-256 *)
(* to SHA-512 (4 to 6) absorb d if their flags are not 0. The frame of the   *)
(* function (x29, x30, x19, x20, x21) is at stackpointer + 80.               *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_TAIL_STMT =
 `!conn data bdata bsize d hs rq ctx bss wa wr mds m pc stackpointer
   tga mdf duf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev x19v x20v x21v x29v x30v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word sk),sk + 128))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl;
          word_add conn (word s2n_connection__handshake__hashes),8;
          word_add conn
           (word s2n_connection__handshake__required_hash_algs),9;
          data,16; hs,s2n_handshake_hashes_size; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl;
          word_add conn
           (word s2n_connection__handshake__required_hash_algs),9;
          data,16; bdata,val bsize] /\
     ALL (nonoverlapping
           (word_add conn
             (word s2n_connection__handshake__required_hash_algs),9))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (data,16))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (bdata,val bsize)) [tlsb,libs2n_tls_size; ka,kl] /\
     ~(conn = word 0) /\ ~(data = word 0) /\ ~(hs = word 0) /\
     val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
     (~(bsize = word 0) ==> ~(bdata = word 0)) /\
     ALL (\a. LENGTH(bss a) + val bsize < 2 EXP 64) [4; 5; 6]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_update_handshake_hashes_join5) /\
               read SP s = word_add stackpointer (word 80) /\
               read X19 s = word_add conn (word s2n_connection__handshake) /\
               read X20 s = data /\ read X21 s = hs /\
               read (memory :> bytes64(word_add stackpointer (word 80))) s =
               x29v /\
               read (memory :> bytes64(word_add stackpointer (word 88))) s =
               x30v /\
               read (memory :> bytes64(word_add stackpointer (word 96))) s =
               x19v /\
               read (memory :> bytes64(word_add stackpointer (word 104))) s =
               x20v /\
               read (memory :> bytes64(word_add stackpointer (word 112))) s =
               x21v /\
               read (memory :> bytes64 data) s = bdata /\
               read (memory :> bytes32(word_add data (word 8))) s = bsize /\
               read (memory :> bytelist(bdata,val bsize)) s = d /\
               ALL (\a. read (memory :> bytes8
                          (word_add conn
                (word(s2n_connection__handshake__required_hash_algs + a))))
                        s = rq a) [4; 5; 6] /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = x30v /\ read X30 s = x30v /\
               read SP s = word_add stackpointer (word 128) /\
               read X19 s = x19v /\ read X20 s = x20v /\ read X21 s = x21v /\
               read X29 s = x29v /\
               ((read X0 s = word 0 /\
                 ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                        (\a. if (a = 4 \/ a = 5 \/ a = 6) /\ ~(rq a = word 0)
                             then APPEND (bss a) d else bss a) wa wr s /\
                      s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                        (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m') \/
                (read X0 s = word 0xffffffff /\
                 read (memory :> bytes32
                        (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_HASH_UPDATE_FAILED /\
                 ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_handshake_hashes_live_gcc13_O2 pc mdr m' hs ctx s /\
                      s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                        (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),
                                      sk + 128);
                      memory :> bytes(hs,392);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_CUHH_TAIL = prove
 (S2N_CUHH_TAIL_STMT,
  let ex = S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_handshake_is_hash_required", S2N_CUHH_REQ_TAC ex;
     layout "s2n_hash_update", S2N_CUHH_UPD_TAC ex]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC S2N_CUHH_REDUCE_CONV THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  S2N_CUHH_FACTS_TAC [4; 5; 6] THEN
  ALLOC_STACK_TAC THEN
  S2N_CUHH_STACK_TAC 128 80 THEN S2N_CUHH_SUBSTACK_TAC 128 80 THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CUHH_INIT_STATES_TAC THEN
  S2N_CUHH_RUN_TAC run S2N_CUHH_THS THEN
  S2N_CUHH_END_TAC `m:num`);;

(* ------------------------------------------------------------------------- *)
(* The tail lemma as a big step at the label join5: the states thawed and    *)
(* the representation assembled for the bytes so far (those of the states   *)
(* of MD5, SHA-1, SHA-224 and MD5_SHA1 that absorbed d), at the current      *)
(* contents of AWS-LC's region.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CUHH_JOIN_TAC ex k =
  let bss1 = `\a. if (a = 1 \/ a = 2 \/ a = 3 \/ a = 7) /\
                     s2n_conn_hash_updated_gcc13_O2 rq a
                  then APPEND ((bss:num->byte list) a) d else bss a` in
  W(fun (asl,w) ->
    let sv = rand w in
    let m1 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read"
        [`memory :> bytes(ka,kl)`; sv]) asl))) in
    let repr = list_mk_comb(`s2n_handshake_hashes_gcc13_O2`,
      [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
       m1; `hs:int64`; `ctx:num->int64`; bss1; `wa:num`; `wr:bool`; sv]) in
    let lth = SPECL
      [`conn:int64`; `data:int64`; `bdata:int64`; `bsize:int32`;
       `d:byte list`; `hs:int64`; `rq:num->byte`; `ctx:num->int64`; bss1;
       `wa:num`; `wr:bool`; `mds:num->int64`; m1; `pc:num`;
       `stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`;
       `sk:num`; `ka:int64`; `kl:num`;
       `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
       `ea:int64`; `el:num`; `ev:num`; `x19_init:int64`; `x20_init:int64`;
       `x21_init:int64`; `x29_init:int64`; `returnaddress:int64`]
      S2N_CUHH_TAIL in
    MAP_EVERY (fun a -> S2N_CUHH_THAW_TAC (s2n_cuhh_state_addr a)) (0--7) THEN
    SUBGOAL_THEN repr ASSUME_TAC THENL
     [REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
                  s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                  WORD_ADD_0; s2n_conn_hash_updated_gcc13_O2] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LE_CONV)) THEN
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC lth THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    CONV_TAC S2N_CUHH_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int k));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_handshake_is_hash_required", S2N_CUHH_REQ_TAC ex;
     layout "s2n_hash_update", S2N_CUHH_UPD_TAC ex;
     layout "s2n_conn_update_handshake_hashes_join5",
     S2N_CUHH_JOIN_TAC ex]) in
  let path init =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 128):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_CUHH_STACK_TAC 128 80 THEN S2N_CUHH_SUBSTACK_TAC 128 80 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN init THEN
    S2N_CUHH_RUN_TAC run S2N_CUHH_THS THEN S2N_CUHH_END_TAC `m:num` in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `data:int64`; `bdata:int64`; `bsize:int32`;
    `d:byte list`; `hs:int64`; `rq:num->byte`; `ctx:num->int64`;
    `bss:num->byte list`; `wa:num`; `wr:bool`; `mds:num->int64`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC S2N_CUHH_REDUCE_CONV THEN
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
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path ALL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path ALL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `hs:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path ALL_TAC; ALL_TAC] THEN
  (* The updates *)
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[WORD_ADD_0] THEN
  S2N_CUHH_FACTS_TAC [1; 2; 3; 4; 5; 6; 7] THEN
  path S2N_CUHH_INIT_STATES_TAC);;
