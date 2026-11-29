(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_transcript_update_spec.ml. The      *)
(* paths are those of the NULL pointers (conn, then the stuffer's data) and  *)
(* the main path, which branches at the result of                            *)
(* s2n_conn_update_handshake_hashes. The copy of the stuffer into the frame  *)
(* moves two 128-bit words: they are stated as joins of 64-bit ones before   *)
(* the loads and split into the words that the callees read after the       *)
(* stores. The handshake hashes are carried frozen (one memory fact of their *)
(* 496 bytes and their predicate as a pure fact) to the call and from it to  *)
(* the return. The stack and the calls are handled as in                     *)
(* s2n_conn_update_handshake_hashes_proof.ml (the helpers are copies of      *)
(* those there).                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_transcript_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_handshake_transcript_update"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions (as in s2n_hash_copy_proof.ml), and   *)
(* the leaves of a frame with it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HHTU_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HHTU_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HHTU_CONTAINED_TAC");;

let S2N_HHTU_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HHTU_CONTAINED_TAC in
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

let S2N_HHTU_SUBSUMED_TAC =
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
      | _ -> S2N_HHTU_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HHTU_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HHTU_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)
(* (REBASE), and the facts about that region from those about the caller's  *)
(* larger one (SUBSTACK_TAC), with SUBREGION and FLIP.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HHTU_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HHTU_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HHTU_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HHTU_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HHTU_FLIP (MATCH_MP S2N_HHTU_SUBREGION
                         (CONJ (S2N_HHTU_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HHTU_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HHTU_STACK_BOUND = prove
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

let S2N_HHTU_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HHTU_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HHTU_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HHTU_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HHTU_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HHTU_PC_COND g then
          (S2N_HHTU_PC_TAC ths THEN
           (fun g' -> if S2N_HHTU_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;
(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), comparisons and   *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_REDUCE_CONV =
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

let S2N_HHTU_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_HHTU_REDUCE_CONV th1) in
  GENL rest th2;;

(* The fact read Wn s = word_zx v, simplified, from read Xn s = v for the    *)
(* current state s, for a 32-bit argument in Wn.                             *)

let S2N_HHTU_WFACT_TAC n =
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
                                   TRY_CONV WORD_REDUCE_CONV THENC
                                   REWRITE_CONV[WORD_SUB_0;
                                                WORD_ZX_ZX_32_64])) wth));;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the arguments given by   *)
(* the names of the callee's variables (so that variables that its           *)
(* specialization removes need no care), reporting the conditions of the     *)
(* callee that it cannot prove (it fails then).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_HHTU_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HHTU_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HHTU_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HHTU_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_HHTU_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HHTU_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* Sub-reads of a region whose contents are known, and the frame of a hash   *)
(* state (its 40 bytes of fields).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_SUBREAD = prove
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

let S2N_HHTU_SUBREADS = prove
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
  MATCH_MP_TAC S2N_HHTU_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_HHTU_STATE_FRAME = prove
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
             `s':armstate`] S2N_HHTU_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_HHTU_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;


(* ------------------------------------------------------------------------- *)
(* The handshake hashes carried frozen through the simulation: one memory    *)
(* fact of their 496 bytes, and their representation (or, after a failed     *)
(* update, the fact that their contexts are contexts) as a pure fact         *)
(* !s. read (memory :> bytes(hs,496)) s = v ==> P s, as these predicates     *)
(* depend on those bytes only (S2N_HHTU_FREEZE_TAC); S2N_HHTU_THAW_TAC gives *)
(* the predicates back at the current state.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_REPR_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k; `40`;
                  `s:armstate`; `s':armstate`] S2N_HHTU_SUBREAD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_HHTU_STATE_FRAME th]))
   [0; 56; 112; 168; 224; 280; 336; 440]);;

let S2N_HHTU_LIVE_FRAME = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s <=>
          s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_live_gcc13_O2;
              s2n_handshake_hash_live_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONJUNCT1(MP (SPECL [`hs:int64`; `496`; mk_small_numeral k;
                                `s:armstate`; `s':armstate`]
                               S2N_HHTU_SUBREADS)
                        (ASSUME `read (memory :> bytes(hs,496)) s =
                                 read (memory :> bytes(hs,496)) s'`))) THEN
    CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 32; 56; 88; 112; 144; 168; 200; 224; 256; 280; 312; 336; 368;
    440; 472]);;

let S2N_HHTU_REPR_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s0.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                   s`,
  MESON_TAC[S2N_HHTU_REPR_FRAME]);;

let S2N_HHTU_LIVE_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m hs ctx s0.
     s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s`,
  MESON_TAC[S2N_HHTU_LIVE_FRAME]);;

let s2n_hhtu_freeze_count = ref 0;;

let S2N_HHTU_FREEZE_TAC =
  let is_pred sv th =
    match strip_comb(concl th) with
      (Const(n,_),l) ->
        (n = "s2n_handshake_hashes_gcc13_O2" ||
         n = "s2n_handshake_hashes_live_gcc13_O2") && last l = sv
    | _ -> false in
  let rule th =
    match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_gcc13_O2",_),_) ->
        MATCH_MP S2N_HHTU_REPR_FROZEN th
    | _ -> MATCH_MP S2N_HHTU_LIVE_FROZEN th in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = filter (is_pred sv) (map snd asl) in
    if ths = [] then failwith "S2N_HHTU_FREEZE_TAC" else
    let () = s2n_hhtu_freeze_count := !s2n_hhtu_freeze_count + 1 in
    let v = mk_var("vh"^string_of_int(!s2n_hhtu_freeze_count),`:num`) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_pred sv))) THEN
    MAP_EVERY (ASSUME_TAC o rule) ths THEN
    ABBREV_TAC(mk_eq(v,vsubst [sv,`s:armstate`]
                       `read (memory :> bytes(hs,496)) s`)));;

let S2N_HHTU_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let l = vsubst [sv,`s:armstate`] `read (memory :> bytes(hs,496)) s` in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl) in
    let v = rand(concl mth) in
    let frozen th =
      is_forall(concl th) &&
      (let _,bod = dest_forall(concl th) in
       is_imp bod && is_eq(lhand bod) && rand(lhand bod) = v) in
    MAP_EVERY (fun th -> ASSUME_TAC(MP (SPEC sv th) mth))
     (filter frozen (map snd asl)));;

(* ------------------------------------------------------------------------- *)
(* The copy of the stuffer handshake.io into the frame (ldp q0, q1 and ldr   *)
(* x1, then str x1 and stp q0, q1): its 128-bit words as joins of the        *)
(* 64-bit ones before the loads (S2N_HHTU_JOIN_TAC), and the 64-bit and      *)
(* 32-bit words of the copy after the stores (S2N_HHTU_HALVES_TAC), as in    *)
(* s2n_client_key_share_recv_proof.ml.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_JOIN_INJ = prove
 (`!(x:int64) (y:int64) h l.
     (word_join x y:int128) = word_join h l ==> x = h /\ y = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_128; DIMINDEX_64; ARITH] THEN
  MP_TAC(ISPEC `y:int64` VAL_BOUND) THEN MP_TAC(ISPEC `l:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\v. v MOD 18446744073709551616` th) THEN
    MP_TAC(AP_TERM `\v. v DIV 18446744073709551616` th)) THEN
  BETA_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_HHTU_JOIN32_INJ = prove
 (`!(x:int32) (y:int32) h l.
     (word_join x y:int64) = word_join h l ==> x = h /\ y = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_32; ARITH] THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN MP_TAC(ISPEC `l:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `\v. v MOD 4294967296` th) THEN
    MP_TAC(AP_TERM `\v. v DIV 4294967296` th)) THEN
  BETA_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_HHTU_SPLIT128 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes128 a) s = word_join (h:int64) (l:int64)
     ==> read (memory :> bytes64 a) s = l /\
         read (memory :> bytes64 (word_add a (word 8))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HHTU_JOIN_INJ) THEN MESON_TAC[]);;

let S2N_HHTU_SPLIT64 = prove
 (`!(a:int64) s h l.
     read (memory :> bytes64 a) s = word_join (h:int32) (l:int32)
     ==> read (memory :> bytes32 a) s = l /\
         read (memory :> bytes32 (word_add a (word 4))) s = h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HHTU_JOIN32_INJ) THEN MESON_TAC[]);;

let s2n_hhtu_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* The word of 128 (k = 1) or 64 (k = 2) bits at a at the current state as  *)
(* the join of its halves, from the facts about them                         *)

let S2N_HHTU_JOIN_TAC k a =
  W(fun (asl,w) ->
    let s = rand w in
    let th = CONV_RULE s2n_hhtu_addr_conv
      (ISPECL [`memory:(armstate,int64->byte)component`; a; s]
              (el k (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) in
    let hi,lo = dest_binary "word_join" (rhs(concl th)) in
    let fact t = snd(find (fun (_,th) -> is_eq(concl th) &&
                                         lhand(concl th) = t) asl) in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[fact hi; fact lo])) th));;

(* The halves of the word of 128 (k = 1) or 64 (k = 2) bits at a known at    *)
(* the current state                                                         *)

let S2N_HHTU_HALVES_TAC k a =
  W(fun (asl,w) ->
    let s = rand w in
    let pat = if k = 1 then `read (memory :> bytes128 aa) s`
              else `read (memory :> bytes64 aa) s` in
    let l = vsubst [s,`s:armstate`] (subst [a,`aa:int64`] pat) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                      asl) in
    let th2 = MATCH_MP (if k = 1 then S2N_HHTU_SPLIT128 else S2N_HHTU_SPLIT64)
                       th in
    STRIP_ASSUME_TAC(CONV_RULE s2n_hhtu_addr_conv th2));;

(* ------------------------------------------------------------------------- *)
(* Addresses in the frame are not NULL: those that are not multiples of 16   *)
(* from the aligned stack pointer, and the others as the stack region is     *)
(* apart from NULL.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_SP_NZ = prove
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


let S2N_HHTU_NONZERO = prove
 (`!(a:int64). nonoverlapping (a,1) (word 0:int64,1) ==> ~(a = word 0)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
  REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_HHTU_SP_NZ_TAC k =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
                 `~(word_add stackpointer (word k):int64 = word 0)`)
   ASSUME_TAC THENL
   [FIRST [MATCH_MP_TAC S2N_HHTU_SP_NZ THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           MATCH_MP_TAC S2N_HHTU_NONZERO THEN NONOVERLAPPING_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the handshake hashes thawed, the postcondition with    *)
(* its existential, and the frame.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HHTU_END_TAC =
  TRY S2N_HHTU_THAW_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_HHTU_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is  *)
(* stackpointer + 240, the frame is from stackpointer + 128 (the blob at     *)
(* stackpointer + 176, the copy of the stuffer at stackpointer + 200), and   *)
(* the callees are called with the stack pointer stackpointer + 128. On the  *)
(* main path the stuffer's words are ghosts w1 (size and allocated), w2      *)
(* (the growable flag), rc0 (the read cursor) and w4 (high water mark and    *)
(* flags).                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sp k = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                             `stackpointer:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let common =
    ["pc",`pc:num`; "returnaddress",`read X30 s`;
     "stackpointer",sp 128; "tga",`tga:int64`; "tlsb",`tlsb:int64`;
     "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`] in
  let reread = S2N_HHTU_SIM_TAC (lth, ex,
    S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    (("stuffer",sp 200)::common) in
  let rawread = S2N_HHTU_SIM_TAC (lth, ex,
    REWRITE_RULE[ADD_CLAUSES; LT_REFL; LE_0; WORD_ADD_0]
     (S2N_HHTU_SPEC_RULE
       ["rc",`word 0:int32`; "n",`wc:int32`; "wc",`wc:int32`]
       S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
    (["stuffer",sp 200;
      "data",`read (memory :> bytes64(word_add stackpointer (word 200))) s`;
      "fl",`read (memory :> bytes8(word_add stackpointer (word 236))) s`]
     @ common) in
  let binit = S2N_HHTU_SIM_TAC (lth, ex,
    S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    (["b",sp 176; "data",`iodata:int64`; "size",`wc:int32`] @ common) in
  let update = S2N_HHTU_SIM_TAC (lth, ex,
    S2N_HHTU_ADDR_RULE (S2N_HHTU_REBASE 128
     (CONV_RULE(REWRITE_CONV[ALL] THENC DEPTH_CONV BETA_CONV THENC
                S2N_HHTU_REDUCE_CONV)
       S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)))
    ["conn",`conn:int64`; "data",sp 176; "bdata",`iodata:int64`;
     "bsize",`wc:int32`; "d",`d:byte list`; "hs",`hs:int64`;
     "rq",`rq:num->byte`; "ctx",`ctx:num->int64`;
     "bss",`bss:num->byte list`; "wa",`wa:num`; "wr",`wr:bool`;
     "mds",`mds:num->int64`; "m",`m:num`; "pc",`pc:num`;
     "returnaddress",`read X30 s`; "stackpointer",`stackpointer:int64`;
     "tga",`tga:int64`; "mdf",`mdf:int64`; "duf",`duf:int64`;
     "sk",`sk:num`; "ka",`ka:int64`; "kl",`kl:num`;
     "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
     "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`] in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_stuffer_reread",
     (fun k -> S2N_HHTU_HALVES_TAC 1 (sp 200) THEN
               S2N_HHTU_HALVES_TAC 1 (sp 216) THEN
               S2N_HHTU_HALVES_TAC 2 (sp 224) THEN reread k);
     layout "s2n_stuffer_raw_read",
     (fun k -> S2N_HHTU_WFACT_TAC 1 THEN rawread k);
     layout "s2n_blob_init",
     (fun k -> S2N_HHTU_WFACT_TAC 2 THEN binit k);
     layout "s2n_conn_update_handshake_hashes",
     (fun k -> S2N_HHTU_THAW_TAC THEN update k THEN
               S2N_HHTU_FREEZE_TAC)]) in
  let path nzs init =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 240):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HHTU_STACK_TAC 240 128 THEN S2N_HHTU_SUBSTACK_TAC 240 128 THEN
    MAP_EVERY S2N_HHTU_SP_NZ_TAC nzs THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN init THEN
    S2N_HHTU_RUN_TAC run [VAL_EQ_0] THEN S2N_HHTU_END_TAC in
  let ghost name tm =
    ABBREV_TAC(mk_eq(mk_var(name,type_of tm),tm)) in
  let stuffer_tac =
    ghost "w1" `read (memory :> bytes64(word_add conn (word 1880))) s0` THEN
    ghost "w2" `read (memory :> bytes64(word_add conn (word 1888))) s0` THEN
    ghost "rc0" `read (memory :> bytes32(word_add conn (word 1896))) s0` THEN
    ghost "w4" `read (memory :> bytes64(word_add conn (word 1904))) s0` THEN
    S2N_HHTU_JOIN_TAC 2 `word_add conn (word 1896):int64` THEN
    S2N_HHTU_JOIN_TAC 1 `word_add conn (word 1872):int64` THEN
    S2N_HHTU_JOIN_TAC 1 `word_add conn (word 1888):int64` in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `iodata:int64`; `wc:int32`; `d:byte list`; `hs:int64`;
    `rq:num->byte`; `ctx:num->int64`; `bss:num->byte list`; `wa:num`;
    `wr:bool`; `mds:num->int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 240 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV THENC S2N_HHTU_REDUCE_CONV) THEN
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
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path [] ALL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `iodata:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `iodata:int64 = word 0`)) THEN
    path [200] stuffer_tac;
    ALL_TAC] THEN
  (* The update *)
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  path [176; 200] (stuffer_tac THEN S2N_HHTU_FREEZE_TAC));;
