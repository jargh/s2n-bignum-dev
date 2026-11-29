(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_hashes_wipe_spec.ml. The paths are  *)
(* the NULL pointer and those through the eight resets, which branch at the  *)
(* result of each reset (a failure goes to the return at once). The hash     *)
(* states are carried frozen (one memory fact of each state's 40 bytes of    *)
(* fields and its predicate as a pure fact), thawed at the reset of the      *)
(* state, and moved to the new contents of AWS-LC's region after each reset  *)
(* of another state; the frames of the resets are composed into frames of    *)
(* the eight contexts. The stack, the calls and the frozen states are        *)
(* handled as in s2n_conn_update_handshake_hashes_proof.ml (the helpers are  *)
(* copies of those there).                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_hashes_wipe"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions (as in s2n_hash_copy_proof.ml), and   *)
(* the leaves of a frame with it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HHWP_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HHWP_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HHWP_CONTAINED_TAC");;

let S2N_HHWP_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HHWP_CONTAINED_TAC in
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

let S2N_HHWP_SUBSUMED_TAC =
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
      | _ -> S2N_HHWP_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HHWP_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HHWP_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)
(* (REBASE), and the facts about that region from those about the caller's  *)
(* larger one (SUBSTACK_TAC), with SUBREGION and FLIP.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HHWP_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HHWP_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HHWP_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HHWP_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HHWP_FLIP (MATCH_MP S2N_HHWP_SUBREGION
                         (CONJ (S2N_HHWP_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HHWP_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HHWP_STACK_BOUND = prove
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

let S2N_HHWP_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HHWP_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HHWP_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HHWP_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HHWP_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HHWP_PC_COND g then
          (S2N_HHWP_PC_TAC ths THEN
           (fun g' -> if S2N_HHWP_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;
(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), comparisons and   *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_REDUCE_CONV =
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

let S2N_HHWP_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_HHWP_REDUCE_CONV th1) in
  GENL rest th2;;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the arguments given by   *)
(* the names of the callee's variables (so that variables that its           *)
(* specialization removes need no care), reporting the conditions of the     *)
(* callee that it cannot prove (it fails then).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_HHWP_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HHWP_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HHWP_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HHWP_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_HHWP_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HHWP_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* Hash states carried through the simulation in a frozen form: the 40 bytes *)
(* of the fields of the state at st as one memory fact read (memory :>       *)
(* bytes(st,40)) s = v, and the state's predicate as the pure fact !s. read  *)
(* (memory :> bytes(st,40)) s = v ==> s2n_hash_state_gcc13_O2 ... s          *)
(* (S2N_HHWP_FREEZE_TAC), so that the simulation keeps one fact per state    *)
(* apart from the stores instead of five; S2N_HHWP_THAW_TAC gives the        *)
(* predicate back at the current state. After a call that changes AWS-LC's   *)
(* region from m to m' on a context p, S2N_HHWP_MOVE_TAC moves the frozen    *)
(* predicates of the states with other contexts to m'.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_SUBREAD = prove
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

let S2N_HHWP_SUBREADS = prove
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
  MATCH_MP_TAC S2N_HHWP_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_HHWP_STATE_FRAME = prove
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
             `s':armstate`] S2N_HHWP_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

let S2N_HHWP_STATE_MOVE = prove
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

let S2N_HHWP_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s0.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s`,
  MESON_TAC[S2N_HHWP_STATE_FRAME]);;

(* The context of a state and its initial relation                          *)

let S2N_HHWP_STATE_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let s2n_hhwp_state_args tm =
  match strip_comb tm with
    (Const("s2n_hash_state_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_hhwp_state_args";;

let s2n_hhwp_frozen_state tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_hhwp_state_args c); c;;

let s2n_hhwp_region st =
  mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                      (int64->byte,num)component->(armstate,num)component`,
                    `memory`),
           mk_icomb(`bytes:int64#num->(int64->byte,num)component`,
                    mk_pair(st,`40`)));;

let s2n_hhwp_freeze_count = ref 0;;

(* Freeze the predicates about the current state of the states at the       *)
(* addresses sts, dropping any frozen predicate there, and drop the other    *)
(* predicates about the current state.                                       *)

let S2N_HHWP_FREEZE_TAC sts =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_hhwp_state_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let tofreeze = filter (fun th ->
      mem (el 4 (s2n_hhwp_state_args(concl th))) sts) cur in
    let one th =
      let st = el 4 (s2n_hhwp_state_args(concl th)) in
      let () = s2n_hhwp_freeze_count := !s2n_hhwp_freeze_count + 1 in
      let v = mk_var("fz"^string_of_int(!s2n_hhwp_freeze_count),`:num`) in
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
        can s2n_hhwp_frozen_state (concl th') &&
        el 4 (s2n_hhwp_state_args
               (s2n_hhwp_frozen_state(concl th'))) = st))) THEN
      ASSUME_TAC(MATCH_MP S2N_HHWP_FROZEN th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_hhwp_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_hhwp_state_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one tofreeze);;

(* The predicate of the frozen state at st at the current state              *)

let S2N_HHWP_THAW_TAC st =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) ->
      can s2n_hhwp_frozen_state (concl th) &&
      el 4 (s2n_hhwp_state_args(s2n_hhwp_frozen_state(concl th))) = st) asl) in
    let lhs0 = list_mk_icomb "read" [s2n_hhwp_region st; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* Move the frozen predicates through the frames evp_md_ctx_frame mdr ko m p *)
(* m' of the assumptions, for the states whose contexts are not p.           *)

let S2N_HHWP_MOVE_TAC =
  let rule fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP S2N_HHWP_STATE_MOVE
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
      let args = s2n_hhwp_state_args(s2n_hhwp_frozen_state(concl fz)) in
      let m = el 3 args and c = el 5 args in
      tryfind (fun fr ->
        let [_;_;m0;p;m1] = snd(strip_comb(concl fr)) in
        if m0 <> m || m1 = m0 then failwith "m"
        else (fz, rule fr (ne c p) fz)) frames in
    match mapfilter (fun th -> if can s2n_hhwp_frozen_state (concl th)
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

let S2N_HHWP_NZ = prove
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

let S2N_HHWP_SP_NZ = prove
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

let S2N_HHWP_NZ_TAC tm k =
  SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`; tm,`x:int64`]
                 `~(word_add x (word k):int64 = word 0)`) ASSUME_TAC THENL
   [FIRST [MATCH_MP_TAC S2N_HHWP_NZ THEN EXISTS_TAC `496` THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           MATCH_MP_TAC S2N_HHWP_SP_NZ THEN
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];
    ALL_TAC];;

(* The context of a state that is consistent with something is a context     *)

let S2N_HHWP_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_HHWP_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The addresses of the hash states of the algorithms 1 to 7 and of the      *)
(* workspace in the handshake hashes at hs.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_hhwp_state_addr a =
  if a = 1 then `hs:int64`
  else if a = 0 then `word_add hs (word 440):int64`
  else mk_comb(mk_comb(`word_add:int64->int64->int64`,`hs:int64`),
               mk_comb(`word:num->int64`,mk_small_numeral(56 * (a - 1))));;

(* ------------------------------------------------------------------------- *)
(* The frames of the calls on single contexts as frames of the eight         *)
(* contexts of the hashes, composed from m on.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_HHFRAME_TAC m0 =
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
(* A state that is ready for an algorithm other than 0 has the object of the *)
(* algorithm in AWS-LC's table, so that its reset does not report an        *)
(* invalid algorithm.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_STATE_MDS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T bs s /\ ~(alg = 0)
     ==> ~(mds alg = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A call of s2n_hash_reset on the state at the address in X0: its predicate *)
(* thawed, its implementation and context kept as facts (for                 *)
(* s2n_handshake_hashes_live_gcc13_O2 if the reset fails), then the frozen   *)
(* states moved and the state frozen again.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_RESET_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  W(fun (asl,w) ->
    let sv = rand w in
    let st = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X0`; sv]) asl))) in
    let fz = snd(find (fun (_,th) ->
      can s2n_hhwp_frozen_state (concl th) &&
      el 4 (s2n_hhwp_state_args(s2n_hhwp_frozen_state(concl th))) = st)
      asl) in
    let args = s2n_hhwp_state_args(s2n_hhwp_frozen_state(concl fz)) in
    let ctxa = el 5 args and alga = el 6 args and readya = el 7 args
    and bsa = el 8 args in
    let th = S2N_HHWP_ADDR_RULE (S2N_HHWP_REBASE 80
      (S2N_HHWP_SPEC_RULE ["alg", alga; "ready", readya]
        S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    let keep_tac =
      FIRST_ASSUM(fun th ->
        if can s2n_hhwp_state_args (concl th) &&
           el 4 (s2n_hhwp_state_args(concl th)) = st &&
           rand(concl th) = sv
        then let c = CONJUNCTS(REWRITE_RULE[s2n_hash_state_gcc13_O2] th) in
             ASSUME_TAC(el 0 c) THEN
             ASSUME_TAC(S2N_HHWP_ADDR_RULE (el 4 c))
        else NO_TAC) in
    S2N_HHWP_THAW_TAC st THEN keep_tac THEN
    S2N_HHWP_SIM_TAC (lth, ex, th)
     ["st", st; "ctx", ctxa; "bs", bsa; "mds", `mds:num->int64`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "rsf", `rsf:int64`; "dif", `dif:int64`;
      "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    S2N_HHWP_MOVE_TAC THEN S2N_HHWP_FREEZE_TAC [st]);;

(* ------------------------------------------------------------------------- *)
(* The hash states at the initial state: their predicates frozen, with the   *)
(* inequalities of their contexts, the facts that they are contexts, and     *)
(* for the algorithms 1 to 7 that AWS-LC has their objects.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_INIT_STATES_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[s2n_handshake_hashes_gcc13_O2;
                  s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                  WORD_ADD_0] o
     check (fun th -> match strip_comb(concl th) with
              (Const("s2n_handshake_hashes_gcc13_O2",_),_) -> true
            | _ -> false)) THEN
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if can s2n_hhwp_state_args (concl th) then
        let args = s2n_hhwp_state_args (concl th) in
        let alg = el 6 args in
        STRIP_ASSUME_TAC(MATCH_MP S2N_HHWP_STATE_LIVE th) THEN
        (if is_numeral alg && el 7 args = `T` then
           ASSUME_TAC(MATCH_MP S2N_HHWP_STATE_MDS
             (CONJ th (ARITH_RULE(mk_neg(mk_eq(alg,`0`))))))
         else ALL_TAC)
      else ALL_TAC) asl) THEN
  S2N_HHWP_FREEZE_TAC (map s2n_hhwp_state_addr (0--7));;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the states thawed, their implementation and context    *)
(* facts (for s2n_handshake_hashes_live_gcc13_O2), the frames composed from  *)
(* m0, and the postcondition with the representation expanded.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HHWP_REPR_CONV =
  REWRITE_CONV[s2n_handshake_hashes_gcc13_O2;
               s2n_handshake_hashes_live_gcc13_O2;
               s2n_handshake_hash_live_gcc13_O2;
               s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
               WORD_ADD_0] THENC
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[];;

let S2N_HHWP_END_TAC m0 =
  MAP_EVERY (fun a -> TRY(S2N_HHWP_THAW_TAC (s2n_hhwp_state_addr a)))
   (0--7) THEN
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      if can s2n_hhwp_state_args (concl th)
      then STRIP_ASSUME_TAC(S2N_HHWP_ADDR_RULE
             (REWRITE_RULE[s2n_handshake_hash_live_gcc13_O2]
               (MATCH_MP S2N_HANDSHAKE_HASH_LIVE th)))
      else ALL_TAC) asl) THEN
  S2N_HHWP_HHFRAME_TAC m0 THEN
  ENSURES_FINAL_STATE_TAC THEN CONV_TAC S2N_HHWP_REPR_CONV THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HHWP_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL pointer, then the cases of the workspace's algorithm  *)
(* (whether AWS-LC has no object for it), each simulated through the eight   *)
(* resets. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is     *)
(* stackpointer + 112 and the resets are called with stackpointer + 80.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hash_reset", S2N_HHWP_RESET_TAC ex]) in
  let path init =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HHWP_STACK_TAC 112 80 THEN S2N_HHWP_SUBSTACK_TAC 112 80 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN init THEN
    S2N_HHWP_RUN_TAC run [VAL_EQ_0] THEN S2N_HHWP_END_TAC `m:num` in
  MAP_EVERY X_GEN_TAC
   [`hs:int64`; `ctx:num->int64`; `bss:num->byte list`; `wa:num`;
    `wr:bool`; `mds:num->int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `rsf:int64`; `dif:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC S2N_HHWP_REDUCE_CONV THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  (* The NULL pointer *)
  ASM_CASES_TAC `hs:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path ALL_TAC; ALL_TAC] THEN
  (* The resets *)
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (S2N_HHWP_NZ_TAC `hs:int64`)
   [56; 112; 168; 224; 280; 336; 440] THEN
  ASM_CASES_TAC `~(wa = 0) /\ (mds:num->int64) wa = word 0` THEN
  path S2N_HHWP_INIT_STATES_TAC);;
