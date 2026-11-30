(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_custom_hkdf_spec.ml. The HMAC state is        *)
(* carried between the calls as in s2n_custom_hkdf_extract_proof.ml (the     *)
(* helpers are copies of those there): as the contents hb of its 432 bytes,  *)
(* with a fact about hb that does not mention a state (ABS after a call,     *)
(* CONC before one). The calls: s2n_blob_init on the blob of the             *)
(* pseudorandom key over the buffer of 64 bytes in the frame,                *)
(* s2n_custom_hkdf_extract (its theorem for that buffer, EXTRACT64, with its *)
(* stack region a window of the region of the statement) and                 *)
(* s2n_custom_hkdf_expand from the hl bytes of the key (with its stack       *)
(* region the bottom sk + 400 bytes). The paths are split on the cases of    *)
(* the callees' postconditions before the simulation.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CUSTOM_HKDF_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_custom_hkdf"];;

(* ------------------------------------------------------------------------- *)
(* The representations of an HMAC state depend only on its 432 bytes.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_SUBBYTES = prove
 (`!(a:int64) n k w s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
     k + w <= n
     ==> read (memory :> bytes(word_add a (word k),w)) s' =
         read (memory :> bytes(word_add a (word k),w)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MIN (n - k) w = w` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add (a:int64) (word k),w)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * w)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD]);;

let S2N_CHK_SUBREADS = prove
 (`!(a:int64) n s s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> (!k. k + 8 <= n
              ==> read (memory :> bytes64(word_add a (word k))) s' =
                  read (memory :> bytes64(word_add a (word k))) s) /\
         (!k. k + 4 <= n
              ==> read (memory :> bytes32(word_add a (word k))) s' =
                  read (memory :> bytes32(word_add a (word k))) s) /\
         (!k. k + 2 <= n
              ==> read (memory :> bytes16(word_add a (word k))) s' =
                  read (memory :> bytes16(word_add a (word k))) s) /\
         (!k. k + 1 <= n
              ==> read (memory :> bytes8(word_add a (word k))) s' =
                  read (memory :> bytes8(word_add a (word k))) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes64; bytes32; bytes16; asword;
              through; read] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  TRY(AP_TERM_TAC THEN MATCH_MP_TAC S2N_CHK_SUBBYTES THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `1`; `s:armstate`;
                 `s':armstate`] S2N_CHK_SUBBYTES) THEN
  ASM_REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[VAL_EQ] THEN REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let S2N_CHK_TRANSPORT_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let th1 = MATCH_MP S2N_CHK_SUBREADS th in
    let a,b,c,d = match CONJUNCTS th1 with
        [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_CHK_TRANSPORT_TAC" in
    let th0 = REWRITE_RULE[WORD_ADD_0; ARITH]
                (end_itlist CONJ (map (SPEC `0`) [a;b;c;d])) in
    ASSUME_TAC th1 THEN ASSUME_TAC th0) THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[ARITH];;

let S2N_CHK_CTXS_TRANSPORT = prove
 (`!pc mdr m st ictx ikctx octx okctx s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s' <=>
          s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s)`,
  S2N_CHK_TRANSPORT_TAC);;

let S2N_CHK_KEYED_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s' <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s)`,
  S2N_CHK_TRANSPORT_TAC);;

let S2N_CHK_STATE_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key msg s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s' <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s)`,
  S2N_CHK_TRANSPORT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The representations as facts about the contents hb of the 432 bytes, and  *)
(* the passage between the two forms (INTRO and ELIM).                       *)
(* ------------------------------------------------------------------------- *)

let s2n_chk_ctxs = new_definition
 `s2n_chk_ctxs (pc:num) (mdr:num->int64->num->byte list->bool) (m:num)
     (st:int64) (ictx:int64) (ikctx:int64) (octx:int64) (okctx:int64)
     (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`;;

let s2n_chk_keyed = new_definition
 `s2n_chk_keyed (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key s`;;

let s2n_chk_state = new_definition
 `s2n_chk_state (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (msg:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key msg s`;;

let S2N_CHK_INTRO = prove
 (`(!pc mdr m st ictx ikctx octx okctx s.
      s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s
      ==> s2n_chk_ctxs pc mdr m st ictx ikctx octx okctx
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key s.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        s
      ==> s2n_chk_keyed pc mds mdr H m st ictx ikctx octx okctx alg key
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg s.
      s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        msg s
      ==> s2n_chk_state pc mds mdr H m st ictx ikctx octx okctx alg key msg
            (read (memory :> bytes(st,432)) s))`,
  REWRITE_TAC[s2n_chk_ctxs; s2n_chk_keyed; s2n_chk_state] THEN
  MESON_TAC[S2N_CHK_CTXS_TRANSPORT; S2N_CHK_KEYED_TRANSPORT;
            S2N_CHK_STATE_TRANSPORT]);;

let S2N_CHK_ELIM = prove
 (`(!pc mdr m st ictx ikctx octx okctx hb s.
      s2n_chk_ctxs pc mdr m st ictx ikctx octx okctx hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key hb s.
      s2n_chk_keyed pc mds mdr H m st ictx ikctx octx okctx alg key hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg hb s.
      s2n_chk_state pc mds mdr H m st ictx ikctx octx okctx alg key msg hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s)`,
  REWRITE_TAC[s2n_chk_ctxs; s2n_chk_keyed; s2n_chk_state] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CHK_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CHK_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CHK_CONTAINED_TAC");;

let S2N_CHK_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CHK_CONTAINED_TAC in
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

let S2N_CHK_SUBSUMED_TAC =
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
      | _ -> S2N_CHK_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CHK_FRAME_TAC =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CHK_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_CHK_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_CHK_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CHK_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_CHK_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_CHK_FLIP (MATCH_MP S2N_CHK_SUBREGION
                         (CONJ (S2N_CHK_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_CHK_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CHK_STACK_BOUND = prove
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

let S2N_CHK_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_CHK_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_CHK_STACK_ABOVE) THEN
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

let S2N_CHK_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CHK_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_CHK_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_CHK_GWINDOW = prove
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

let S2N_CHK_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_CHK_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_CHK_FLIP (MATCH_MP th (S2N_CHK_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_CHK_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_CHK_STACK_ABOVE) THEN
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
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CHK_OUT_NZ = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0)
                 ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`] S2N_CHK_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

let S2N_CHK_SIZES = prove
 (`!a. a <= 6
       ==> EL a s2n_hash_digest_sizes_gcc13_O2 =
           EL a s2n_hmac_digest_sizes_gcc13_O2 /\
           EL a s2n_hmac_digest_sizes_gcc13_O2 <= 64 /\
           (EL a s2n_hmac_digest_sizes_gcc13_O2 = 0 <=> a = 0)`,
  REWRITE_TAC[ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHK_ZXV8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 256 ==> x < 4294967296 /\ x < 18446744073709551616`]);;

let S2N_CHK_ZXV32 = prove
 (`!x:int32. val(word_zx(word_zx x:int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64]);;

let S2N_CHK_ZXEQ8 = prove
 (`!n. n < 256 ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
                   word n /\
                   val(word n:byte) = n /\ val(word n:int32) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:byte) = n /\ val(word n:int32) = n`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ; S2N_CHK_ZXV8]]);;

let S2N_CHK_WREG_TAC r k t ths =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let wr = mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                           r),s) in
  SUBGOAL_THEN (mk_eq(wr,t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC([WORD_ZX_ZX_32_64] @ ths) THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC;
    ALL_TAC];;

let S2N_CHK_STATE_GOAL_TAC =
  let e1,e2,e3 = match CONJUNCTS S2N_CHK_ELIM with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_CHK_ELIM" in
  W(fun (asl,w) ->
    let c,args = strip_comb w in
    let cn = fst(dest_const c) in
    let elim,abs,st =
      if cn = "s2n_hmac_state_gcc13_O2" then e3,"s2n_chk_state",el 5 args
      else if cn = "s2n_hmac_keyed_gcc13_O2" then e2,"s2n_chk_keyed",el 5 args
      else if cn = "s2n_hmac_ctxs_gcc13_O2" then e1,"s2n_chk_ctxs",el 3 args
      else failwith "S2N_CHK_STATE_GOAL_TAC" in
    let s = last args in
    let rd = snd(find (fun (_,th) ->
      is_eq(concl th) &&
      lhand(concl th) =
      list_mk_comb(`read:(armstate,num)component->armstate->num`,
        [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                   (int64->byte,num)component->(armstate,num)component`,
                   `memory`),
                 mk_comb(`bytes:int64#num->(int64->byte,num)component`,
                         mk_pair(st,`432`))); s])) asl) in
    let hb = rhs(concl rd) in
    let ab = list_mk_comb(mk_const(abs,[]),butlast args @ [hb]) in
    let ab = try snd(find (fun (_,th) -> aconv (concl th) ab) asl)
             with Failure _ -> failwith "S2N_CHK_STATE_GOAL_TAC: no fact" in
    ACCEPT_TAC(MATCH_MP elim (CONJ ab rd)));;

let S2N_CHK_FRAME_POST_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_hmac_frame",_),[_;_;m0;_;mN]) ->
        let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
            (Const("s2n_hmac_frame",_),[_;_;a;_;b]) -> (a,(b,th))
          | _ -> fail()) asl in
        let rec chain m =
          if m = mN then [] else
          let (b,th) = assoc m frs in th :: chain b in
        MAP_EVERY MP_TAC (chain m0) THEN
        REWRITE_TAC[s2n_hmac_frame; MEM] THEN MESON_TAC[]
    | _ -> failwith "S2N_CHK_FRAME_POST_TAC");;

(* ------------------------------------------------------------------------- *)
(* The representation of the HMAC state across the steps (as in              *)
(* s2n_hkdf_extract_proof.ml): ABS for the facts about a state s, CONC for   *)
(* the state of a call, with s2n_hmac_ctxs_gcc13_O2 also from a state with a *)
(* key or a message.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_STATE_CTXS = prove
 (`(!pc mds mdr H m st ictx ikctx octx okctx alg key msg s.
      s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        msg s
      ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s)`,
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_CHK_STRD s =
  list_mk_comb(`read:(armstate,num)component->armstate->num`,
    [`memory :> bytes(st:int64,432)`; s]);;

let S2N_CHK_ABS_TAC =
  let i1,i2,i3 = match CONJUNCTS S2N_CHK_INTRO with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_CHK_INTRO" in
  let preds = ["s2n_hmac_ctxs_gcc13_O2",i1; "s2n_hmac_keyed_gcc13_O2",i2;
               "s2n_hmac_state_gcc13_O2",i3] in
  fun s hb ->
    let rd = S2N_CHK_STRD s in
    REPEAT(FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        (Const(c,_),args) when can (assoc c) preds && last args = s ->
          ASSUME_TAC(MATCH_MP (assoc c preds) th)
      | _ -> failwith "S2N_CHK_ABS_TAC")) THEN
    W(fun (asl,w) ->
      if exists (fun (_,th) -> can (find_term ((=) rd)) (concl th)) asl
      then ABBREV_TAC(mk_eq(mk_var(hb,`:num`),rd)) else ALL_TAC);;

let S2N_CHK_CONC_TAC =
  let e1,e2,e3 = match CONJUNCTS S2N_CHK_ELIM with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_CHK_ELIM" in
  let elims = ["s2n_chk_ctxs",e1; "s2n_chk_keyed",e2; "s2n_chk_state",e3] in
  fun s ->
    W(fun (asl,w) ->
      let rd = S2N_CHK_STRD s in
      match filter (fun (_,th) -> is_eq(concl th) && lhand(concl th) = rd)
                   asl with
        [] -> ALL_TAC
      | (_,rth)::_ ->
          let hb = rand(concl rth) in
          let ths = mapfilter (fun (_,th) ->
            match strip_comb(concl th) with
              (Const(c,_),args) when can (assoc c) elims && last args = hb ->
                MATCH_MP (assoc c elims) (CONJ th rth)
            | _ -> fail()) asl in
          let ctxs = mapfilter (MATCH_MP S2N_CHK_STATE_CTXS) ths in
          MAP_EVERY ASSUME_TAC (ths @ ctxs));;

(* ------------------------------------------------------------------------- *)
(* The simulation: s2n_blob_init on the blob of the pseudorandom key over    *)
(* the buffer in the frame, then s2n_custom_hkdf_extract (its stack region   *)
(* is the window of sk + 288 bytes 112 above the bottom of the region of the *)
(* statement) and s2n_custom_hkdf_expand (the bottom sk + 400 bytes).        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHK_EXTRACT64 =
  let th = S2N_CHK_REBASE2 112 288
             S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let psv = find (fun v -> fst(dest_var v) = "psize") vs in
  let th1 = INST [`word 64:int32`,psv] (SPEC_ALL th) in
  GENL (filter ((<>) psv) vs)
       (REWRITE_RULE[WORD_REDUCE_CONV `val(word 64:int32)`] th1);;

let S2N_CHK_VHL = prove
 (`!hl. hl <= 64 ==> val(word hl:int32) = hl`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_CHK_RUN_TAC =
  let ex = S2N_CUSTOM_HKDF_GCC13_O2_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                 (len, ex, CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) in
  let bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cx = sim S2N_CHK_EXTRACT64
  and ce = sim (S2N_CHK_REBASE 400
                  S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let st_of k = mk_var("s"^string_of_int(k-1),`:armstate`)
  and st_at k = mk_var("s"^string_of_int k,`:armstate`) in
  let prk = `word_add stackpointer (word 488):int64`
  and pbuf = `word_add stackpointer (word 512):int64` in
  let common = [`ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
                `mds:num->int64`; `H:num->byte list->byte list`;
                `HL:num->num`; `read (memory :> bytes(ka:int64,kl)) s`;
                `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
                `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
                `fnf:int64`; `xff:int64`; `cpf:int64`; `mmf:int64`; `sk:num`;
                `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
                `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  S2N_RUN_TAC (ex,
   [layout "s2n_blob_init",
    (fun k -> S2N_CHK_WREG_TAC `W2` k `word 64:int32` [] THEN
              bi [prk; pbuf; `word 64:int32`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_custom_hkdf_extract",
    (fun k ->
       S2N_CHK_CONC_TAC (st_of k) THEN
       S2N_CHK_WREG_TAC `W1` k `word_zx(x1:int64):int32` [] THEN
       cx ([`st:int64`; `word_zx(x1:int64):int32`; `salt:int64`;
            `key:int64`; prk; `sdata:int64`; `ssize:int32`; `sb:byte list`;
            `kdata:int64`; `ksize:int32`; `kb:byte list`; pbuf] @ common)
          k THEN
       S2N_CHK_ABS_TAC (st_at k) "hb1");
    layout "s2n_custom_hkdf_expand",
    (fun k ->
       S2N_CHK_CONC_TAC (st_of k) THEN
       S2N_CHK_WREG_TAC `W1` k `word_zx(x1:int64):int32` [] THEN
       ASSUME_TAC(MP (SPEC `hl:num` S2N_CHK_VHL) (ASSUME `hl <= 64`)) THEN
       ce ([`st:int64`; `word_zx(x1:int64):int32`; prk; `info:int64`;
            `out:int64`; pbuf; `word hl:int32`;
            `tls_hkdf_extract
               (s2n_hmac_hash_gcc13_O2 H (val(word_zx(x1:int64):int32)))
               (s2n_hmac_block_gcc13_O2 (val(word_zx(x1:int64):int32))) sb kb`;
            `idata:int64`; `isize:int32`; `ib:byte list`; `odata:int64`;
            `osize:int32`] @ common) k THEN
       S2N_CHK_ABS_TAC (st_at k) "hb2")]);;

let S2N_CHK_PREP_TAC =
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 576):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `576`; `488`] S2N_CHK_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `576`; `512`] S2N_CHK_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC] THEN
  S2N_CHK_STACK_TAC 576 400 THEN
  S2N_CHK_SUBSTACK_TAC 576 400 THEN
  S2N_CHK_GWINDOW_TAC 112 288 576 THEN
  S2N_CHK_ABOVE2_TAC 112 288 576 THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  S2N_CHK_ABS_TAC `s0:armstate` "hb0";;

let S2N_CHK_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
              UNWIND_THM1; UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_CHK_FRAME_TAC; S2N_CHK_STATE_GOAL_TAC; S2N_CHK_FRAME_POST_TAC;
         CONV_TAC WORD_RULE];;

let S2N_CHK_PATH_TAC =
  S2N_CHK_PREP_TAC THEN S2N_CHK_RUN_TAC THEN S2N_CHK_END_TAC;;

let S2N_CUSTOM_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CUSTOM_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:int32`; `salt:int64`; `key:int64`; `info:int64`;
    `out:int64`; `sdata:int64`; `ssize:int32`; `sb:byte list`;
    `kdata:int64`; `ksize:int32`; `kb:byte list`; `idata:int64`;
    `isize:int32`; `ib:byte list`; `odata:int64`; `osize:int32`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 576 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
    `mmf:int64`; `sk:num`; `ka:int64`; `kl:num`;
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
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CHK_PATH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(alg:int32) <= 6` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(8 < val(alg:int32))`; `~(val(alg:int32) = 7)`;
                           `~(val(alg:int32) = 8)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CHK_SIZES) THEN
  SUBGOAL_THEN
   `~(64 < EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2` THEN
  ASM_CASES_TAC `val(alg:int32) = 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CHK_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(osize:int32) = 0 \/ 255 * hl < val(osize:int32)` THEN
  ASM_REWRITE_TAC[] THEN S2N_CHK_PATH_TAC);;
