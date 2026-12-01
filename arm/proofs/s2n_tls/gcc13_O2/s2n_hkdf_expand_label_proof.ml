(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hkdf_expand_label_spec.ml. The writes of the  *)
(* HkdfLabel use corollaries of the theorems of the stuffer writers (W16,    *)
(* W8, WB, WRITE) for a stuffer whose cursors are the length of the bytes    *)
(* pre written before (in the buffer of 514 bytes in the frame): their       *)
(* postconditions give the bytes APPEND pre l, from the writers' own by an   *)
(* invariant kept by the frame (ENSURES_KEEP), and the one of                *)
(* s2n_stuffer_write merges the case of no bytes, where the function returns *)
(* at once. The bytes are then tls_hkdf_label (LABEL, with the string        *)
(* "tls13 " of the image, TLS13_STRING), the info of s2n_custom_hkdf_expand, *)
(* and the HMAC state is carried to that call as in                          *)
(* s2n_custom_hkdf_extract_proof.ml (the helpers are copies of those there). *)
(* The paths are split on the NULL tests and the length of the label before  *)
(* the simulation, on the room for the context and the cases of              *)
(* s2n_custom_hkdf_expand in the handlers of those calls.                    *)
(*                                                                           *)
(* The errors of the length of the label are split on NULL st and secret     *)
(* (the facts about the HMAC state are needed when they are not NULL).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HKDF_EXPAND_LABEL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hkdf_expand_label"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* The representations of an HMAC state depend only on its 432 bytes.        *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_SUBBYTES = prove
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

let S2N_ELB_SUBREADS = prove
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
  TRY(AP_TERM_TAC THEN MATCH_MP_TAC S2N_ELB_SUBBYTES THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `1`; `s:armstate`;
                 `s':armstate`] S2N_ELB_SUBBYTES) THEN
  ASM_REWRITE_TAC[READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[VAL_EQ] THEN REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let S2N_ELB_TRANSPORT_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let th1 = MATCH_MP S2N_ELB_SUBREADS th in
    let a,b,c,d = match CONJUNCTS th1 with
        [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_ELB_TRANSPORT_TAC" in
    let th0 = REWRITE_RULE[WORD_ADD_0; ARITH]
                (end_itlist CONJ (map (SPEC `0`) [a;b;c;d])) in
    ASSUME_TAC th1 THEN ASSUME_TAC th0) THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[ARITH];;

let S2N_ELB_CTXS_TRANSPORT = prove
 (`!pc mdr m st ictx ikctx octx okctx s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s' <=>
          s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s)`,
  S2N_ELB_TRANSPORT_TAC);;

let S2N_ELB_KEYED_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s' <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key s)`,
  S2N_ELB_TRANSPORT_TAC);;

let S2N_ELB_STATE_TRANSPORT = prove
 (`!pc mds mdr H m st ictx ikctx octx okctx alg key msg s s'.
     read (memory :> bytes(st,432)) s' = read (memory :> bytes(st,432)) s
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s' <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
            alg key msg s)`,
  S2N_ELB_TRANSPORT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The representations as facts about the contents hb of the 432 bytes, and  *)
(* the passage between the two forms (INTRO and ELIM).                       *)
(* ------------------------------------------------------------------------- *)

let s2n_elb_ctxs = new_definition
 `s2n_elb_ctxs (pc:num) (mdr:num->int64->num->byte list->bool) (m:num)
     (st:int64) (ictx:int64) (ikctx:int64) (octx:int64) (okctx:int64)
     (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`;;

let s2n_elb_keyed = new_definition
 `s2n_elb_keyed (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key s`;;

let s2n_elb_state = new_definition
 `s2n_elb_state (pc:num) (mds:num->int64)
     (mdr:num->int64->num->byte list->bool) (H:num->byte list->byte list)
     (m:num) (st:int64) (ictx:int64) (ikctx:int64) (octx:int64)
     (okctx:int64) (alg:num) (key:byte list) (msg:byte list) (hb:num) <=>
    !s. read (memory :> bytes(st,432)) s = hb
        ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx
              alg key msg s`;;

let S2N_ELB_INTRO = prove
 (`(!pc mdr m st ictx ikctx octx okctx s.
      s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s
      ==> s2n_elb_ctxs pc mdr m st ictx ikctx octx okctx
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key s.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        s
      ==> s2n_elb_keyed pc mds mdr H m st ictx ikctx octx okctx alg key
            (read (memory :> bytes(st,432)) s)) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg s.
      s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
        msg s
      ==> s2n_elb_state pc mds mdr H m st ictx ikctx octx okctx alg key msg
            (read (memory :> bytes(st,432)) s))`,
  REWRITE_TAC[s2n_elb_ctxs; s2n_elb_keyed; s2n_elb_state] THEN
  MESON_TAC[S2N_ELB_CTXS_TRANSPORT; S2N_ELB_KEYED_TRANSPORT;
            S2N_ELB_STATE_TRANSPORT]);;

let S2N_ELB_ELIM = prove
 (`(!pc mdr m st ictx ikctx octx okctx hb s.
      s2n_elb_ctxs pc mdr m st ictx ikctx octx okctx hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key hb s.
      s2n_elb_keyed pc mds mdr H m st ictx ikctx octx okctx alg key hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s) /\
   (!pc mds mdr H m st ictx ikctx octx okctx alg key msg hb s.
      s2n_elb_state pc mds mdr H m st ictx ikctx octx okctx alg key msg hb /\
      read (memory :> bytes(st,432)) s = hb
      ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s)`,
  REWRITE_TAC[s2n_elb_ctxs; s2n_elb_keyed; s2n_elb_state] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_ELB_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_ELB_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_ELB_CONTAINED_TAC");;

let S2N_ELB_CONTAINED_ADD = prove
 (`!(a:int64) d c n. d < 2 EXP 64 /\ d + c <= n
                     ==> contained (word_add a (word d),c) (a,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word d)) a:int64 = word d`] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let S2N_ELB_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (S2N_ELB_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC S2N_ELB_CONTAINED_ADD THEN S2N_VAL_ARITH_TAC)) in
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

let S2N_ELB_SUBSUMED_TAC =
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
      | _ -> S2N_ELB_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ELB_FRAME_TAC =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ELB_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_ELB_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_ELB_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_ELB_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_ELB_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_ELB_FLIP (MATCH_MP S2N_ELB_SUBREGION
                         (CONJ (S2N_ELB_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_ELB_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_ELB_STACK_BOUND = prove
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

let S2N_ELB_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_ELB_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_ELB_STACK_ABOVE) THEN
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

let S2N_ELB_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ELB_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_ELB_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_ELB_GWINDOW = prove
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

let S2N_ELB_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_ELB_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_ELB_FLIP (MATCH_MP th (S2N_ELB_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_ELB_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_ELB_STACK_ABOVE) THEN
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

let S2N_ELB_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_ELB_OUT_NZ = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0)
                 ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`] S2N_ELB_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

let S2N_ELB_SIZES = prove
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

let S2N_ELB_ZXV8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 256 ==> x < 4294967296 /\ x < 18446744073709551616`]);;

let S2N_ELB_ZXV32 = prove
 (`!x:int32. val(word_zx(word_zx x:int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64]);;

let S2N_ELB_ZXEQ8 = prove
 (`!n. n < 256 ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
                   word n /\
                   val(word n:byte) = n /\ val(word n:int32) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:byte) = n /\ val(word n:int32) = n`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ; S2N_ELB_ZXV8]]);;

let S2N_ELB_WREG_TAC r k t ths =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let wr = mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                           r),s) in
  SUBGOAL_THEN (mk_eq(wr,t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC([WORD_ZX_ZX_32_64] @ ths) THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC;
    ALL_TAC];;

let S2N_ELB_STATE_GOAL_TAC =
  let e1,e2,e3 = match CONJUNCTS S2N_ELB_ELIM with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_ELB_ELIM" in
  W(fun (asl,w) ->
    let c,args = strip_comb w in
    let cn = fst(dest_const c) in
    let elim,abs,st =
      if cn = "s2n_hmac_state_gcc13_O2" then e3,"s2n_elb_state",el 5 args
      else if cn = "s2n_hmac_keyed_gcc13_O2" then e2,"s2n_elb_keyed",el 5 args
      else if cn = "s2n_hmac_ctxs_gcc13_O2" then e1,"s2n_elb_ctxs",el 3 args
      else failwith "S2N_ELB_STATE_GOAL_TAC" in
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
             with Failure _ -> failwith "S2N_ELB_STATE_GOAL_TAC: no fact" in
    ACCEPT_TAC(MATCH_MP elim (CONJ ab rd)));;

let S2N_ELB_FRAME_POST_TAC =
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
    | _ -> failwith "S2N_ELB_FRAME_POST_TAC");;

(* ------------------------------------------------------------------------- *)
(* The fields of a blob from its 24 bytes, the low bytes of a 32-bit word in *)
(* memory, and the bytes of the HkdfLabel.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_FIELDS = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s =
     word(read (memory :> bytes(a,24)) s MOD 2 EXP 64) /\
     read (memory :> bytes32(word_add a (word 8))) s =
     word((read (memory :> bytes(a,24)) s DIV 2 EXP 64) MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELB_BLOB_COPY = prove
 (`!(a:int64) b v s.
     read (memory :> bytes(a,24)) s = v /\
     read (memory :> bytes(b,24)) s = v
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[S2N_ELB_FIELDS] THEN
  ASM_REWRITE_TAC[]);;

let S2N_ELB_LOW = prove
 (`!(a:int64) (w:int32) s.
     read (memory :> bytes32 a) s = w
     ==> read (memory :> bytes16 a) s = word_zx w /\
         read (memory :> bytes8 a) s = word_zx w`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_16;
              DIMINDEX_32] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes32; bytes16; asword; through;
              read; VAL_WORD; DIMINDEX_16; DIMINDEX_32] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
              ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`;
              ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The Length of the HkdfLabel as the two bytes that write_uint16 writes *)

let S2N_ELB_U16 = prove
 (`!osize:int32.
     tls_u16 (word_zx osize:int16) =
     [word(val osize DIV 256); word(val osize)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND; CONS_11] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN
  REWRITE_TAC[ARITH_RULE `65536 = 256 * 256`] THEN
  SIMP_TAC[GSYM DIV_MOD; ARITH_EQ; MOD_MOD; MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The 6 bytes of "tls13 " in the image: the chunk gap_98e60 of the          *)
(* read-only data that holds them is loaded, and its bytes from the offset   *)
(* of the string are computed by S2N_ELB_SUB_LIST_CONV, which drops 64 bytes *)
(* of the explicit list at a time (as in                                     *)
(* s2n_connection_get_key_exchange_group_proof.ml).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_SUB_LIST_APPEND = prove
 (`!(l:A list) t m n.
     SUB_LIST(m + LENGTH l,n) (APPEND l t) = SUB_LIST(m,n) t`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_ELB_DROP_BLOCK =
  let xs = map (fun i -> mk_var("x"^string_of_int i,`:byte`)) (0--63) in
  let th = ISPECL [mk_list(xs,`:byte`); `t:byte list`; `m:num`; `n:num`]
             S2N_ELB_SUB_LIST_APPEND in
  CONV_RULE(DEPTH_CONV NUM_SUC_CONV) (REWRITE_RULE[LENGTH; APPEND] th);;

let S2N_ELB_SUB_LIST_CONV =
  let c1,c3,c4 = match CONJUNCTS SUB_LIST_CLAUSES with
      [a;_;c;d] -> a,c,d | _ -> failwith "S2N_ELB_SUB_LIST_CONV" in
  let plus = `(+):num->num->num` and n64 = `64` in
  let block_conv tm =
    let k = dest_small_numeral(lhand(rand(rator tm))) in
    let eq = SYM(NUM_ADD_CONV(mk_binop plus (mk_small_numeral(k - 64)) n64)) in
    (LAND_CONV(LAND_CONV(K eq)) THENC REWR_CONV S2N_ELB_DROP_BLOCK) tm in
  let drop_conv = LAND_CONV(LAND_CONV num_CONV) THENC REWR_CONV c3 in
  let rec take_conv tm =
    let n = rand(rand(rator tm)) in
    if n = `0` then REWR_CONV c1 tm
    else (LAND_CONV(RAND_CONV num_CONV) THENC REWR_CONV c4 THENC
          RAND_CONV take_conv) tm in
  fun tm ->
    let th = ref (REFL tm) in
    let k () = dest_small_numeral(lhand(rand(rator(rhs(concl !th))))) in
    while k() >= 64 do th := TRANS !th (block_conv (rhs(concl !th))) done;
    while k() > 0 do th := TRANS !th (drop_conv (rhs(concl !th))) done;
    TRANS !th (take_conv (rhs(concl !th)));;

let S2N_ELB_TLS13_STRING =
  let chunk = "gap_98e60" in
  let def = s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk in
  let img = s2n_image_get S2N_TLS_GCC13_O2_IMAGE in
  let base = img.s2n_chunks.(Hashtbl.find img.s2n_index chunk).c_lo in
  let off = layout "rodata_string_tls13" - base in
  let subth =
    (RAND_CONV(REWR_CONV def) THENC S2N_ELB_SUB_LIST_CONV)
    (mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
                     mk_pair(mk_small_numeral off,`6`)),
             lhs(concl def))) in
  prove
   (`!s pc. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc
            ==> read (memory :> bytelist(word(pc + rodata_string_tls13),6)) s =
                [word 116; word 108; word 115; word 49; word 51; word 32]`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (S2N_TLS_GCC13_O2_DATA_RULE chunk)) THEN
    DISCH_THEN(MP_TAC o SPECL [mk_small_numeral off; `6`] o
               MATCH_MP BYTES_LOADED_SUB_LIST) THEN
    REWRITE_TAC[subth; bytes_loaded; LENGTH] THEN
    CONV_TAC(DEPTH_CONV NUM_SUC_CONV) THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

(* The HkdfLabel as the bytes that the writes append *)

let S2N_ELB_LABEL = prove
 (`!(osize:int32) (lsize:int32) (csize:int32) (lb:byte list) (cb:byte list).
     LENGTH lb = val lsize /\ LENGTH cb = val csize
     ==> APPEND (APPEND (APPEND (APPEND (APPEND
           (tls_u16 (word_zx osize:int16)) [word(val lsize + 6):byte])
           [word 116; word 108; word 115; word 49; word 51; word 32]) lb)
           [word(val csize):byte]) cb =
         tls_hkdf_label lb cb (val osize)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_HKDF_LABEL_BYTES; S2N_ELB_U16] THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Frames that keep a component: the reads of a component orthogonal to all  *)
(* those of a composition of MAYCHANGE lists are the same after it (KEEPS,   *)
(* as in s2n_client_supported_groups_recv_proof.ml).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_SEQ_KEEPS = prove
 (`!(r1:armstate->armstate->bool) r2 (c:(armstate,V)component).
     (!s s'. r1 s s' ==> read c s' = read c s) /\
     (!s s'. r2 s s' ==> read c s' = read c s)
     ==> !s s'. (r1 ,, r2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_ELB_MAYCHANGE_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allg = lhand(lhand(concl pth)) in
    let allth = TAC_PROOF((asl,allg),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let rec S2N_ELB_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_ELB_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_ELB_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_ELB_MAYCHANGE_KEEP_TAC)) g;;

(* J s /\ C s s' ==> J s' for J a conjunction of facts read c s = v about    *)
(* components that the frame C keeps                                         *)

let S2N_ELB_INVARIANT_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    let s,w1 = dest_forall w in
    let s',w2 = dest_forall w1 in
    let ant = lhand w2 in
    let jt = lhand ant and ct = rand ant in
    let frame = rator(rator ct) in
    let keep c =
      let g = list_mk_forall([s; s'],
        mk_imp(list_mk_comb(frame,[s; s']),
               mk_eq(mk_comb(c,s'),mk_comb(c,s)))) in
      TAC_PROOF((asl,g),S2N_ELB_KEEPS_TAC) in
    let kths = map (fun t -> keep(rator(lhs t))) (conjuncts jt) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(fun cth ->
      REWRITE_TAC(map (fun k -> MP (SPECL [s; s'] k) cth) kths)) THEN
    ASM_REWRITE_TAC[]);;

let S2N_ELB_NUM_OF_BYTELIST_APPEND = prove
 (`!l1 l2. num_of_bytelist(APPEND l1 l2) =
           num_of_bytelist l1 + 2 EXP (8 * LENGTH l1) * num_of_bytelist l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; num_of_bytelist; LENGTH; MULT_CLAUSES; EXP;
                  ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC n = 8 + 8 * n`; EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* An ensures theorem with an invariant J kept by its frame C0, a weaker     *)
(* postcondition and a larger frame (KEEP).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_ENSURES_KEEP = prove
 (`!pre0 post0 frame0.
     ensures arm pre0 post0 frame0
     ==> !pre1 post1 frame1 (J:armstate->bool).
           frame0 subsumed frame1 /\
           (!s s'. J s /\ frame0 s s' ==> J s') /\
           (!s. pre1 s ==> pre0 s /\ J s) /\
           (!s. post0 s /\ J s ==> post1 s)
           ==> ensures arm pre1 post1 frame1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `frame0:armstate->armstate->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
  EXISTS_TAC `\s:armstate. pre0 s /\ J s` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `\s:armstate. post0 s /\ J s` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN ASM_REWRITE_TAC[]);;

(* The bytes of a prefix and of the next part as the bytes of both *)

let S2N_ELB_BYTES_APPEND = prove
 (`!(a:int64) (pre:byte list) (l:byte list) s.
     read (memory :> bytes(a,LENGTH pre)) s = num_of_bytelist pre /\
     read (memory :> bytes(word_add a (word(LENGTH pre)),LENGTH l)) s =
     num_of_bytelist l
     ==> read (memory :> bytes(a,LENGTH(APPEND pre l))) s =
         num_of_bytelist(APPEND pre l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_ELB_NUM_OF_BYTELIST_APPEND] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_write for a stuffer whose write cursor and high water mark    *)
(* are the length of the bytes pre before it, for a non-growable stuffer     *)
(* with data, and a blob whose data hold the bytes l: the error of a full    *)
(* stuffer, or the cursors advanced by the size of the blob and the bytes    *)
(* APPEND pre l (also for no bytes, where the function returns at once).     *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_WRITE_STMT =
 `!stuffer blob data size bdata bsize fl (pre:byte list) (l:byte list)
   pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(blob = word 0) /\ ~(bdata = word 0) /\
     (~(size = word 0) ==> ~(data = word 0)) /\
     LENGTH l = val size /\ LENGTH pre <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\ ~bit 1 fl /\
     ALL (nonoverlapping (blob,12))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; data,val size] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word_sub stackpointer (word 128),128;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (data,val size))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH pre) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH pre) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(data,val size)) s = num_of_bytelist l /\
               read (memory :> bytes(bdata,LENGTH pre)) s =
               num_of_bytelist pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < LENGTH pre + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word(LENGTH(APPEND pre l)) /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(LENGTH(APPEND pre l)) /\
                  read (memory :> bytes(bdata,LENGTH(APPEND pre l))) s =
                  num_of_bytelist(APPEND pre l)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           MAYCHANGE [memory :> bytes(bdata,val bsize);
                      memory :> bytes(word_add stuffer (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The other writers in the same form, for bytes that fit: write_uint16 of u *)
(* (the bytes tls_u16 u), write_uint8 of u ([u]) and write_bytes of the      *)
(* LENGTH l > 0 bytes l at a non-NULL data.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_W16_STMT =
 `!stuffer u bdata bsize fl (pre:byte list) pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     LENGTH pre + 2 <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word_sub stackpointer (word 176),176;
       tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_uint16) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read (W1 :> bottom_16) s = u /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH pre) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH pre) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(bdata,LENGTH pre)) s =
               num_of_bytelist pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH(APPEND pre (tls_u16 u))) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH(APPEND pre (tls_u16 u))) /\
               read (memory :> bytes(bdata,LENGTH(APPEND pre (tls_u16 u)))) s =
               num_of_bytelist(APPEND pre (tls_u16 u)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)] ,,
           MAYCHANGE [memory :> bytes(bdata,val bsize);
                      memory :> bytes(word_add stuffer (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ELB_W8_STMT =
 `!stuffer u bdata bsize fl (pre:byte list) pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     LENGTH pre + 1 <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word_sub stackpointer (word 160),160;
       ea,el; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_uint8) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (W1 :> bottom_16 :> bottom_8) s = u /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH pre) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH pre) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(bdata,LENGTH pre)) s =
               num_of_bytelist pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH(APPEND pre [u])) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH(APPEND pre [u])) /\
               read (memory :> bytes(bdata,LENGTH(APPEND pre [u]))) s =
               num_of_bytelist(APPEND pre [u]))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
           MAYCHANGE [memory :> bytes(bdata,val bsize);
                      memory :> bytes(word_add stuffer (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_ELB_WB_STMT =
 `!stuffer data size bdata bsize fl (pre:byte list) (l:byte list)
   pc returnaddress stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(bdata = word 0) /\ ~(size = word 0) /\
     ~(data = word 0) /\ LENGTH l = val size /\
     LENGTH pre + val size <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize; data,val size] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word_sub stackpointer (word 128),128;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (data,val size))
      [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH pre) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH pre) /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(data,val size)) s = num_of_bytelist l /\
               read (memory :> bytes(bdata,LENGTH pre)) s =
               num_of_bytelist pre /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word(LENGTH(APPEND pre l)) /\
               read (memory :> bytes32(word_add stuffer (word 32))) s =
               word(LENGTH(APPEND pre l)) /\
               read (memory :> bytes(bdata,LENGTH(APPEND pre l))) s =
               num_of_bytelist(APPEND pre l))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           MAYCHANGE [memory :> bytes(bdata,val bsize);
                      memory :> bytes(word_add stuffer (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* The proof of such a corollary from the theorem th of the writer, applied  *)
(* to the arguments args (the cursors word(LENGTH pre)), with the fact fits  *)
(* that the bytes fit, the length n of the bytes written and the tactic bt   *)
(* that gives the postcondition from the writer's                            *)

let S2N_ELB_ADJACENT = prove
 (`!(a:int64) d c. d < 2 EXP 64 /\ d + c <= 2 EXP 64
                   ==> nonoverlapping (a,d) (word_add a (word d),c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_RMOD] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_RIGHT THEN
  ASM_ARITH_TAC);;

(* The facts nonoverlapping (bdata,LENGTH pre) X from those about the        *)
(* whole data (bdata,val bsize)                                              *)

let S2N_ELB_PREFIX_REGION_TAC =
  W(fun (asl,w) ->
    let le = ASSUME `LENGTH(pre:byte list) <= val(bsize:int32)` in
    let big = `bdata:int64,val(bsize:int32)` in
    let sub th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when a = big ->
          MATCH_MP S2N_ELB_SUBREGION (CONJ th le)
      | Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          MATCH_MP S2N_ELB_SUBREGION (CONJ (S2N_ELB_FLIP th) le)
      | _ -> failwith "sub" in
    MAP_EVERY ASSUME_TAC (mapfilter (sub o snd) asl));;

let S2N_ELB_FITS_TAC th args fits n bt =
  let pre = `LENGTH(pre:byte list)` and bs = `val(bsize:int32)` in
  let full = mk_binary "<" (bs,mk_binary "+" (pre,n)) in
  let adj = list_mk_icomb "nonoverlapping"
    [mk_pair(`bdata:int64`,pre);
     mk_pair(`word_add (bdata:int64) (word(LENGTH(pre:byte list)))`,n)] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(pre:byte list)):int32) = LENGTH pre`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC [fits; `val(bsize:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg full) ASSUME_TAC THENL
   [UNDISCH_TAC fits THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(pre:byte list) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC fits THEN ARITH_TAC; ALL_TAC] THEN
  S2N_ELB_PREFIX_REGION_TAC THEN
  SUBGOAL_THEN adj ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELB_ADJACENT THEN
    MAP_EVERY UNDISCH_TAC [fits; `val(bsize:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL args th) THEN ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP S2N_ELB_ENSURES_KEEP th)) THEN
  EXISTS_TAC
   `\s. read (memory :> bytes(bdata,LENGTH(pre:byte list))) s =
        num_of_bytelist pre` THEN
  REPEAT CONJ_TAC THENL
   [S2N_ELB_SUBSUMED_TAC;
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_ELB_INVARIANT_TAC;
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    bt];;

(* The postcondition from the writer's: the bytes of pre and of the new      *)
(* bytes l (with LENGTH l = n by lth, and nth giving their bytes fact from   *)
(* the writer's postcondition), the cursors from word_add (word a) (word n)  *)
(* and word(MAX a (a + n))                                                   *)

let S2N_ELB_POST_TAC lth nth =
  REWRITE_TAC[] THEN GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  W(fun (asl,w) ->
    let e = find (fun c -> can (find_term (fun t -> match t with
                    Const("num_of_bytelist",_) -> true | _ -> false)) c)
                 (conjuncts w) in
    SUBGOAL_THEN e ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_ELB_BYTES_APPEND THEN ASM_REWRITE_TAC[lth] THEN nth;
      ALL_TAC]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `MAX a (a + b) = a + b`;
                              WORD_ADD; WORD_VAL]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; lth; WORD_ADD; WORD_VAL];;

let S2N_ELB_W16 = prove
 (S2N_ELB_W16_STMT,
  S2N_ELB_FITS_TAC S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`stuffer:int64`; `u:int16`; `bdata:int64`; `bsize:int32`;
    `word(LENGTH(pre:byte list)):int32`; `word(LENGTH(pre:byte list)):int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   `LENGTH(pre:byte list) + 2 <= val(bsize:int32)` `2`
   (S2N_ELB_POST_TAC (ISPEC `u:int16` LENGTH_TLS_U16)
     (FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term ((=) `tls_u16 u`)) (concl th))) THEN
      REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[])));;

let S2N_ELB_W8 = prove
 (S2N_ELB_W8_STMT,
  S2N_ELB_FITS_TAC S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`stuffer:int64`; `u:byte`; `bdata:int64`; `bsize:int32`;
    `word(LENGTH(pre:byte list)):int32`; `word(LENGTH(pre:byte list)):int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   `LENGTH(pre:byte list) + 1 <= val(bsize:int32)` `1`
   (S2N_ELB_POST_TAC (prove(`LENGTH [u:byte] = 1`, REWRITE_TAC[LENGTH; ONE]))
     (REWRITE_TAC[READ_MEMORY_BYTES_BYTES8; num_of_bytelist; MULT_CLAUSES;
                  ADD_CLAUSES] THEN
      ASM_REWRITE_TAC[])));;

let S2N_ELB_WB = prove
 (S2N_ELB_WB_STMT,
  S2N_ELB_FITS_TAC S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`stuffer:int64`; `data:int64`; `size:int32`; `bdata:int64`;
    `bsize:int32`; `word(LENGTH(pre:byte list)):int32`;
    `word(LENGTH(pre:byte list)):int32`; `fl:byte`;
    `num_of_bytelist(l:byte list)`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   `LENGTH(pre:byte list) + val(size:int32) <= val(bsize:int32)`
   `val(size:int32)`
   (S2N_ELB_POST_TAC (ASSUME `LENGTH(l:byte list) = val(size:int32)`)
     (ASM_REWRITE_TAC[])));;

let S2N_ELB_WRITE = prove
 (S2N_ELB_WRITE_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word(LENGTH(pre:byte list)):int32) = LENGTH pre`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC [`LENGTH(pre:byte list) <= val(bsize:int32)`;
                           `val(bsize:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_ELB_PREFIX_REGION_TAC THEN
  MP_TAC(SPECL [`stuffer:int64`; `blob:int64`; `data:int64`; `size:int32`;
                `bdata:int64`; `bsize:int32`;
                `word(LENGTH(pre:byte list)):int32`;
                `word(LENGTH(pre:byte list)):int32`; `fl:byte`;
                `num_of_bytelist(l:byte list)`; `pc:num`;
                `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
     S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_CASES_TAC `size:int32 = word 0` THENL
   [(* No bytes: the function returns at once, the cursors are kept *)
    SUBGOAL_THEN `l:byte list = []` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; VAL_WORD_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(bsize:int32) < LENGTH(pre:byte list))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(pre:byte list) <= val(bsize:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ALL; VAL_WORD_0; ADD_CLAUSES; APPEND_NIL] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP S2N_ELB_ENSURES_KEEP th)) THEN
    EXISTS_TAC
     `\s. read (memory :> bytes32(word_add stuffer (word 28))) s =
          word(LENGTH(pre:byte list)) /\
          read (memory :> bytes32(word_add stuffer (word 32))) s =
          word(LENGTH pre) /\
          read (memory :> bytes(bdata,LENGTH pre)) s =
          num_of_bytelist pre` THEN
    REPEAT CONJ_TAC THENL
     [S2N_ELB_SUBSUMED_TAC;
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_ELB_INVARIANT_TAC;
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < LENGTH(pre:byte list) + val(size:int32)`
  THENL
   [(* The error of a full stuffer *)
    ASM_REWRITE_TAC[ALL] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP S2N_ELB_ENSURES_KEEP th)) THEN
    EXISTS_TAC `\s:armstate. T` THEN
    REPEAT CONJ_TAC THENL
     [S2N_ELB_SUBSUMED_TAC;
      REWRITE_TAC[];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The bytes written after the prefix *)
  SUBGOAL_THEN `nonoverlapping (bdata:int64,LENGTH(pre:byte list))
                  (word_add bdata (word(LENGTH pre)),val(size:int32))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELB_ADJACENT THEN
    MAP_EVERY UNDISCH_TAC
     [`~(val(bsize:int32) < LENGTH(pre:byte list) + val(size:int32))`;
      `val(bsize:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP S2N_ELB_ENSURES_KEEP th)) THEN
  EXISTS_TAC
   `\s. read (memory :> bytes(bdata,LENGTH(pre:byte list))) s =
        num_of_bytelist pre` THEN
  REPEAT CONJ_TAC THENL
   [S2N_ELB_SUBSUMED_TAC;
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_ELB_INVARIANT_TAC;
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    S2N_ELB_POST_TAC (ASSUME `LENGTH(l:byte list) = val(size:int32)`)
      (ASM_REWRITE_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* Bit 0 of the FIPS byte, as tested by TST; the bound of a region without   *)
(* the address 0.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_FIPS = prove
 (`!fips:byte. ~bit 0 fips
               ==> val(word_and (word_zx fips:int64) (word 1)) = 0`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_BLAST
   `word_and (word_zx (fips:byte):int64) (word 1) = word(bitval(bit 0 fips))`]
  THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_0]);;

let S2N_ELB_NOWRAP = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) ==> val a + n <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `2 EXP 64 - val(a:int64)`]
           S2N_ELB_NONZERO) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`2 EXP 64 < val(a:int64) + n`;
                           `val(a:int64) < 2 EXP 64`] THEN ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `a < 2 EXP 64 ==> a + (2 EXP 64 - a) = 2 EXP 64`]
  THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64; MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The representation of the HMAC state across the steps (as in              *)
(* s2n_hkdf_extract_proof.ml): ABS for the facts about a state s, CONC for   *)
(* the state of a call.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_STRD s =
  list_mk_comb(`read:(armstate,num)component->armstate->num`,
    [`memory :> bytes(st:int64,432)`; s]);;

let S2N_ELB_ABS_TAC =
  let i1,i2,i3 = match CONJUNCTS S2N_ELB_INTRO with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_ELB_INTRO" in
  let preds = ["s2n_hmac_ctxs_gcc13_O2",i1; "s2n_hmac_keyed_gcc13_O2",i2;
               "s2n_hmac_state_gcc13_O2",i3] in
  fun s hb ->
    let rd = S2N_ELB_STRD s in
    REPEAT(FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        (Const(c,_),args) when can (assoc c) preds && last args = s ->
          ASSUME_TAC(MATCH_MP (assoc c preds) th)
      | _ -> failwith "S2N_ELB_ABS_TAC")) THEN
    W(fun (asl,w) ->
      if exists (fun (_,th) -> can (find_term ((=) rd)) (concl th)) asl
      then ABBREV_TAC(mk_eq(mk_var(hb,`:num`),rd)) else ALL_TAC);;

let S2N_ELB_CONC_TAC =
  let e1,e2,e3 = match CONJUNCTS S2N_ELB_ELIM with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_ELB_ELIM" in
  let elims = ["s2n_elb_ctxs",e1; "s2n_elb_keyed",e2; "s2n_elb_state",e3] in
  fun s ->
    W(fun (asl,w) ->
      let rd = S2N_ELB_STRD s in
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
          MAP_EVERY ASSUME_TAC ths);;

(* ------------------------------------------------------------------------- *)
(* The writers' corollaries for this stuffer (a blob of 514 bytes), the      *)
(* first write with no bytes before it.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_SPECIALIZE th subs rws =
  let vs = fst(strip_forall(concl th)) in
  let sub = map (fun (n,t) -> t,find (fun v -> fst(dest_var v) = n) vs) subs in
  let th1 = INST sub (SPEC_ALL th) in
  GENL (filter (fun v -> not(mem v (map snd sub))) vs) (REWRITE_RULE rws th1);;

let S2N_ELB_V514 = WORD_REDUCE_CONV `val(word 514:int32)`;;
let S2N_ELB_V6 = WORD_REDUCE_CONV `val(word 6:int32)`;;
let S2N_ELB_N6 = WORD_REDUCE_CONV `word 6:int32 = word 0`;;

let S2N_ELB_W16_0 = S2N_ELB_SPECIALIZE S2N_ELB_W16
  ["bsize",`word 514:int32`; "pre",`[]:byte list`]
  [S2N_ELB_V514; APPEND; LENGTH; ADD_CLAUSES; num_of_bytelist;
   READ_MEMORY_BYTES_TRIVIAL];;

let S2N_ELB_W8_S = S2N_ELB_SPECIALIZE S2N_ELB_W8
  ["bsize",`word 514:int32`] [S2N_ELB_V514];;

let S2N_ELB_WB_S = S2N_ELB_SPECIALIZE S2N_ELB_WB
  ["bsize",`word 514:int32`; "size",`word 6:int32`]
  [S2N_ELB_V514; S2N_ELB_V6; S2N_ELB_N6];;

let S2N_ELB_WRITE_S = S2N_ELB_SPECIALIZE S2N_ELB_WRITE
  ["bsize",`word 514:int32`] [S2N_ELB_V514];;

(* ------------------------------------------------------------------------- *)
(* The simulation: the frame at stackpointer + 400 (the bottom of the region *)
(* of the statement is stackpointer), the blob at 488, the stuffer at 512    *)
(* and the buffer of the HkdfLabel at 552; the calls keyed by their entry    *)
(* addresses (memset through the PLT), the two calls of write_uint8 and of   *)
(* write told apart by their return addresses, and the bytes written so far  *)
(* (PRE) found from the fact about the buffer.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_BLOB = `word_add stackpointer (word 488):int64`;;
let S2N_ELB_STF = `word_add stackpointer (word 512):int64`;;
let S2N_ELB_BUF = `word_add stackpointer (word 552):int64`;;

let S2N_ELB_VALUE asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_ELB_PRE asl s =
  let rec go l =
    match l with
      [] -> `[]:byte list`
    | (_,th)::t ->
        (match concl th with
           Comb(Comb(Const("=",_),
                Comb(Comb(Const("read",_),
                          Comb(Comb(Const(":>",_),Const("memory",_)),
                               Comb(Const("bytes",_),
                                    Comb(Comb(Const(",",_),a),
                                         Comb(Const("LENGTH",_),p))))),s')),
                Comb(Const("num_of_bytelist",_),p'))
             when a = S2N_ELB_BUF && s' = s && p = p' -> p
         | _ -> go t) in
  go asl;;

let S2N_ELB_RET asl s =
  match S2N_ELB_VALUE asl `read X30:armstate->int64` s with
    Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n - layout "s2n_hkdf_expand_label"
  | _ -> failwith "S2N_ELB_RET";;

(* After s2n_stuffer_init in s: the data pointer and the size of the blob of *)
(* the stuffer, copied from the blob, and the flags byte as flv              *)

let S2N_ELB_STUFFER_FIELDS_TAC s =
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
            (SPECL [S2N_ELB_STF; S2N_ELB_BLOB; `blv:num`; s]
               S2N_ELB_BLOB_COPY))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let fl = find_term (fun t ->
      match t with
        Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),Const("memory",_)),
                       Comb(Const("bytes8",_),_))),s') -> s' = s
      | _ -> false)
      (concl(snd(find (fun (_,th) ->
         match concl th with
           Comb(Const("~",_),Comb(Comb(Const("bit",_),n),_)) -> n = `1`
         | _ -> false) asl))) in
    ABBREV_TAC(mk_eq(`flv:byte`,fl)));;

(* The arguments of the writers in their register forms *)

let S2N_ELB_ZX_SUB16 = prove
 (`!x:int32. word_subword (word_zx (word_zx (word_zx x:int16):int64):int32)
                          (0,16):int16 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN;
                           DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `65536 = 2 EXP 16`; ARITH_RULE
    `18446744073709551616 = 2 EXP 64`; ARITH_RULE `4294967296 = 2 EXP 32`;
    MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELB_U8_LSIZE = prove
 (`!x:int32. val x <= 249
     ==> word_subword (word_subword (word_zx (word_zx (word_add x (word 6))
                                       :int64):int32) (0,16):int16)
                      (0,8):byte = word(val x + 6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_8; DIMINDEX_16; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  SUBGOAL_THEN `val(x:int32) + 6 < 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 256 ==> n < 65536`;
               ARITH_RULE `n < 256 ==> n < 4294967296`]);;

let S2N_ELB_U8_CSIZE = prove
 (`!x:int32. word_subword (word_subword (word_zx (word_zx (word_zx x:byte)
                                       :int64):int32) (0,16):int16)
                          (0,8):byte = word(val x)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[EXP; DIV_1; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ELB_ARG_TAC r k t ths =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let rd = list_mk_icomb "read" [r; s] in
  SUBGOAL_THEN (mk_eq(rd,t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(ASM_SIMP_TAC ths THEN NO_TAC) THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN; VAL_WORD;
                VAL_WORD_ADD; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
    REWRITE_TAC ths THEN
    REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; ARITH_RULE `65536 = 2 EXP 16`;
                ARITH_RULE `4294967296 = 2 EXP 32`;
                ARITH_RULE `18446744073709551616 = 2 EXP 64`;
                MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
    ALL_TAC];;

(* The data of a blob with a size are not NULL *)

let S2N_ELB_DATA_NZ = prove
 (`!(a:int64) (n:int32).
     nonoverlapping (a,val n) (word 0,1) ==> ~(n = word 0) ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `val(n:int32)`; `0`] S2N_ELB_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  UNDISCH_TAC `~(n:int32 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

(* The length of the bytes written so far *)

let S2N_ELB_LENGTH_CONV =
  REWRITE_CONV[LENGTH_APPEND; LENGTH_TLS_U16; LENGTH] THENC NUM_REDUCE_CONV;;

(* Arithmetic on the lengths of the bytes written, with the facts about the  *)
(* sizes of the label and the context                                        *)

let S2N_ELB_LEN_ARITH_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    (is_binary "<=" c || is_binary "<" c ||
     (is_eq c && type_of(lhand c) = `:num`) ||
     (is_neg c && (is_binary "<" (rand c) || is_binary "<=" (rand c)))) &&
    (can (find_term ((=) `lsize:int32`)) c ||
     can (find_term ((=) `csize:int32`)) c) &&
    not(can (find_term ((=) `memory`)) c)))) THEN
  CONV_TAC S2N_ELB_LENGTH_CONV THEN ARITH_TAC;;

(* A fact about the room for n more bytes after pre: the corollaries' fits *)

let S2N_ELB_FITS_FACT_TAC pre n =
  let tm = mk_binary "<=" (mk_binary "+" (mk_comb(`LENGTH:byte list->num`,pre),
                                          n),`514`) in
  SUBGOAL_THEN tm ASSUME_TAC THENL [S2N_ELB_LEN_ARITH_TAC; ALL_TAC];;

(* Before a call of s2n_stuffer_write: the room before it, and the case of   *)
(* the room for the bytes (always there for the label, split on              *)
(* 504 < lsize + csize for the context)                                      *)

let S2N_ELB_WRITE_PRE_TAC first pre =
  let lp = mk_comb(`LENGTH:byte list->num`,pre) in
  let sz = if first then `val(lsize:int32)` else `val(csize:int32)` in
  let room = mk_binary "<=" (lp,`514`)
  and full = mk_binary "<" (`514`,mk_binary "+" (lp,sz)) in
  let arith = S2N_ELB_LEN_ARITH_TAC in
  SUBGOAL_THEN room ASSUME_TAC THENL [arith; ALL_TAC] THEN
  (if first then
     SUBGOAL_THEN (mk_neg full) ASSUME_TAC THENL [arith; ALL_TAC]
   else
     ASM_CASES_TAC `504 < val(lsize:int32) + val(csize:int32)` THENL
      [SUBGOAL_THEN full ASSUME_TAC THENL [arith; ALL_TAC];
       SUBGOAL_THEN (mk_neg full) ASSUME_TAC THENL [arith; ALL_TAC]]);;

(* After the write of the context (when the bytes fit): the length of all    *)
(* the bytes as nl, with its bound, so that the store of the size of the     *)
(* info blob keeps the fact about them                                       *)

let S2N_ELB_LENGTH_ABBREV_TAC pre =
  let p6 = mk_icomb(mk_icomb(`APPEND:byte list->byte list->byte list`,pre),
                    `cb:byte list`) in
  let lp6 = mk_comb(`LENGTH:byte list->num`,p6) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> can (find_term ((=) lp6)) (concl th)) asl then
      SUBGOAL_THEN (mk_binary "<=" (lp6,`514`)) ASSUME_TAC THENL
       [S2N_ELB_LEN_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC(mk_eq(`nl:num`,lp6))
    else ALL_TAC);;

(* The info blob at the call of s2n_custom_hkdf_expand: its size is that of  *)
(* the bytes written, nl, and they are the HkdfLabel                         *)

let S2N_ELB_LABEL_TM =
  `tls_hkdf_label (lb:byte list) (cb:byte list) (val(osize:int32))`;;

let S2N_ELB_INFO_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let lth = MP (SPECL [`osize:int32`; `lsize:int32`; `csize:int32`;
                         `lb:byte list`; `cb:byte list`] S2N_ELB_LABEL)
                 (CONJ (ASSUME `LENGTH(lb:byte list) = val(lsize:int32)`)
                       (ASSUME `LENGTH(cb:byte list) = val(csize:int32)`)) in
    let bfact = list_mk_comb(`read:(armstate,byte list)component->armstate->
                                byte list`,
      [`memory :> bytelist(word_add stackpointer (word 552):int64,nl)`; s])
    and szr = list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
      [`memory :> bytes32(word_add stackpointer (word 496))`; s]) in
    SUBGOAL_THEN `val(word nl:int32) = nl` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `nl <= 514` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(bfact,S2N_ELB_LABEL_TM)) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM lth] THEN
      REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = szr)) THEN
    REWRITE_TAC[WORD_SUB_0; WORD_ZX_ZX_32_64] THEN DISCH_TAC);;

(* The string "tls13 " for s2n_stuffer_write_bytes at step k: its bytes,     *)
(* the size in W2 and the length of the list                                 *)

let S2N_ELB_STR6 =
  `[word 116; word 108; word 115; word 49; word 51; word 32]:byte list`;;

let S2N_ELB_STRING_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("aligned_bytes_loaded",_),s'),_),_) when s' = s ->
        ASSUME_TAC(CONJUNCT2(REWRITE_RULE[READ_BYTELIST_EQ_BYTES]
                     (MATCH_MP S2N_ELB_TLS13_STRING th)))
    | _ -> NO_TAC) THEN
  S2N_ELB_WREG_TAC `W2` k `word 6:int32` [] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = mk_comb(`read X1:armstate->int64`,s)
    then ASSUME_TAC(REWRITE_RULE[GSYM WORD_ADD] th) else NO_TAC) THEN
  ASSUME_TAC(prove(mk_eq(mk_comb(`LENGTH:byte list->num`,S2N_ELB_STR6),`6`),
                   REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV));;

(* The bytes of the secret as a byte list again for the call of              *)
(* s2n_custom_hkdf_expand (kept as a bytes fact through the other calls)     *)

let S2N_ELB_SECRET_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let tm = mk_eq(list_mk_comb(`read:(armstate,byte list)component->armstate->
                                 byte list`,
                   [`memory :> bytelist(sdata:int64,val(ssize:int32))`; s]),
                 `sb:byte list`) in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC];;

(* The cases of a conditional postcondition among the assumptions *)

let S2N_ELB_POST_CASES_TAC =
  let rec tac g =
    (FIRST_X_ASSUM(fun th ->
       if is_cond(concl th) then
         let c = rand(rator(rator(concl th))) in
         MP_TAC th THEN ASM_CASES_TAC c THEN ASM_REWRITE_TAC[] THEN
         STRIP_TAC
       else failwith "S2N_ELB_POST_CASES_TAC") THEN
     TRY tac) g in
  TRY tac;;

(* S2N_RUN_TAC with offsets to stop at (S2N_ELB_STOPS, for debugging) *)

let S2N_ELB_STOPS = ref ([]:int list);;

let S2N_ELB_RUN_GEN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_ELB_RUN_GEN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_ELB_RUN_GEN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_ELB_RUN_GEN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      let stops = !S2N_ELB_STOPS in
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_ELB_RUN_GEN_TAC: TLS variable")
              | None -> failwith "S2N_ELB_RUN_GEN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_ELB_RUN_TAC =
  let ex = S2N_HKDF_EXPAND_LABEL_GCC13_O2_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                 (len, ex, CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and si = sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and w16 = sim S2N_ELB_W16_0
  and w8 = sim S2N_ELB_W8_S
  and wb = sim S2N_ELB_WB_S
  and wr = sim S2N_ELB_WRITE_S
  and fm = sim S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ce = sim (S2N_ELB_REBASE 400
                  S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let st_of k = mk_var("s"^string_of_int(k-1),`:armstate`)
  and st_at k = mk_var("s"^string_of_int k,`:armstate`) in
  let blob = S2N_ELB_BLOB and stf = S2N_ELB_STF and buf = S2N_ELB_BUF in
  let tail = [`tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let str6 = `[word 116; word 108; word 115; word 49; word 51; word 32]
              :byte list` in
  S2N_ELB_RUN_GEN_TAC (ex,
   [layout "plt_memset",
    (fun k -> ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
              ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
              S2N_CALL_TAC "memset" ex
               [buf; `word 0:int64`; `word 514:int64`; `read X30 s`] (k + 4));
    layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_init",
    (fun k -> S2N_ELB_WREG_TAC `W2` k `word 514:int32` [] THEN
              bi ([blob; buf; `word 514:int32`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`] @ tail) k);
    layout "s2n_stuffer_init",
    (fun k ->
       ABBREV_TAC (mk_eq(`blv:num`,
         list_mk_comb(`read:(armstate,num)component->armstate->num`,
           [`memory :> bytes(word_add stackpointer (word 488):int64,24)`;
            st_of k]))) THEN
       si ([stf; blob; `blv:num`; `pc:num`; `read X30 s`; `read SP s`;
            `tga:int64`] @ tail) k THEN
       S2N_ELB_STUFFER_FIELDS_TAC (st_at k));
    layout "s2n_stuffer_write_uint16",
    (fun k ->
       S2N_ELB_ARG_TAC `W1 :> bottom_16` k `word_zx(osize:int32):int16` [] THEN
       w16 ([stf; `word_zx(osize:int32):int16`; buf; `flv:byte`; `pc:num`;
             `read X30 s`; `read SP s`; `tga:int64`] @ tail) k);
    layout "s2n_stuffer_write_uint8",
    (fun k -> W(fun (asl,w) ->
       let s = st_of k in
       let pre = S2N_ELB_PRE asl s in
       let first = (S2N_ELB_RET asl s = 0xc4) in
       let u = if first then `word(val(lsize:int32) + 6):byte`
               else `word(val(csize:int32)):byte` in
       (if first then
          SUBGOAL_THEN `val(lsize:int32) <= 249` ASSUME_TAC THENL
           [UNDISCH_TAC `~(249 < val(lsize:int32))` THEN ARITH_TAC;
            ALL_TAC]
        else ALL_TAC) THEN
       S2N_ELB_ARG_TAC `W1 :> bottom_16 :> bottom_8` k u
         [S2N_ELB_U8_LSIZE; S2N_ELB_U8_CSIZE] THEN
       S2N_ELB_FITS_FACT_TAC pre `1` THEN
       w8 ([stf; u; buf; `flv:byte`; pre; `pc:num`; `read X30 s`; `read SP s`;
            `tga:int64`; `mmf:int64`] @ tail) k));
    layout "s2n_stuffer_write_bytes",
    (fun k -> W(fun (asl,w) ->
       let s = st_of k in
       let pre = S2N_ELB_PRE asl s in
       S2N_ELB_STRING_TAC k THEN
       S2N_ELB_FITS_FACT_TAC pre `6` THEN
       wb ([stf; `word(pc + rodata_string_tls13):int64`; buf; `flv:byte`; pre;
            str6; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
            `mmf:int64`] @ tail) k));
    layout "s2n_stuffer_write",
    (fun k -> W(fun (asl,w) ->
       let s = st_of k in
       let pre = S2N_ELB_PRE asl s in
       let first = (S2N_ELB_RET asl s = 0xec) in
       let blb,dat,sz,l =
         if first then `label:int64`,`ldata:int64`,`lsize:int32`,`lb:byte list`
         else `context:int64`,`cdata:int64`,`csize:int32`,`cb:byte list` in
       S2N_ELB_WRITE_PRE_TAC first pre THEN
       wr ([stf; blb; dat; sz; buf; `flv:byte`; pre; l; `pc:num`;
            `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`] @ tail) k THEN
       (if first then ALL_TAC else S2N_ELB_LENGTH_ABBREV_TAC pre)));
    layout "s2n_is_in_fips_mode",
    (fun k -> fm [`fips:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_custom_hkdf_expand",
    (fun k ->
       S2N_ELB_CONC_TAC (st_of k) THEN
       S2N_ELB_WREG_TAC `W1` k `word_zx(x1:int64):int32` [] THEN
       S2N_ELB_INFO_TAC k THEN
       S2N_ELB_SECRET_TAC k THEN
       ce [`st:int64`; `word_zx(x1:int64):int32`; `secret:int64`; blob;
           `out:int64`; `sdata:int64`; `ssize:int32`; `sb:byte list`; buf;
           `word nl:int32`; S2N_ELB_LABEL_TM; `odata:int64`; `osize:int32`;
           `ictx:int64`;
           `ikctx:int64`; `octx:int64`; `okctx:int64`; `mds:num->int64`;
           `H:num->byte list->byte list`; `HL:num->num`;
           `read (memory :> bytes(ka:int64,kl)) s`; `pc:num`; `read X30 s`;
           `stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
           `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
           `mmf:int64`; `sk:num`; `ka:int64`; `kl:num`;
           `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
       S2N_ELB_POST_CASES_TAC THEN
       S2N_ELB_ABS_TAC (st_at k) "hb1")]);;

(* The branch on the length of the label (CMP with 249, B.HI) *)

let S2N_ELB_HI249 =
  let th = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
             (ISPECL [`a:int32`; `word 249:int32`] S2N_WORD_HI_LEMMA)) in
  CONJ th (REWRITE_RULE[VAL_EQ_0] th);;

(* Rewrite only the PC fact of the current state, with ths and the pure      *)
(* facts among the assumptions (the postcondition of the goal still has the  *)
(* conditions of the callee's outcomes in their original forms)              *)

let S2N_ELB_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let isread t = match t with Const("read",_) -> true | _ -> false in
    let pure = filter (fun th -> not(can (find_term isread) (concl th)))
                 (map snd asl) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(REWRITE_RULE (ths @ pure) th) else NO_TAC));;

let S2N_ELB_BLR_TAC =
  W(fun (asl,w) ->
    let th = MATCH_MP S2N_ELB_FIPS (ASSUME `~bit 0 (fips:byte)`) in
    S2N_ELB_PC_TAC [th; REWRITE_RULE[VAL_EQ_0] th; GSYM WORD_ADD; VAL_EQ_0;
                    S2N_ELB_HI249; WORD_ZX_ZX_32_64]);;

(* ------------------------------------------------------------------------- *)
(* The setup: the stack facts (the frame of 672 bytes at stackpointer + 400, *)
(* the region of s2n_custom_hkdf_expand the bottom sk + 400 bytes), the      *)
(* pointers into the frame are not NULL, the preserved registers, the facts  *)
(* about the label, the context and the output in the forms the loads and    *)
(* the writers use, and the abstract fact for the HMAC state.                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_NZ_TAC k =
  MP_TAC(SPECL [`stackpointer:int64`; `1072`; mk_small_numeral k]
           S2N_ELB_NONZERO) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; DISCH_TAC];;

let S2N_ELB_PREP_TAC =
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1072):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_ELB_NZ_TAC 488 THEN S2N_ELB_NZ_TAC 512 THEN S2N_ELB_NZ_TAC 552 THEN
  (SUBGOAL_THEN `val(word_add stackpointer (word 552):int64) + 514 <=
                 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(SPECL [`stackpointer:int64`; `1072`] S2N_ELB_NOWRAP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC MOD_DOWN_CONV THEN ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(word(pc + rodata_string_tls13):int64 = word 0)`
   ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `pc + rodata_string_tls13 < 2 EXP 64`
     (fun th -> SIMP_TAC[MOD_LT; th]) THENL
     [UNDISCH_TAC `pc + libs2n_size <= 2 EXP 64` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ARITH_TAC];
    ALL_TAC]) THEN
  S2N_ELB_STACK_TAC 1072 400 THEN
  S2N_ELB_SUBSTACK_TAC 1072 400 THEN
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
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  TRY(FIRST_ASSUM(fun th ->
        if lhand(concl th) =
           `read (memory :> bytes32(word_add out (word 8))) s0`
        then STRIP_ASSUME_TAC(MATCH_MP S2N_ELB_LOW th) else NO_TAC)) THEN
  TRY(FIRST_ASSUM(fun th ->
        if lhand(concl th) =
           `read (memory :> bytes32(word_add context (word 8))) s0`
        then STRIP_ASSUME_TAC(MATCH_MP S2N_ELB_LOW th) else NO_TAC)) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o check (fun th ->
          lhand(concl th) =
          `read (memory :> bytelist(ldata,val(lsize:int32))) s0`))) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o check (fun th ->
          lhand(concl th) =
          `read (memory :> bytelist(cdata,val(csize:int32))) s0`))) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o check (fun th ->
          lhand(concl th) =
          `read (memory :> bytelist(sdata,val(ssize:int32))) s0`))) THEN
  S2N_ELB_ABS_TAC `s0:armstate` "hb0";;

let S2N_ELB_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
              UNWIND_THM1; UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_ELB_FRAME_TAC; S2N_ELB_STATE_GOAL_TAC; S2N_ELB_FRAME_POST_TAC;
         CONV_TAC WORD_RULE];;

let S2N_ELB_PC_COND (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  try is_cond(rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = l) asl))))
  with Failure _ -> false;;

let S2N_ELB_PATH_TAC =
  let rec drive n g =
    if S2N_ELB_PC_COND g then
      if n = 0 then failwith "S2N_ELB_PATH_TAC: unresolved branch" else
      (S2N_ELB_BLR_TAC THEN
       (fun g -> if S2N_ELB_PC_COND g
                 then failwith "S2N_ELB_PATH_TAC: branch" else ALL_TAC g) THEN
       S2N_ELB_RUN_TAC THEN drive (n - 1)) g
    else ALL_TAC g in
  S2N_ELB_PREP_TAC THEN S2N_ELB_RUN_TAC THEN drive 10 THEN
  S2N_ELB_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof: the case splits on the NULL tests and on the length of the     *)
(* label before the simulation; those on the room for the context and on     *)
(* the cases of s2n_custom_hkdf_expand are made in the calls' handlers.      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELB_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:int32`; `secret:int64`; `label:int64`;
    `context:int64`; `out:int64`; `sdata:int64`; `ssize:int32`;
    `sb:byte list`; `ldata:int64`; `lsize:int32`; `lb:byte list`;
    `cdata:int64`; `csize:int32`; `cb:byte list`; `odata:int64`;
    `osize:int32`; `fips:byte`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
    `okctx:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1072 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
    `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; tls_hkdf_expand_label;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Comb(Const("memset_contract",_),_),_),_),_) ->
        LABEL_TAC "memset" (REWRITE_RULE[memset_contract] th)
    | _ -> failwith "memset");;

let S2N_ELB_MP_TAC p q =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) p)) (lhand(concl th)) &&
    not(can (find_term ((=) q)) (lhand(concl th))))) THEN
  ASM_REWRITE_TAC[ALL] THEN STRIP_TAC;;

let S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ELB_INTRO_TAC THEN
  ASM_CASES_TAC `label:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELB_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `context:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELB_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELB_PATH_TAC; ALL_TAC] THEN
  S2N_ELB_MP_TAC `out:int64` `st:int64` THEN
  SUBGOAL_THEN `~(lsize:int32 = word 0) ==> ~(ldata:int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELB_DATA_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(csize:int32 = word 0) ==> ~(cdata:int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ELB_DATA_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `249 < val(lsize:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_ELB_PATH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `secret:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_ELB_PATH_TAC; ALL_TAC] THEN
    S2N_ELB_MP_TAC `secret:int64` `T` THEN S2N_ELB_PATH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELB_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `secret:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_ELB_PATH_TAC; ALL_TAC] THEN
  S2N_ELB_MP_TAC `secret:int64` `T` THEN
  S2N_ELB_PATH_TAC);;
