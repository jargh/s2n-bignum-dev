(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_calculate_finished_mac_ws_spec.ml, the  *)
(* strengthening of the committed theorem with the state of the hash state   *)
(* at st after a success. The proof is that of the committed one: split on   *)
(* the test of the length of the digests (an error report) and on the flag   *)
(* ready of the hash state; the calls of s2n_blob_init, s2n_hash_digest and  *)
(* s2n_hkdf_extract, the last two with corollaries of their theorems whose   *)
(* outcomes are merged for the cases of the calls (HD, HE; the output of     *)
(* s2n_hash_digest framed as the 48 bytes of the buffer of the frame). The   *)
(* new facts: the corollary HD has the five fields of the hash state that    *)
(* s2n_hash_digest leaves (its postcondition, expanded as memory facts in    *)
(* the success disjunct) and they are carried over the call of               *)
(* s2n_hkdf_extract, whose frame is apart from st (the output buffer is      *)
(* stated apart from it); at the end the state is rebuilt from those facts   *)
(* and the context fact of the frames (KA_TAC). The frames of the contexts   *)
(* of the hash state and of the HMAC state are composed at the end           *)
(* (FRAME_HASH, FRAME_BOTH). The helpers for the stack windows and frames    *)
(* are copied from s2n_tls13_calculate_finished_mac_proof.ml with the        *)
(* prefix S2N_TFMW_.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_calculate_finished_mac_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_calculate_finished_mac";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TFMW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TFMW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TFMW_CONTAINED_TAC");;

let S2N_TFMW_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TFMW_CONTAINED_TAC in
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

let S2N_TFMW_SUBSUMED_TAC =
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
      | _ -> S2N_TFMW_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TFMW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TFMW_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TFMW_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TFMW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TFMW_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TFMW_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TFMW_FLIP (MATCH_MP S2N_TFMW_SUBREGION
                         (CONJ (S2N_TFMW_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TFMW_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TFMW_STACK_BOUND = prove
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

let S2N_TFMW_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TFMW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TFMW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption (a callee's postcondition).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TFMW_COND_TAC =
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
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement: its theorem for the stack pointer  *)
(* word_add stackpointer (word(j + l)) with the window                       *)
(* (word_sub (word_add stackpointer (word j)) (word sk),sk + l) (REBASE2),   *)
(* and the facts about the window (GWINDOW_TAC) and about the frame of the   *)
(* caller above it (ABOVE2_TAC), as in s2n_custom_hkdf_extract_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TFMW_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_TFMW_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_TFMW_GWINDOW = prove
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

let S2N_TFMW_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TFMW_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TFMW_FLIP (MATCH_MP th (S2N_TFMW_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TFMW_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TFMW_STACK_ABOVE) THEN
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
(* Two facts read c s = v and read c s = v' with v a variable: substitute    *)
(* v' for v (MERGE); the fact read wr s = v for a 32-bit register (WREG).    *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_MERGE_TAC =
  let is_read_fact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),_),Var(_,_)) -> true | _ -> false) in
  let rec tac (asl,w) =
    let eqs = mapfilter (fun (_,th) ->
      if is_read_fact(concl th) then th else fail()) asl in
    let rec find_pair l =
      match l with
        [] -> failwith "S2N_TFMW_MERGE_TAC"
      | th::rest ->
          let l1,v1 = dest_eq(concl th) in
          try let th2 = find (fun th2 -> lhand(concl th2) = l1 &&
                                         not(rand(concl th2) = v1)) rest in
              let v2 = rand(concl th2) in
              if is_var v1 then TRANS (SYM th) th2
              else if is_var v2 then TRANS (SYM th2) th
              else failwith "S2N_TFMW_MERGE_TAC"
          with Failure _ -> find_pair rest in
    (try let eth = find_pair eqs in SUBST_ALL_TAC eth THEN tac
     with Failure _ -> ALL_TAC) (asl,w) in
  tac;;

let S2N_TFMW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;



(* ------------------------------------------------------------------------- *)
(* The calls. The HMAC state of the frame is at word_add stackpointer (word  *)
(* 1152), the byte of the digest length at word_add stackpointer (word       *)
(* 1151).                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_TFMW_POST_STATE" | s::_ -> s;;

let S2N_TFMW_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* Remove the facts about a callee's stack window after its call (stores     *)
(* check each memory fact against every fact of disjointness)                *)

let S2N_TFMW_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* Zero extensions (as in s2n_server_hello_write_message_proof.ml) and the   *)
(* frames of the contexts composed.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_TFMW_ZX8 = prove
 (`!k:byte. word_zx(word_zx k:int64):int32 = word_zx k /\
            word_zx(word_zx(word_zx k:int32):int64):int32 = word_zx k /\
            val(word_zx k:int32) = val k`,
  GEN_TAC THEN
  SIMP_TAC[S2N_TFMW_ZX_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_TFMW_CTX0 = prove
 (`!p a b c. (if p then a /\ b /\ c else c) ==> c`,
  MESON_TAC[]);;

let S2N_TFMW_FRAME_HASH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 ctx ictx ikctx
    octx okctx.
     evp_md_ctx_frame mdr ko m ctx m1 /\
     mdr m ictx 0 [] /\ mdr m ikctx 0 [] /\ mdr m octx 0 [] /\
     mdr m okctx 0 [] /\
     ~(ctx = ictx) /\ ~(ctx = ikctx) /\ ~(ctx = octx) /\ ~(ctx = okctx)
     ==> mdr m1 ictx 0 [] /\ mdr m1 ikctx 0 [] /\ mdr m1 octx 0 [] /\
         mdr m1 okctx 0 [] /\
         s2n_hmac_frame mdr ko m [ctx; ictx; ikctx; octx; okctx] m1`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

let S2N_TFMW_FRAME_BOTH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 ctx ictx
    ikctx octx okctx.
     evp_md_ctx_frame mdr ko m ctx m1 /\ mdr m1 ctx 0 [] /\
     s2n_hmac_frame mdr ko m1 [ictx; ikctx; octx; okctx] m2 /\
     ~(ctx = ictx) /\ ~(ctx = ikctx) /\ ~(ctx = octx) /\ ~(ctx = okctx)
     ==> mdr m2 ctx 0 [] /\
         s2n_hmac_frame mdr ko m [ctx; ictx; ikctx; octx; okctx] m2`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of s2n_hash_digest and s2n_hkdf_extract for the cases of     *)
(* the calls (non-NULL pointers, a hash algorithm from 1 to 6), with their   *)
(* outcomes merged (STATE_CTXS: the representation of the HMAC state after   *)
(* s2n_hkdf_extract keeps its contexts).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_STATE_CTXS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`,
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_TFMW_MERGE_STMT th nn q' =
  let vs,body = strip_forall th in
  let a,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let p = el 1 args and c = el 3 args in
  let simp t = rhs(concl(REWRITE_CONV (CONJUNCTS(ASSUME nn)) t)) in
  list_mk_forall(vs,mk_imp(mk_conj(nn,simp a),
    list_mk_comb(ensc,[el 0 args; simp p; q'; c])));;

(* Frame subsumption for frames whose leaves have a length bounded by an     *)
(* assumption (as S2N_TFMW_SUBSUMED_TAC, with CONTAINED_VAL_SUB for the     *)
(* same base)                                                                *)

let S2N_TFMW_LEAF2_TAC =
  let cont_tac =
    S2N_TFMW_CONTAINED_TAC ORELSE
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) when a = b ->
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN
          REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           FIRST_ASSUM(fun th ->
             if concl th = mk_neg(mk_binop `(<):num->num->bool` n m)
             then MP_TAC th THEN ARITH_TAC else NO_TAC))
      | _ -> NO_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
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
let S2N_TFMW_SUBSUMED2_TAC =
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
      | _ -> S2N_TFMW_LEAF2_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* The conditions on the output of s2n_hash_digest for a non-zero size,      *)
(* stated for every size (UNCOND)                                            *)

let S2N_TFMW_UNCOND =
  let rec f t =
    if is_conj t then mk_conj(f(lhand t),f(rand t))
    else if is_imp t && lhand t = `~(size:int32 = word 0)` then rand t
    else t in
  fun tm ->
    let vs,body = strip_forall tm in
    let a,ens = dest_imp body in
    list_mk_forall(vs,mk_imp(f a,ens));;

let S2N_TFMW_HD_STMT =
  let t = S2N_TFMW_MERGE_STMT
   (S2N_TFMW_UNCOND S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT)
   `~(st:int64 = word 0) /\ ~(out:int64 = word 0) /\ ~(alg = 0) /\
    alg <= 6 /\
    (HL:num->num) alg = EL alg s2n_hash_digest_sizes_gcc13_O2 /\
    val(size:int32) <= 48`
   `\s. read PC s = returnaddress /\
        (read X0 s = word 0 /\
         EL alg s2n_hash_digest_sizes_gcc13_O2 = val(size:int32) /\
         read (memory :> bytelist(out,EL alg s2n_hash_digest_sizes_gcc13_O2))
              s = (H:num->byte list->byte list) alg bs /\
         (?m'. read (memory :> bytes(ka,kl)) s = m' /\
               (mdr:num->int64->num->byte list->bool) m' ctx 0 [] /\
               evp_md_ctx_frame mdr (ko:num->K) m ctx m' /\
               s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg F [] s) \/
         read X0 s = word 0xffffffff /\
         (?m'. read (memory :> bytes(ka,kl)) s = m' /\
               mdr m' ctx 0 [] /\
               evp_md_ctx_frame mdr ko m ctx m'))` in
  let vs,body = strip_forall t in
  let old = find_term (fun u -> match u with
      Comb(Const("bytes",_),Comb(Comb(Const(",",_),a),Comb(Const("val",_),_)))
        -> a = `out:int64` | _ -> false) body in
  let nw = mk_comb(rator old,
             mk_pair(`out:int64`,mk_small_numeral 48)) in
  list_mk_forall(vs,subst [nw,old] body);;

(* -1 is not 0, for the implication of the new conjunct on the failures     *)

let S2N_TFMW_NEQ_M1_0 = prove
 (`~(word 4294967295:int64 = word 0)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_TFMW_HD = prove
 (S2N_TFMW_HD_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl th)) THEN
                        EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
    SUBGOAL_THEN `~(alg = 8)` ASSUME_TAC THENL
     [UNDISCH_TAC `alg <= 6` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[GSYM subsumed; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ETA_AX] THEN S2N_TFMW_SUBSUMED2_TAC]);;

let S2N_TFMW_HE_STMT =
  S2N_TFMW_MERGE_STMT S2N_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   `~(st:int64 = word 0) /\ ~(salt:int64 = word 0) /\
    ~(key:int64 = word 0) /\ ~(prk:int64 = word 0)`
   `\s. read PC s = returnaddress /\
        (?m'. read (memory :> bytes(ka,kl)) s = m' /\
              s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s /\
              s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
                (ko:num->K) m [ictx; ikctx; octx; okctx] m') /\
        (read X0 s = word 0 /\
         read (memory :> bytes32(word_add prk (word 8))) s =
         word(EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2) /\
         read (memory :> bytelist
                (pdata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
         tls_hkdf_extract
           (s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list) (val alg))
           (s2n_hmac_block_gcc13_O2 (val alg)) sb kb \/
         read X0 s = word 0xffffffff)`;;

let S2N_TFMW_HE = prove
 (S2N_TFMW_HE_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_TFMW_STATE_CTXS]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the callees for the stack pointers of their calls.        *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_BI_TH =
  let th = S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = `word_add stackpointer (word 352):int64` in
  GENL vs (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV)
            (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TFMW_HD_TH =
  S2N_TFMW_REBASE2 256 96
   (REWRITE_RULE[s2n_hash_state_gcc13_O2; LENGTH] S2N_TFMW_HD);;

let S2N_TFMW_HE_TH =
  S2N_TFMW_REBASE 352
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2] S2N_TFMW_HE));;

(* The condition HI of the comparison of the length with 48                  *)

let S2N_TFMW_HI48 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 48:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The run of a path, with the calls.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_WREG8_TAC wr =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), `word_zx(kz:byte):int32`)) ASSUME_TAC
    THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_TFMW_ZX8];
      ALL_TAC]);;

let S2N_TFMW_RUN_TAC =
  let ex = S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let aws = [`sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let buf = `word_add stackpointer (word 448):int64`
  and blob = `word_add stackpointer (word 424):int64` in
  let bi_tac k =
    S2N_TFMW_WREG8_TAC `read W2` THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TFMW_BI_TH)
     [blob; buf; `word_zx(kz:byte):int32`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] k
  and hd_tac k =
    S2N_TFMW_WREG8_TAC `read W2` THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(SPEC `kz:byte` S2N_TFMW_ZX8))) THEN
    SUBGOAL_THEN `val(kz:byte) <= 48` ASSUME_TAC THENL
     [UNDISCH_TAC `~(48 < val(kz:byte))` THEN ARITH_TAC; ALL_TAC] THEN
    S2N_TFMW_GWINDOW_TAC 256 96 496 THEN S2N_TFMW_ABOVE2_TAC 256 96 496 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TFMW_HD_TH)
     ([`st:int64`; buf; `word_zx(kz:byte):int32`; `ctx:int64`;
       `halg:num`; `ready:bool`; `bs:byte list`; `mds:num->int64`;
       `H:num->byte list->byte list`; `HL:num->num`;
       `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
       `fnf:int64`; `xff:int64`] @ aws) k THEN
    S2N_TFMW_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 256)) (word sk)` THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if concl th = `EL halg s2n_hash_digest_sizes_gcc13_O2 = val(kz:byte)`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC)) THEN
    FIRST_ASSUM(fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;_;m1]) when a = `m:num` ->
          MP_TAC(SPECL [`mdr:num->int64->num->byte list->bool`;
                        `ko:num->K`; `m:num`; m1; `ctx:int64`;
                        `ictx:int64`; `ikctx:int64`; `octx:int64`;
                        `okctx:int64`] S2N_TFMW_FRAME_HASH) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC
      | _ -> NO_TAC)
  and he_tac k =
    S2N_TFMW_WREG_TAC `read W1` `alg:int32` THEN
    S2N_TFMW_SUBSTACK_TAC 496 352 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TFMW_HE_TH)
     ([`word_add keys (word 160):int64`; `alg:int32`; `fk:int64`; blob;
       `fv:int64`; `fdata:int64`; `fsize:int32`; `fb:byte list`; buf;
       `word_zx(kz:byte):int32`; `(H:num->byte list->byte list) halg bs`;
       `vdata:int64`; `vsize:int32`; `fips:byte`; `ictx:int64`;
       `ikctx:int64`; `octx:int64`; `okctx:int64`; `mds:num->int64`;
       `H:num->byte list->byte list`; `HL:num->num`;
       `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
       `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
       `mmf:int64`] @ aws) k THEN
    S2N_TFMW_DROP_TAC `word_sub (stackpointer:int64) (word sk),sk + 352` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tls_hkdf_extract]) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_init", bi_tac;
    layout "s2n_hash_digest", hd_tac;
    layout "s2n_hkdf_extract", he_tac]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frames of the contexts composed.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let s = S2N_TFMW_POST_STATE w in
    let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
    let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                 lhand(concl th) = ka) asl))) in
    let evp = try Some(snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;_;_]) -> a = `m:num`
      | _ -> false) asl)) with Failure _ -> None in
    let ltac =
      match evp with
        None -> ASM_REWRITE_TAC[S2N_HMAC_FRAME_REFL]
      | Some th ->
          let m1 = rand(concl th) in
          if m1 = v then
            MP_TAC(SPECL [`mdr:num->int64->num->byte list->bool`;
                          `ko:num->K`; `m:num`; m1; `ctx:int64`;
                          `ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`] S2N_TFMW_FRAME_HASH) THEN
            ASM_REWRITE_TAC[] THEN SIMP_TAC[]
          else
            MP_TAC(SPECL [`mdr:num->int64->num->byte list->bool`;
                          `ko:num->K`; `m:num`; m1; v; `ctx:int64`;
                          `ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`] S2N_TFMW_FRAME_BOTH) THEN
            ASM_REWRITE_TAC[] THEN SIMP_TAC[] in
    EXISTS_TAC v THEN
    REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2; LENGTH] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN ltac);;

let S2N_TFMW_FRAME2_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TFMW_SUBSUMED2_TAC;;

let S2N_TFMW_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_TFMW_NEQ_M1_0] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TFMW_FRAME2_TAC;
         CONV_TAC WORD_RULE;
         S2N_TFMW_KA_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The setup and the preparation of a path.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TFMW_EXPAND0_TAC =
  let defs = [s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] in
  let names = ["s2n_hmac_ctxs_gcc13_O2"; "s2n_hash_state_gcc13_O2"] in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV
            NORMALIZE_RELATIVE_ADDRESS_CONV) (REWRITE_RULE defs th)))
    | _ -> NO_TAC));;

let S2N_TFMW_PREP_TAC =
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 496):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_TFMW_STACK_TAC 496 352 THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `496`; mk_small_numeral k]
      S2N_TFMW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) [424; 448] THEN
  MP_TAC(SPECL [`keys:int64`; `592`; `160`] S2N_TFMW_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  DISCH_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_TFMW_EXPAND0_TAC THEN
  FIRST_ASSUM(fun hth ->
    if concl hth = `~(halg = 0)` then
      TRY(FIRST_X_ASSUM(fun th ->
        if is_cond(concl th) then
          MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[hth] th))
        else NO_TAC))
    else NO_TAC) THEN
  TRY(FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Comb(Const("COND",_),_),_),_) ->
        ASSUME_TAC(MATCH_MP S2N_TFMW_CTX0 th)
    | _ -> NO_TAC)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC;;

let S2N_TFMW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`keys:int64`; `fk:int64`; `st:int64`; `fv:int64`; `alg:int32`;
    `kz:byte`; `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `fdata:int64`; `fsize:int32`; `fb:byte list`; `ctx:int64`;
    `halg:num`; `ready:bool`; `bs:byte list`; `vdata:int64`;
    `vsize:int32`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 496 THEN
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
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
   (S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    let run =
      S2N_TFMW_PREP_TAC THEN S2N_TFMW_RUN_TAC THEN
      S2N_PC_TAC[S2N_TFMW_HI48; S2N_TFMW_ZX8] THEN S2N_TFMW_RUN_TAC THEN
      S2N_TFMW_END_TAC in
    S2N_TFMW_SETUP_TAC THEN
    ASM_CASES_TAC `48 < val(kz:byte)` THEN ASM_REWRITE_TAC[] THENL
     [run; ALL_TAC] THEN
    ASM_CASES_TAC `ready:bool` THEN ASM_REWRITE_TAC[] THEN run);;
