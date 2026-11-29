(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_free_spec.ml: the return for a NULL      *)
(* state, and otherwise the four calls of s2n_hash_free (with the theorem of *)
(* s2n_hash_free_spec.ml for the stack pointer of the calls, REBASE), for    *)
(* hash states whose implementation, s2n_evp_hash in the image, is not NULL  *)
(* (PC_NZ), with the initial relation of each context carried over the       *)
(* frames of the calls before it (TRANSFER_TAC), and the four frames as one  *)
(* (FRAME4). The stack is handled as in s2n_hash_reset_proof.ml (the helpers *)
(* are copies of those there).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_free"; "s2n_hash_free"; "s2n_evp_hash_free"; "plt_tls_get_addr";
    "plt_EVP_MD_CTX_free"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_FREE_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_FREE_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_FREE_CONTAINED_TAC");;

let S2N_HMAC_FREE_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_FREE_CONTAINED_TAC in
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

let S2N_HMAC_FREE_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_FREE_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_FREE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_FREE_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_FREE_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_FREE_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_FREE_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_FREE_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_FREE_FLIP (MATCH_MP S2N_HMAC_FREE_SUBREGION
                         (CONJ (S2N_HMAC_FREE_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HMAC_FREE_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_FREE_STACK_BOUND = prove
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

let S2N_HMAC_FREE_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_FREE_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_FREE_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096 (as in                         *)
(* s2n_hash_reset_proof.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_PC_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 4096 (word pc:int64)`,
    mk_neg(mk_eq(mk_comb(`word:num->int64`,
                         mk_binop `(+):num->num->num` `pc:num` kt),
                 `word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`word pc:int64`,mk_comb(`word:num->int64`,n)))
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[WORD_ADD] THEN
      DISCH_THEN(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 4096:int64->bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Relations of contexts carried over the frames of calls on other contexts  *)
(* (for each evp_md_ctx_frame mdr ko m p m' and mdr m q a bs with q          *)
(* different from p, mdr m' q a bs, until nothing new follows), and the      *)
(* frames of four calls as one.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_TRANSFER_TAC =
  let flip th = GEN_REWRITE_RULE RAND_CONV [EQ_SYM_EQ] th in
  let pass (asl,w) =
    let ths = map snd asl in
    let frames = filter (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let rels = filter (fun th -> match strip_comb(concl th) with
        (Var("mdr",_),[_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let find_neq q p =
      try find (fun th -> dest_eq(dest_neg(concl th)) = (q,p)) neqs
      with Failure _ ->
        flip(find (fun th -> dest_eq(dest_neg(concl th)) = (p,q)) neqs) in
    let news = List.concat (map (fun fr ->
      let _,args = strip_comb(concl fr) in
      let m0 = el 2 args and p = el 3 args in
      mapfilter (fun rel ->
        let _,rargs = strip_comb(concl rel) in
        if hd rargs <> m0 then fail() else
        let q = el 1 rargs in
        let nth = find_neq q p in
        let th = MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ nth rel)) in
        if exists (fun t -> concl t = concl th) ths then fail() else th)
       rels) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

let S2N_HMAC_FREE_FRAME4 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 m3 m4
    c1 c2 c3 c4.
     evp_md_ctx_frame mdr ko m c1 m1 /\ evp_md_ctx_frame mdr ko m1 c2 m2 /\
     evp_md_ctx_frame mdr ko m2 c3 m3 /\ evp_md_ctx_frame mdr ko m3 c4 m4
     ==> s2n_hmac_frame mdr ko m [c1; c2; c3; c4] m4`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

let S2N_HMAC_FREE_FRAME_POST_TAC =
  W(fun (asl,w) ->
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,(p,b))
      | _ -> fail()) asl in
    let rec chain m =
      try let (p,b) = assoc m frs in (p,b)::chain b with Failure _ -> [] in
    let ms = map snd (chain `m:num`) in
    MATCH_MP_TAC S2N_HMAC_FREE_FRAME4 THEN
    MAP_EVERY EXISTS_TAC (butlast ms) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the postcondition and the frame.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_FREE_FRAME_TAC;
         CONV_TAC WORD_RULE;
         REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM;
                     UNWIND_THM1; UNWIND_THM2] THEN
         CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
         ASM_REWRITE_TAC[] THEN S2N_HMAC_FREE_FRAME_POST_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_FREE_GCC13_O2_EXEC in
  let hf = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_FREE_REBASE 64
      (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  (* The context of the hash state at the offset of X0 *)
  let ctxs = [16,`ictx:int64`; 72,`ikctx:int64`; 128,`octx:int64`;
              184,`okctx:int64`] in
  let hf_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let x0 = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                 lhand(concl th) = mk_comb(`read X0:armstate->int64`,s))
                 asl))) in
      let off = dest_small_numeral(rand(rand x0)) in
      S2N_HMAC_FREE_TRANSFER_TAC THEN
      hf [`read X0 s`; `word(pc + data_s2n_evp_hash):int64`;
          assoc off ctxs; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
          `read X30 s`; `stackpointer:int64`; `tga:int64`; `fcf:int64`;
          `sk:num`; `ka:int64`; `kl:num`;
          `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) in
  let run = S2N_RUN_TAC (ex, [layout "s2n_hash_free", hf_tac]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HMAC_FREE_STACK_TAC 96 64 THEN S2N_HMAC_FREE_SUBSTACK_TAC 96 64 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `fcf:int64`; `sk:num`; `ka:int64`;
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
  (* A NULL state: the result 0 at once *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_HMAC_FREE_END_TAC;
    ALL_TAC] THEN
  (* The four hash states, which are not NULL, with their implementation *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(S2N_HMAC_FREE_PC_NZ 1017680) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_FREE_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 72; 128; 184] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  prep THEN run THEN S2N_HMAC_FREE_END_TAC);;
