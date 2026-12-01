(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_reset_spec.ml: the call of               *)
(* s2n_hmac_state_validate (with the theorem of its spec file), whose error  *)
(* path ends the function for a NULL state; then, with the representation of *)
(* the state expanded at the start, the load of hash_block_size (64 or 128), *)
(* the calls of s2n_hash_copy (REBASE: its stack region is at the bottom of  *)
(* the region of the statement) and of                                       *)
(* s2n_hash_get_currently_in_hash_total (specialized to the ready flag 1),   *)
(* and the remainder by UDIV and MSUB (REM). The paths are simulated         *)
(* separately for the algorithm 0 (substituted) and the others, so that the  *)
(* conditional relations of the hash states reduce (ALG_CASES_TAC); at the   *)
(* end the relations of the other contexts are carried over the frame of     *)
(* s2n_hash_copy (TRANSFER_TAC) and the readiness r of outer is split on.    *)
(* The stack is handled as in s2n_hash_reset_proof.ml (the helpers are       *)
(* copies of those there).                                                   *)
(*                                                                           *)
(* On the failure of the copy the hash states still have their               *)
(* implementations and contexts (FAIL_TAC), by the statement of              *)
(* s2n_hash_copy of the spec file (S2N_HMAC_RESET_HASH_COPY_GCC13_O2),       *)
(* proved here as the theorem of s2n_hash_copy_proof.ml is (the helpers HC_  *)
(* are copies of those there).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_RESET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_reset"; "s2n_hmac_state_validate"; "s2n_hash_state_validate";
    "s2n_hash_copy"; "s2n_evp_hash_copy";
    "s2n_hash_get_currently_in_hash_total"; "plt_tls_get_addr";
    "plt_EVP_MD_CTX_copy_ex"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_RESET_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_RESET_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_RESET_CONTAINED_TAC");;

let S2N_HMAC_RESET_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_RESET_CONTAINED_TAC in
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

let S2N_HMAC_RESET_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_RESET_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_RESET_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_RESET_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_RESET_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_RESET_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_RESET_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_RESET_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_RESET_FLIP (MATCH_MP S2N_HMAC_RESET_SUBREGION
                         (CONJ (S2N_HMAC_RESET_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HMAC_RESET_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_RESET_STACK_BOUND = prove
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

let S2N_HMAC_RESET_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_RESET_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_RESET_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses that are not NULL: inside a region that does not contain the    *)
(* address 0, and stack addresses that are not multiples of 16.              *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HMAC_RESET_SP_NZ = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(16 divides k)
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`16`; `sp:int64`; `word k:int64`]
    (CONJUNCT1 ALIGNED_WORD_ADD_EQ)) THEN
  ASM_REWRITE_TAC[ALIGNED_WORD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV));;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: the remainder that UDIV and MSUB compute, the block sizes,    *)
(* the value of hash_block_size as the code tests it, the length of the      *)
(* inner pad, and the new currently_in_hash_block.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_REM = prove
 (`!x y:N word. iword(ival x - ival(word_udiv x y) * ival y):N word =
                word(val x MOD val y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ] THEN
  MP_TAC(ISPEC `x:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `y:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `word_udiv x y:N word` IVAL_VAL_CONG) THEN
  REWRITE_TAC[VAL_WORD_UDIV] THEN
  MP_TAC(SPECL [`val(x:N word)`; `val(y:N word)`]
    (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

let S2N_HMAC_RESET_BLOCK = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg = 64 \/
         s2n_hmac_block_gcc13_O2 alg = 128`,
  REWRITE_TAC[s2n_hmac_block_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HMAC_RESET_BLOCK_ZX = prove
 (`!alg. val(word_zx(word_zx(word_zx(word(s2n_hmac_block_gcc13_O2 alg)
                                        :int16):int32):int64):int32) =
         s2n_hmac_block_gcc13_O2 alg /\
         ~(s2n_hmac_block_gcc13_O2 alg = 0)`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_RESET_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_RESET_LENGTH_IPAD = prove
 (`!H alg key. LENGTH(s2n_hmac_ipad_gcc13_O2 H alg key) =
               LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                                   (s2n_hmac_block_gcc13_O2 alg) key)`,
  REWRITE_TAC[s2n_hmac_ipad_gcc13_O2; LENGTH_MAP]);;

let S2N_HMAC_RESET_CIHB = prove
 (`!B. (B = 64 \/ B = 128)
       ==> word_zx(iword(ival(word B:int64) -
                         ival(word_udiv (word B:int64)
                               (word_zx(word_zx(word B:int16):int32):int64)) *
                         ival(word_zx(word_zx(word B:int16):int32):int64))
                   :int64):int32 = word(0 MOD B)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HMAC_RESET_REM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC WORD_REDUCE_CONV));;

let S2N_HMAC_RESET_IS_KEYLEN th =
  is_eq(concl th) &&
  (match lhand(concl th) with
     Comb(Const("LENGTH",_),
          Comb(Comb(Comb(Const("tls_hmac_key",_),_),_),_)) -> true
   | _ -> false);;

let S2N_HMAC_RESET_BYTE1 = prove
 (`~(word 1:byte = word 0)`,
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* A theorem with some of its variables instantiated (insts) and rewritten   *)
(* with ths, quantified over the others in their order.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_SPEC_RULE insts ths th =
  let vs = fst(strip_forall(concl th)) in
  let ivs = map snd insts in
  let th1 = INST insts (SPEC_ALL th) in
  GENL (subtract vs ivs) (REWRITE_RULE ths th1);;

(* ------------------------------------------------------------------------- *)
(* Case splits on the algorithm (0 substituted, or not 0) and on a boolean,  *)
(* with the assumptions rewritten and split, and the relations of contexts   *)
(* carried over the frames of calls on other contexts (TRANSFER_TAC: for     *)
(* each evp_md_ctx_frame mdr ko m p m' and mdr m q a bs with q different     *)
(* from p, mdr m' q a bs, until nothing new follows).                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_SPLIT_TAC =
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

let S2N_HMAC_RESET_ALG_CASES_TAC =
  ASM_CASES_TAC `alg = 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `alg = 0`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]);
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th)] THEN
  S2N_HMAC_RESET_SPLIT_TAC;;

let S2N_HMAC_RESET_BOOL_CASES_TAC v =
  ASM_CASES_TAC v THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                        ASSUME_TAC th) THEN
  S2N_HMAC_RESET_SPLIT_TAC;;

let S2N_HMAC_RESET_TRANSFER_TAC =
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

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, an error result, or the success case of the *)
(* postcondition with the representation expanded (POST_TAC).                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_POST_TAC =
  REWRITE_TAC[UNWIND_THM1] THEN CONJ_TAC THENL
   [S2N_HMAC_RESET_BOOL_CASES_TAC `r:bool` THEN
    S2N_HMAC_RESET_TRANSFER_TAC THEN
    REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
                s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2;
                APPEND_NIL; LENGTH] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [(EXISTS_TAC `T` THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (EXISTS_TAC `F` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
       ALL_TAC]) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC
        [REWRITE_RULE[GSYM S2N_HMAC_RESET_LENGTH_IPAD] th]) o
      check S2N_HMAC_RESET_IS_KEYLEN) THEN
    MATCH_MP_TAC S2N_HMAC_RESET_CIHB THEN
    REWRITE_TAC[S2N_HMAC_RESET_BLOCK];
    MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC `ictx:int64` THEN
    ASM_REWRITE_TAC[MEM]];;

(* The failure of the copy: the contexts of the hash states are still        *)
(* contexts (the copy keeps the implementation of inner)                     *)

let S2N_HMAC_RESET_FAIL_TAC =
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
  S2N_HMAC_RESET_TRANSFER_TAC THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC `ictx:int64` THEN
  ASM_REWRITE_TAC[MEM];;

let S2N_HMAC_RESET_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_RESET_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         S2N_HMAC_RESET_POST_TAC THEN NO_TAC;
         DISJ1_TAC THEN S2N_HMAC_RESET_POST_TAC THEN NO_TAC;
         DISJ2_TAC THEN S2N_HMAC_RESET_FAIL_TAC THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_HMAC_RESET_HASH_COPY_GCC13_O2, as that of the theorem of *)
(* s2n_hash_copy_proof.ml (the helpers HC_ are copies of those there): on    *)
(* the path of a failed copy the code stores nothing into to.                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_HC_ZX8 = prove
 (`(!b:byte. word_zx(word_zx b:int32):byte = b) /\
   (!b:byte. word_zx(word_zx b:int64):byte = b) /\
   (!b:byte. word_zx(word_zx(word_zx b:int32):int64):byte = b)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_HMAC_RESET_HC_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID;
                  S2N_HMAC_RESET_HC_ZX8] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_RESET_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64;
                         S2N_HMAC_RESET_HC_ZX8; COND_ID] THEN
         CONV_TAC NUM_REDUCE_CONV THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_HMAC_RESET_HC_PC_NZ k =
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

let S2N_HMAC_RESET_HC_SLOT_TAC n k v =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let tm = subst [s,`s:armstate`; mk_small_numeral k,`k:num`;
                  mk_small_numeral v,`v:num`]
   `read (memory :> bytes64
          (word_add (word (pc + data_s2n_evp_hash)) (word k))) s =
    word(pc + v):int64` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_HMAC_RESET_HC_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HMAC_RESET_HC_RELS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_rel th =
      match strip_comb(concl th) with
        (Var("mdr",_),[m;p;_;_]) -> m = `m:num` && p = `fctx:int64`
      | _ -> false in
    let rels = filter is_rel ths
    and foralls = filter (is_forall o concl) ths
    and frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),_) -> true
      | _ -> false) ths in
    let ne = GSYM(ASSUME `~(tctx:int64 = fctx)`) in
    let pairs l1 l2 = allpairs (fun a b -> (a,b)) l1 l2 in
    let copied = mapfilter (fun (cp,r) -> MATCH_MP cp r) (pairs foralls rels)
    and kept = mapfilter (fun (fr,r) ->
      MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ ne r)))
      (pairs frames rels) in
    if kept = [] then FAIL_TAC "S2N_HMAC_RESET_HC_RELS_TAC"
    else MAP_EVERY ASSUME_TAC (copied @ kept));;

let S2N_HMAC_RESET_HASH_COPY_GCC13_O2 = prove
 (S2N_HMAC_RESET_HASH_COPY_GCC13_O2_STMT,
  let ex = S2N_HMAC_RESET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let evp = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_RESET_REBASE 16
      S2N_EVP_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`to:int64`; `from:int64`; `alg:num`; `tctx:int64`; `fctx:int64`;
    `m:num`; `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
    `cpf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HMAC_RESET_STACK_TAC 48 16 THEN S2N_HMAC_RESET_SUBSTACK_TAC 48 16 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC[VAL_EQ_0] in
  let result_tac =
    ARM_STEPS_TAC ex (14--26) THEN S2N_HMAC_RESET_HC_END_TAC in
  let failed_tac =
    ARM_STEPS_TAC ex (14--19) THEN S2N_HMAC_RESET_HC_END_TAC in
  MAP_EVERY X_GEN_TAC
   [`to:int64`; `from:int64`; `ti:int64`; `tctx:int64`; `fctx:int64`;
    `alg:num`; `ready:bool`; `bs:byte list`; `mds:num->int64`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; s2n_hash_state_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* NULL states *)
  ASM_CASES_TAC `to:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_HMAC_RESET_HC_END_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `from:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN
    ARM_STEPS_TAC ex (4--6) THEN S2N_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex [7] THEN S2N_ERROR_REPORT_TAC (ex,cs) 8 THEN
    ARM_STEPS_TAC ex (36--39) THEN S2N_HMAC_RESET_HC_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(to:int64 = word 0) /\ ~(from:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(S2N_HMAC_RESET_HC_PC_NZ 1017680) THEN
  MP_TAC(S2N_HMAC_RESET_HC_PC_NZ 203728) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  (* The copy function from the table of the implementation of from *)
  prep THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HMAC_RESET_HC_LIVE o
    check (is_cond o concl)) THEN
  ARM_STEPS_TAC ex (4--6) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (7--8) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  S2N_HMAC_RESET_HC_SLOT_TAC 8 32 203728 THEN
  ARM_STEPS_TAC ex (9--10) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (11--12) THEN
  ASM_CASES_TAC `alg = 0` THENL
   [evp 13 THEN result_tac;
    ASM_CASES_TAC `ready:bool` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    (evp 13 THENL
      [S2N_HMAC_RESET_HC_RELS_TAC THEN result_tac;
       S2N_HMAC_RESET_HC_RELS_TAC THEN failed_tac])]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_RESET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and hc = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_RESET_REBASE 48
      (REWRITE_RULE[s2n_hash_state_gcc13_O2]
        S2N_HMAC_RESET_HASH_COPY_GCC13_O2))
  and gc = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_RESET_SPEC_RULE [`word 1:byte`,`rdy:byte`]
      [S2N_HMAC_RESET_BYTE1]
      S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  in
  (* The simulation, for the algorithm algt (alg or 0) *)
  let run algt = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_state_validate",
     (fun k -> sv [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k);
     layout "s2n_hash_copy",
     (fun k -> hc [`read X0 s`; `read X1 s`;
                   `word(pc + data_s2n_evp_hash):int64`; `ictx:int64`;
                   `ikctx:int64`; algt; `T`;
                   list_mk_comb(`s2n_hmac_ipad_gcc13_O2`,
                     [`H:num->byte list->byte list`; algt; `key:byte list`]);
                   `mds:num->int64`; `read (memory :> bytes(ka,kl)) s`;
                   `pc:num`; `read X30 s`; `stackpointer:int64`;
                   `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`;
                   `kl:num`; `mdr:num->int64->num->byte list->bool`;
                   `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k);
     layout "s2n_hash_get_currently_in_hash_total",
     (fun k -> gc [`read X0 s`; `read X1 s`;
                   `read (memory :> bytes64(word_add st (word 32))) s`;
                   `pc:num`; `read X30 s`; `read SP s`;
                   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k)]) in
  let path algt =
    run algt THEN S2N_PC_TAC[S2N_HMAC_RESET_BLOCK_ZX] THEN run algt THEN
    S2N_HMAC_RESET_END_TAC in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HMAC_RESET_STACK_TAC 112 48 THEN
    S2N_HMAC_RESET_SUBSTACK_TAC 112 48 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `alg:num`; `key:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`;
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
  (* A NULL state: the error of s2n_hmac_state_validate *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run `alg:num` THEN
    S2N_HMAC_RESET_END_TAC;
    ALL_TAC] THEN
  (* The hash states are not NULL; the representation expanded *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_RESET_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 72] THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2] THEN
  prep THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
                 REWRITE_RULE[LENGTH]) THEN
  (* The output of s2n_hash_get_currently_in_hash_total is not NULL *)
  MP_TAC(SPECL [`stackpointer:int64`; `104`] S2N_HMAC_RESET_SP_NZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_TAC] THEN
  S2N_HMAC_RESET_ALG_CASES_TAC THENL [path `0`; path `alg:num`]);;
