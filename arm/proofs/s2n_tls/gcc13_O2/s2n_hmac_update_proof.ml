(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_update_spec.ml: the call of              *)
(* s2n_hmac_state_validate, whose error path ends the function for a NULL    *)
(* state; then, with the representation of the state expanded at the start   *)
(* (with the relations of its hash states as implications, HASH_STATE_ALT,   *)
(* so that the algorithm 0 needs no separate path), the load of              *)
(* hash_block_size (64 or 128), the error report for a size above 17535, the *)
(* remainder of size + 2^32 - 17536 by UDIV and MSUB (W1), the call of       *)
(* s2n_add_overflow, which cannot overflow (NOOVF), the new                  *)
(* currently_in_hash_block (CIHB), and the tail call of s2n_hash_update      *)
(* (REBASE2: its stack region is a window 16 bytes above the bottom of the   *)
(* region of the statement), split just before it into the cases of its      *)
(* postcondition (size 0, NULL data, an overflow of the number of bytes      *)
(* absorbed). At the end the relations of the other contexts are carried     *)
(* over the frame of s2n_hash_update (TRANSFER_TAC). The stack is handled as *)
(* in s2n_hash_reset_proof.ml (the helpers are copies of those there).       *)
(*                                                                           *)
(* On a failure the hash states still have their implementations and         *)
(* contexts (FAIL_TAC).                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_UPDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_update"; "s2n_hmac_state_validate"; "s2n_hash_state_validate";
    "s2n_add_overflow"; "s2n_hash_update"; "s2n_evp_hash_update";
    "plt_tls_get_addr"; "plt_EVP_MD_CTX_md"; "plt_EVP_DigestUpdate"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_UPDATE_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_UPDATE_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_UPDATE_CONTAINED_TAC");;

let S2N_HMAC_UPDATE_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_UPDATE_CONTAINED_TAC in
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

let S2N_HMAC_UPDATE_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_UPDATE_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_UPDATE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_UPDATE_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_UPDATE_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_UPDATE_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_UPDATE_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_UPDATE_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_UPDATE_FLIP (MATCH_MP S2N_HMAC_UPDATE_SUBREGION
                         (CONJ (S2N_HMAC_UPDATE_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HMAC_UPDATE_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_UPDATE_STACK_BOUND = prove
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

let S2N_HMAC_UPDATE_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_UPDATE_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_UPDATE_STACK_ABOVE) THEN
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

let S2N_HMAC_UPDATE_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HMAC_UPDATE_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HMAC_UPDATE_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_HMAC_UPDATE_GWINDOW = prove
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

let S2N_HMAC_UPDATE_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HMAC_UPDATE_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HMAC_UPDATE_FLIP (MATCH_MP th (S2N_HMAC_UPDATE_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_HMAC_UPDATE_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_HMAC_UPDATE_STACK_ABOVE) THEN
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

let S2N_HMAC_UPDATE_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The representation of a hash state with its relations as implications     *)
(* instead of a conditional, which the rewriting of the simulation keeps     *)
(* intact for a symbolic algorithm.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_HASH_STATE_ALT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
     read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
     read (memory :> bytes32(word_add st (word 8))) s = word alg /\
     read (memory :> bytes8(word_add st (word 12))) s =
     (if ready then word 1 else word 0) /\
     read (memory :> bytes64(word_add st (word 16))) s = word(LENGTH bs) /\
     read (memory :> bytes64(word_add st (word 32))) s = ctx /\
     alg <= 8 /\ LENGTH bs < 2 EXP 64 /\ ~(ctx = word 0) /\
     mdr m ctx 0 [] /\
     (ready /\ ~(alg = 0) ==> mdr m ctx alg bs /\ ~(mds alg = word 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: the remainder that UDIV and MSUB compute, the block sizes and *)
(* hash_block_size as the code tests it, the remainder of the size (W1),     *)
(* the sum that s2n_add_overflow computes (NOOVF), the new                   *)
(* currently_in_hash_block (CIHB), the condition HI of a CMP with a          *)
(* constant, and the length of the inner pad.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_REM = prove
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

let S2N_HMAC_UPDATE_BLOCK = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg = 64 \/
         s2n_hmac_block_gcc13_O2 alg = 128`,
  REWRITE_TAC[s2n_hmac_block_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HMAC_UPDATE_BLOCK_ZX = prove
 (`!alg. val(word_zx(word_zx(word_zx(word(s2n_hmac_block_gcc13_O2 alg)
                                        :int16):int32):int64):int32) =
         s2n_hmac_block_gcc13_O2 alg /\
         ~(s2n_hmac_block_gcc13_O2 alg = 0)`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_UPDATE_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_UPDATE_W1 = prove
 (`!y:int32 B. val y <= 17535 /\ (B = 64 \/ B = 128)
     ==> iword(ival(word_add y (word 4294949760)) -
               ival(word_udiv (word_add y (word 4294949760))
                              (word_zx(word B:int16):int32)) *
               ival(word_zx(word B:int16):int32)):int32 =
         word(val y MOD B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[S2N_HMAC_UPDATE_REM] THEN AP_TERM_TAC THEN
  (SUBGOAL_THEN `val(word_add y (word 4294949760):int32) =
                 val y + 4294949760` SUBST1_TAC THENL
    [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
     CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     ALL_TAC]) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL]);;

let S2N_HMAC_UPDATE_NOOVF = prove
 (`!a b B. (B = 64 \/ B = 128)
           ==> ~(2 EXP 32 <= val(word(a MOD B):int32) +
                             val(word(b MOD B):int32))`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(SPECL [`a:num`; `64`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`b:num`; `64`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`a:num`; `128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`b:num`; `128`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 64 ==> x < 4294967296`;
               ARITH_RULE `x < 128 ==> x < 4294967296`] THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_UPDATE_CIHB = prove
 (`!L n B. (B = 64 \/ B = 128)
     ==> iword(ival(word_add (word(L MOD B)) (word(n MOD B)):int32) -
               ival(word_udiv (word_add (word(L MOD B)) (word(n MOD B)))
                              (word_zx(word B:int16):int32)) *
               ival(word_zx(word B:int16):int32)):int32 =
         word((L + n) MOD B)`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[S2N_HMAC_UPDATE_REM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  MP_TAC(SPECL [`L:num`; `64`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`n:num`; `64`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`L:num`; `128`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`n:num`; `128`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `x < 64 ==> x < 4294967296`;
               ARITH_RULE `x < 128 ==> x < 4294967296`;
               ARITH_RULE `x < 64 /\ y < 64 ==> x + y < 4294967296`;
               ARITH_RULE `x < 128 /\ y < 128 ==> x + y < 4294967296`] THEN
  REWRITE_TAC[MOD_ADD_MOD]);;

let S2N_HMAC_UPDATE_HI k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
     S2N_WORD_HI_LEMMA));;

let S2N_HMAC_UPDATE_LENGTH_IPAD = prove
 (`!H alg key. LENGTH(s2n_hmac_ipad_gcc13_O2 H alg key) =
               LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                                   (s2n_hmac_block_gcc13_O2 alg) key)`,
  REWRITE_TAC[s2n_hmac_ipad_gcc13_O2; LENGTH_MAP]);;

let S2N_HMAC_UPDATE_IS_KEYLEN th =
  is_eq(concl th) &&
  (match lhand(concl th) with
     Comb(Const("LENGTH",_),
          Comb(Comb(Comb(Const("tls_hmac_key",_),_),_),_)) -> true
   | _ -> false);;

(* ------------------------------------------------------------------------- *)
(* Relations of contexts carried over the frames of calls on other contexts  *)
(* (for each evp_md_ctx_frame mdr ko m p m', from mdr m q a bs, or an        *)
(* implication with it, for a q different from p, the same in m').           *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_IMP_TRANSFER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q a bs
    (P:bool) R.
     evp_md_ctx_frame mdr ko m p m' /\ ~(q = p) /\
     (P ==> mdr m q a bs /\ R)
     ==> (P ==> mdr m' q a bs /\ R)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_HMAC_UPDATE_TRANSFER_TAC =
  let flip th = GEN_REWRITE_RULE RAND_CONV [EQ_SYM_EQ] th in
  let mdr_atom t = match strip_comb t with
      (Var("mdr",_),[m;q;_;_]) -> Some(m,q) | _ -> None in
  let pass (asl,w) =
    let ths = map snd asl in
    let frames = filter (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let find_neq q p =
      try find (fun th -> dest_eq(dest_neg(concl th)) = (q,p)) neqs
      with Failure _ ->
        flip(find (fun th -> dest_eq(dest_neg(concl th)) = (p,q)) neqs) in
    let news = List.concat (map (fun fr ->
      let _,args = strip_comb(concl fr) in
      let m0 = el 2 args and p = el 3 args in
      mapfilter (fun th ->
        let c = concl th in
        match mdr_atom c with
          Some(m,q) when m = m0 ->
            let nth = find_neq q p in
            let th' =
              MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ nth th)) in
            if exists (fun t -> concl t = concl th') ths then fail()
            else th'
        | _ ->
          if is_imp c && is_conj(rand c) then
            (match mdr_atom(lhand(rand c)) with
               Some(m,q) when m = m0 ->
                 let nth = find_neq q p in
                 let th' = MATCH_MP S2N_HMAC_UPDATE_IMP_TRANSFER
                             (CONJ fr (CONJ nth th)) in
                 if exists (fun t -> concl t = concl th') ths then fail()
                 else th'
             | _ -> fail())
          else fail()) ths) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the case fact about the overflow of the number of      *)
(* bytes absorbed in the form of the statement (OVF_TAC), the new            *)
(* currently_in_hash_block (CIHB_TAC), and the frame, an error result or the *)
(* success case of the postcondition (POST_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_OVF_TAC =
  let is_ovf t =
    let t' = if is_neg t then dest_neg t else t in
    is_binary "<=" t' && lhand t' = `2 EXP 64` &&
    (match rand t' with
       Comb(Comb(Const("+",_),
                 Comb(Const("LENGTH",_),Comb(Comb(Const("APPEND",_),_),_))),
            _) -> true
     | _ -> false) in
  FIRST_ASSUM((fun kl ->
    ASSUM_LIST(fun ths ->
      MAP_EVERY (fun th -> if is_ovf(concl th) then
        ASSUME_TAC(REWRITE_RULE[GSYM ADD_ASSOC]
          (REWRITE_RULE[LENGTH_APPEND; S2N_HMAC_UPDATE_LENGTH_IPAD; kl] th))
        else ALL_TAC) ths)) o check S2N_HMAC_UPDATE_IS_KEYLEN);;

let S2N_HMAC_UPDATE_CIHB_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) &&
       (match lhand(concl th) with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
               Comb(Const("bytes32",_),a))),_) ->
            a = `word_add (st:int64) (word 8)`
        | _ -> false)
    then ASSUME_TAC(SIMP_RULE[S2N_HMAC_UPDATE_CIHB; S2N_HMAC_UPDATE_BLOCK] th)
    else NO_TAC);;

let S2N_HMAC_UPDATE_POST_TAC =
  REWRITE_TAC[UNWIND_THM1] THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; S2N_HMAC_UPDATE_HASH_STATE_ALT;
              APPEND_ASSOC; LENGTH_APPEND; LENGTH; GSYM ADD_ASSOC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC `ictx:int64` THEN
         ASM_REWRITE_TAC[MEM] THEN NO_TAC;
         EXISTS_TAC `r:bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         AP_TERM_TAC THEN ARITH_TAC;
         ALL_TAC];;

(* A failure: the contexts of the hash states are still contexts, with only *)
(* the context of inner changed                                              *)

let S2N_HMAC_UPDATE_FAIL_TAC =
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[S2N_HMAC_FRAME_REFL] THEN
  MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC `ictx:int64` THEN
  ASM_REWRITE_TAC[MEM];;

let S2N_HMAC_UPDATE_END_TAC =
  TRY S2N_HMAC_UPDATE_OVF_TAC THEN S2N_HMAC_UPDATE_TRANSFER_TAC THEN
  TRY S2N_HMAC_UPDATE_CIHB_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH; GSYM ADD_ASSOC]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_UPDATE_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         S2N_HMAC_UPDATE_POST_TAC THEN NO_TAC;
         DISJ1_TAC THEN S2N_HMAC_UPDATE_POST_TAC THEN NO_TAC;
         S2N_HMAC_UPDATE_FAIL_TAC THEN NO_TAC;
         DISJ2_TAC THEN S2N_HMAC_UPDATE_FAIL_TAC THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_UPDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and ao = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and hu = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HMAC_UPDATE_REBASE2 16 80
      (REWRITE_RULE[S2N_HMAC_UPDATE_HASH_STATE_ALT]
        S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  (* s2n_add_overflow with the current currently_in_hash_block and the    *)
  (* remainder of the size, which cannot overflow                          *)
  let ao_tac k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let sub t = subst [s,`s:armstate`] t in
    SUBGOAL_THEN (sub `read W0 s = word(LENGTH (msg:byte list) MOD
                                        s2n_hmac_block_gcc13_O2 alg):int32`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC] THEN
    SUBGOAL_THEN (sub `read W1 s = word(val(word_zx (x2:int64):int32) MOD
                                        s2n_hmac_block_gcc13_O2 alg):int32`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
      MATCH_MP_TAC S2N_HMAC_UPDATE_W1 THEN
      ASM_REWRITE_TAC[GSYM NOT_LT; S2N_HMAC_UPDATE_BLOCK];
      ALL_TAC] THEN
    MP_TAC(SPECL [`LENGTH (msg:byte list)`; `val(word_zx (x2:int64):int32)`;
                  `s2n_hmac_block_gcc13_O2 alg`] S2N_HMAC_UPDATE_NOOVF) THEN
    REWRITE_TAC[S2N_HMAC_UPDATE_BLOCK] THEN DISCH_TAC THEN
    ao [`word(LENGTH (msg:byte list) MOD s2n_hmac_block_gcc13_O2 alg):int32`;
        `word(val(word_zx (x2:int64):int32) MOD
              s2n_hmac_block_gcc13_O2 alg):int32`;
        `read X2 s`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  (* The tail call of s2n_hash_update, for the cases of its postcondition *)
  let hu_call sizet k =
    hu [`read X0 s`; `read X1 s`; sizet; `d:byte list`; `ictx:int64`;
        `alg:num`; `T`; `APPEND (s2n_hmac_ipad_gcc13_O2 H alg key) msg`;
        `mds:num->int64`; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
        `read X30 s`; `stackpointer:int64`; `tga:int64`; `mdf:int64`;
        `duf:int64`; `sk:num`; `ka:int64`; `kl:num`;
        `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k in
  let hu_tac k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let sub t = subst [s,`s:armstate`] t in
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    SUBGOAL_THEN (sub `read W2 s = word_zx(x2:int64):int32`) ASSUME_TAC
    THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nonoverlapping (word_sub (word_add stackpointer (word 16)) (word sk),
                      sk + 80) (data:int64,val(word_zx(x2:int64):int32))`
     ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `word_zx(x2:int64):int32 = word 0` THENL
     [FIRST_ASSUM(fun eq -> RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN
                            ASSUME_TAC eq) THEN
      SUBGOAL_THEN
       `~(2 EXP 64 <=
          LENGTH(APPEND (s2n_hmac_ipad_gcc13_O2 H alg key) msg) +
          val(word 0:int32))` ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; NOT_LE] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      hu_call `word 0:int32` k;
      ASM_CASES_TAC `data:int64 = word 0` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `data:int64 = word 0`)) THEN
        hu_call `word_zx(x2:int64):int32` k;
        ASM_CASES_TAC
         `2 EXP 64 <=
          LENGTH(APPEND (s2n_hmac_ipad_gcc13_O2 H alg key) msg) +
          val(word_zx(x2:int64):int32)` THEN
        hu_call `word_zx(x2:int64):int32` k]] in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_state_validate",
     (fun k -> sv [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k);
     layout "s2n_add_overflow", ao_tac;
     layout "s2n_hash_update", hu_tac]) in
  let path =
    run THEN S2N_PC_TAC[S2N_HMAC_UPDATE_BLOCK_ZX] THEN run THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_HMAC_UPDATE_HI 17535] THEN run THEN
    S2N_HMAC_UPDATE_END_TAC in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HMAC_UPDATE_STACK_TAC 96 16 THEN
    S2N_HMAC_UPDATE_GWINDOW_TAC 16 80 96 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64` in
  let prep2 =
    prep THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `r:bool` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    RULE_ASSUM_TAC
     (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
      REWRITE_RULE[LENGTH]) THEN
    FIRST_ASSUM(fun th -> try
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] th))
      with Failure _ -> NO_TAC) in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `data:int64`; `size:int32`; `d:byte list`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `alg:num`; `key:byte list`; `msg:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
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
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_HMAC_UPDATE_END_TAC;
    ALL_TAC] THEN
  (* The facts for a state, its fields that are not NULL, and the *)
  (* representation expanded                                         *)
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(st:int64 = word 0)`
    then MP_TAC th THEN ASM_REWRITE_TAC[] THEN STRIP_TAC else NO_TAC)) THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_UPDATE_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [8; 16] THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; S2N_HMAC_UPDATE_HASH_STATE_ALT] THEN
  ASM_CASES_TAC `17535 < val(size:int32)` THEN prep2 THEN path);;
