(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_init_spec.ml. The two loops XORing the   *)
(* first B bytes of xor_pad with 0x36 and then 0x6a are lemmas (LOOP1,       *)
(* LOOP2: ENSURES_WHILE_UP_TAC with the bytes done and the bytes left as the *)
(* invariant), and so is the code from the load of xor_pad_size after        *)
(* xor_pad is zeroed to the first loop (KEY): for a key longer than B bytes  *)
(* its digest in digest_pad (s2n_hash_update and s2n_hash_digest on outer),  *)
(* and the key or the digest copied into xor_pad by                          *)
(* s2n_ensure_memmove_trace, so that the first B bytes of xor_pad are the    *)
(* padded key of tls_hmac_key (PAD), or an exit for a failure of AWS-LC; its *)
(* paths are split on the length of the key and on the algorithm 0 (no       *)
(* digest). The main proof splits on a NULL state, an algorithm above 8, and *)
(* an algorithm without an AWS-LC object. On the main path the tables give   *)
(* the block size and the pad size (TABLES), the checks of the sizes and the *)
(* test for the SSLv3 algorithms are resolved (HI, SSL), the four hash       *)
(* states are set up by s2n_hash_init, and after KEY, the loops and the two  *)
(* calls of s2n_hash_update the state is keyed (s2n_hmac_keyed_gcc13_O2) for *)
(* s2n_hmac_reset. The relations of the other contexts are carried over the  *)
(* frames of the calls (TRANSFER_TAC) and the frames are chained at the end  *)
(* (HFRAME_TAC). The helpers for the stack are copies of those of            *)
(* s2n_hash_reset_proof.ml.                                                  *)
(*                                                                           *)
(* On a failure the hash states still have their implementations and         *)
(* contexts (FAIL_TAC): the error exit of KEY keeps the implementation and   *)
(* the context of outer, and the postcondition of s2n_hmac_reset is expanded *)
(* on its failure too (EXPAND_STATE_TAC).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_init"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_INIT_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_INIT_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_INIT_CONTAINED_TAC");;

let S2N_HMAC_INIT_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_INIT_CONTAINED_TAC in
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

let S2N_HMAC_INIT_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_INIT_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_INIT_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_INIT_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_INIT_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_INIT_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_INIT_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_INIT_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_INIT_FLIP (MATCH_MP S2N_HMAC_INIT_SUBREGION
                         (CONJ (S2N_HMAC_INIT_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HMAC_INIT_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_INIT_STACK_BOUND = prove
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

let S2N_HMAC_INIT_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_INIT_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_INIT_STACK_ABOVE) THEN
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

let S2N_HMAC_INIT_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HMAC_INIT_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HMAC_INIT_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_HMAC_INIT_GWINDOW = prove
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

let S2N_HMAC_INIT_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HMAC_INIT_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HMAC_INIT_FLIP (MATCH_MP th (S2N_HMAC_INIT_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_HMAC_INIT_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_HMAC_INIT_STACK_ABOVE) THEN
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
(* NULL, and a fixed region of l bytes j bytes above the bottom of the stack *)
(* region of sk + k bytes, with the facts about it from those about the      *)
(* region (FIXED_TAC).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HMAC_INIT_OUT_NZ = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0)
                 ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`] S2N_HMAC_INIT_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

let S2N_HMAC_INIT_FIXED = prove
 (`!(sp:int64) sk j l k b n.
     j + l <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,n)
     ==> nonoverlapping (word_add sp (word j),l) (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[prove
     (`word_sub (word_add sp (word j)) (word_sub sp (word sk)):int64 =
       word(sk + j)`,
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`sk + j:num`; `sk + j:num`]
        (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_INIT_FIXED_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HMAC_INIT_FIXED) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HMAC_INIT_FLIP (MATCH_MP th (S2N_HMAC_INIT_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

(* ------------------------------------------------------------------------- *)
(* The representation of a hash state with its relations as implications     *)
(* instead of a conditional, which the rewriting of the simulation keeps     *)
(* intact for a symbolic algorithm.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_HASH_STATE_ALT = prove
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
(* s2n's lengths of the digests, the block sizes B, their zero extensions as *)
(* the code loads them, and the tables of the HMAC algorithms from 0 to 6.   *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_SIZES_LE = prove
 (`!alg. alg <= 6 ==> EL alg s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  REWRITE_TAC[ARITH_RULE `alg <= 6 <=> alg < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_INIT_EL0 = prove
 (`EL 0 s2n_hash_digest_sizes_gcc13_O2 = 0`,
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let S2N_HMAC_INIT_ZX8 = prove
 (`!n. n < 256 ==> word_zx(word n:byte):int32 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 256 ==> n < 4294967296`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN]);;

let S2N_HMAC_INIT_BLOCK = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg = 64 \/
         s2n_hmac_block_gcc13_O2 alg = 128`,
  REWRITE_TAC[s2n_hmac_block_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HMAC_INIT_BLOCK_LE = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg <= 128`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HMAC_INIT_BLOCK_ZX = prove
 (`!alg. val(word_zx(word_zx(word_zx(word(s2n_hmac_block_gcc13_O2 alg)
                                        :int16):int32):int64):int32) =
         s2n_hmac_block_gcc13_O2 alg /\
         val(word_zx(word(s2n_hmac_block_gcc13_O2 alg):int16):int32) =
         s2n_hmac_block_gcc13_O2 alg /\
         word_zx(word(s2n_hmac_block_gcc13_O2 alg):int16):int64 =
         word(s2n_hmac_block_gcc13_O2 alg) /\
         word_zx(word_zx(word(s2n_hmac_block_gcc13_O2 alg):int16):int32)
         :int64 = word(s2n_hmac_block_gcc13_O2 alg) /\
         ~(s2n_hmac_block_gcc13_O2 alg = 0)`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_INIT_SIZES_NZ = prove
 (`!alg. alg <= 6 /\ ~(alg = 0)
         ==> ~(EL alg s2n_hash_digest_sizes_gcc13_O2 = 0)`,
  REWRITE_TAC[IMP_CONJ; ARITH_RULE `alg <= 6 <=> alg < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_INIT_BLOCK_GE = prove
 (`!alg. 64 <= s2n_hmac_block_gcc13_O2 alg`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HMAC_INIT_TABLES = prove
 (`!a. a <= 6
       ==> EL a s2n_hmac_hash_block_sizes_gcc13_O2 =
           s2n_hmac_block_gcc13_O2 a /\
           EL a s2n_hmac_xor_pad_sizes_gcc13_O2 = s2n_hmac_block_gcc13_O2 a /\
           EL a s2n_hmac_hash_algs_gcc13_O2 = a`,
  REWRITE_TAC[ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hmac_hash_block_sizes_gcc13_O2;
              s2n_hmac_xor_pad_sizes_gcc13_O2; s2n_hmac_hash_algs_gcc13_O2;
              s2n_hmac_block_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_INIT_WB = prove
 (`!alg. word_zx(word(s2n_hmac_block_gcc13_O2 alg):int64):int32 =
         word(s2n_hmac_block_gcc13_O2 alg) /\
         val(word(s2n_hmac_block_gcc13_O2 alg):int32) =
         s2n_hmac_block_gcc13_O2 alg /\
         ~(128 < s2n_hmac_block_gcc13_O2 alg)`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_INIT_DS = prove
 (`!a. a <= 6
       ==> val(word_zx(word_zx(word_zx
             (word(EL a s2n_hash_digest_sizes_gcc13_O2):byte):int32):int64)
             :int32) = EL a s2n_hash_digest_sizes_gcc13_O2 /\
           val(word_zx(word(EL a s2n_hash_digest_sizes_gcc13_O2):byte)
             :int32) = EL a s2n_hash_digest_sizes_gcc13_O2 /\
           ~(64 < EL a s2n_hash_digest_sizes_gcc13_O2)`,
  REWRITE_TAC[ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Relations of contexts carried over the frames of calls on other contexts  *)
(* (for each evp_md_ctx_frame mdr ko m p m', from mdr m q a bs, or an        *)
(* implication with it, for a q different from p, the same in m').           *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_IMP_TRANSFER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q a bs
    (P:bool) R.
     evp_md_ctx_frame mdr ko m p m' /\ ~(q = p) /\
     (P ==> mdr m q a bs /\ R)
     ==> (P ==> mdr m' q a bs /\ R)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_HMAC_INIT_TRANSFER_TAC =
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
                 let th' = MATCH_MP S2N_HMAC_INIT_IMP_TRANSFER
                             (CONJ fr (CONJ nth th)) in
                 if exists (fun t -> concl t = concl th') ths then fail()
                 else th'
             | _ -> fail())
          else fail()) ths) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

(* ------------------------------------------------------------------------- *)
(* The simulation: S2N_RUN_TAC of s2n_stuffer_read_bytes_proof.ml with a     *)
(* list of offsets to stop at (RUN_TAC), through branches that the lemmas    *)
(* ths resolve (DRIVE_TAC); the size argument W2 of a call as t (with the    *)
(* bound n < 256 of a digest size as an assumption).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_HMAC_INIT_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_HMAC_INIT_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_HMAC_INIT_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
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
                           failwith "S2N_HMAC_INIT_RUN_TAC: TLS variable")
              | None -> failwith "S2N_HMAC_INIT_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_HMAC_INIT_DRIVE_TAC run ths =
  let pc_cond asl w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),(Var(_,_) as s)) ->
        let l = mk_comb(`read PC:armstate->int64`,s) in
        (try is_cond(rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhand(concl th) = l) asl))))
         with Failure _ -> false)
    | _ -> false in
  let rec drive n (asl,w as g) =
    if pc_cond asl w then
      if n = 0 then failwith "S2N_HMAC_INIT_DRIVE_TAC: unresolved branch"
      else (S2N_PC_TAC ths THEN run THEN drive (n - 1)) g
    else ALL_TAC g in
  run THEN drive 10;;

let S2N_HMAC_INIT_W2_TAC k t =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W2`,s),t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(MATCH_MP_TAC S2N_HMAC_INIT_ZX8 THEN FIRST_ASSUM ACCEPT_TAC) THEN
    NO_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Lists and byte lists for the loops over xor_pad.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_SUB_LIST_SNOC = prove
 (`!(l:A list) i. i < LENGTH l
       ==> SUB_LIST(0,SUC i) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; APPEND; LT_SUC; LT_0] THEN
  ASM_SIMP_TAC[]);;

let S2N_HMAC_INIT_SUB_LIST_CONS = prove
 (`!(l:A list) i. i < LENGTH l
       ==> SUB_LIST(i,LENGTH l - i) l =
           CONS (EL i l) (SUB_LIST(SUC i,LENGTH l - SUC i) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[LT_SUC; LT_0; SUB_SUC; SUB_0; EL; HD; TL] THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; SUB_LIST_LENGTH];
    DISCH_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN ASM_SIMP_TAC[]]);;

let S2N_HMAC_INIT_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_HMAC_INIT_BYTELIST_HEAD = prove
 (`!(a:int64) k s.
     read (memory :> bytelist(a,SUC k)) s =
     CONS (read (memory :> bytes8 a) s)
          (read (memory :> bytelist(word_add a (word 1),k)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT]);;

let S2N_HMAC_INIT_BYTELIST_1 = prove
 (`!(x:int64) m. read (bytelist(x,SUC 0)) m = [m x]`,
  REWRITE_TAC[bytelist_clauses]);;

let S2N_HMAC_INIT_BYTELIST_SNOC = prove
 (`!(a:int64) (p:byte list) c s.
     read (memory :> bytelist(a,LENGTH p)) s = p /\
     read (memory :> bytes8(word_add a (word(LENGTH p)))) s = c
     ==> read (memory :> bytelist(a,SUC(LENGTH p))) s = APPEND p [c]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`p:byte list`,`l1:byte list`; `[c:byte]`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES;
              S2N_HMAC_INIT_BYTELIST_1] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `c:byte`)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The end address of the loops (X3), the test of the loops (NE), and the    *)
(* byte stored (STORED).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_X3 = prove
 (`!st:int64 n. 0 < n /\ n <= 128
     ==> word_add (word_add st (word 241))
                  (word_zx (word_sub (word_zx (word n:int64):int32)
                                     (word 1))) =
         word_add st (word(240 + n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD_SUB_CASES;
              VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `n MOD 18446744073709551616 MOD 4294967296 = n` SUBST1_TAC THENL
   [ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n <= 128 ==> n < 18446744073709551616`;
                 ARITH_RULE `n <= 128 ==> n < 4294967296`]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < n ==> 1 <= n`] THEN
  SUBGOAL_THEN `(n - 1) MOD 4294967296 = n - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(n - 1) MOD 18446744073709551616 = n - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_HMAC_INIT_NE = prove
 (`!st:int64 i n. i < n /\ n <= 128
     ==> (val(word_sub (word_add st (word(240 + n)))
                       (word_add st (word(240 + i)))) = 0 <=> F) /\
         (val(word_sub (word_add st (word(240 + i)))
                       (word_add st (word(240 + n)))) = 0 <=> F)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (st:int64) a) (word_add st b) =
                         word_sub a b`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  (SUBGOAL_THEN `(240 + n) MOD 2 EXP 64 = 240 + n /\
                 (240 + i) MOD 2 EXP 64 = 240 + i`
   (fun th -> REWRITE_TAC[th]) THENL
    [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC]));;

let S2N_HMAC_INIT_STORED = prove
 (`!c b:byte. c < 256
     ==> word_zx(word_zx(word_zx(word_xor
           (word_zx(word_zx(word_zx b:int32):int64):int32) (word c))
           :int64):int32):byte = word_xor (word c) b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word c:int32 = word_zx(word c:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
                DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `c < 256 ==> c < 4294967296`];
    SPEC_TAC(`word c:byte`,`w:byte`) THEN BITBLAST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loops XORing the first n bytes of xor_pad with c, from the start a    *)
(* (after the test for n = 0) through the header h and the test t of the     *)
(* loop to its exit e, with k instructions before the header; ne the         *)
(* orientation of the comparison.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_LOOP_STMT a e c =
  subst [mk_small_numeral a,`a0:num`; mk_small_numeral e,`e0:num`;
         mk_small_numeral c,`c0:num`]
 `!pc st n l.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     0 < n /\ n <= 128 /\
     nonoverlapping (word_add st (word 240),128) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + a0) /\
               read X19 s = st /\ read X20 s = word_add st (word 240) /\
               read X2 s = word n /\
               read (memory :> bytelist(word_add st (word 240),n)) s = l)
          (\s. read PC s = word(pc + e0) /\
               read (memory :> bytelist(word_add st (word 240),n)) s =
               MAP (word_xor (word c0)) l)
          (MAYCHANGE [PC; X0; X1; X3; X4] ,, MAYCHANGE [NF; ZF; CF; VF] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 240),128)])`;;

let S2N_HMAC_INIT_LOOP_TAC ex h t c k ne =
  let ct = mk_small_numeral c in
  let f = mk_comb(`word_xor:byte->byte->byte`,mk_comb(`word:num->byte`,ct)) in
  let inv = subst [f,`f:byte->byte`; ct,`c0:num`]
   `\i s.
    read X0 s = word_add st (word(240 + i)) /\
    read X3 s = word_add st (word(240 + n)) /\
    read X4 s = word c0 /\
    read X19 s = st /\ read X20 s = word_add st (word 240) /\
    read X2 s = word n /\ LENGTH (l:byte list) = n /\
    read (memory :> bytelist(word_add st (word 240),i)) s =
    MAP f (SUB_LIST(0,i) (l:byte list)) /\
    read (memory :> bytelist(word_add st (word(240 + i)),n - i)) s =
    SUB_LIST(i,n - i) l` in
  let stored = REWRITE_RULE[ARITH_RULE(mk_binop `(<):num->num->bool` ct
                                         `256`)]
                 (SPEC ct S2N_HMAC_INIT_STORED) in
  let length_tac =
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `LENGTH(l:byte list)`
      then REWRITE_TAC[GSYM th; SUB_LIST_LENGTH] else NO_TAC) in
  MAP_EVERY X_GEN_TAC [`pc:num`; `st:int64`; `n:num`; `l:byte list`] THEN
  STRIP_TAC THEN
  ENSURES_WHILE_UP_TAC `n:num` (mk_binop `(+):num->num->num` `pc:num`
    (mk_small_numeral h)) (mk_binop `(+):num->num->num` `pc:num`
    (mk_small_numeral t)) inv THEN
  REPEAT CONJ_TAC THENL
   [(* n is not 0 *)
    ASM_ARITH_TAC;
    (* Before the header *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HMAC_INIT_BYTELIST_LENGTH o
      check (fun th -> is_eq(concl th) && rand(concl th) = `l:byte list`)) THEN
    ARM_STEPS_TAC ex (1--k) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[S2N_HMAC_INIT_X3; ADD_CLAUSES; SUB_0; SUB_LIST_CLAUSES; MAP;
                 READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[] THEN length_tac;
    (* The byte i *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
     `read (memory :> bytes8 (word_add st (word(240 + i)))) s0 =
      EL i (l:byte list) /\
      read (memory :> bytelist(word_add st (word(240 + i + 1)),
                               n - (i + 1))) s0 =
      SUB_LIST(i + 1,n - (i + 1)) l`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `SUB_LIST(i,n - i) (l:byte list)`))
            (concl th))) THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `LENGTH(l:byte list)`
        then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      SUBGOAL_THEN `i < LENGTH(l:byte list)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[S2N_HMAC_INIT_SUB_LIST_CONS] THEN
      SUBGOAL_THEN `n - i = SUC(n - (i + 1))` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[S2N_HMAC_INIT_BYTELIST_HEAD; CONS_11] THEN
      REWRITE_TAC[ADD1; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[stored]) THEN
    SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,
      mk_icomb(mk_icomb(`MAP:(byte->byte)->byte list->byte list`,f),
               `SUB_LIST(0,i) (l:byte list)`)),`i:num`))
    ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; SUB_0] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`word_add st (word 240):int64`;
                   mk_icomb(mk_icomb(`MAP:(byte->byte)->byte list->byte list`,
                                     f), `SUB_LIST(0,i) (l:byte list)`);
                   mk_comb(f,`EL i (l:byte list)`); `s3:armstate`]
      S2N_HMAC_INIT_BYTELIST_SNOC) THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN DISCH_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `i < LENGTH(l:byte list)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM ADD1] THEN
    ASM_SIMP_TAC[S2N_HMAC_INIT_SUB_LIST_SNOC; MAP_APPEND; MAP];
    (* Back to the header *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[(if ne then CONJUNCT1 else CONJUNCT2)
                 (MP (SPECL [`st:int64`; `i:num`; `n:num`] S2N_HMAC_INIT_NE)
                     (CONJ (ASSUME `i < n`) (ASSUME `n <= 128`)))] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* The exit *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN length_tac];;

let S2N_HMAC_INIT_LOOP1 = prove
 (S2N_HMAC_INIT_LOOP_STMT 215496 215540 54,
  S2N_HMAC_INIT_LOOP_TAC S2N_HMAC_INIT_GCC13_O2_EXEC 215520 215532 54 6 true);;

let S2N_HMAC_INIT_LOOP2 = prove
 (S2N_HMAC_INIT_LOOP_STMT 215564 215604 106,
  S2N_HMAC_INIT_LOOP_TAC S2N_HMAC_INIT_GCC13_O2_EXEC 215584 215596 106 5
    false);;

(* ------------------------------------------------------------------------- *)
(* xor_pad: zeroed by eight stores of 16 zero bytes (ZEROS), split (ZSPLIT), *)
(* and its first B bytes, n bytes l followed by zeros (PAD).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,16)) s = val(read (memory :> bytes128 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; asword; through; read; READ_COMPONENT_COMPOSE;
              VAL_WORD; DIMINDEX_128] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH lhand READ_BYTES_BOUND (lhand w))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_HMAC_INIT_ZEROS = prove
 (`!n (a:int64) s.
     (!i. i < n
          ==> read (memory :> bytes128 (word_add a (word(16 * i)))) s =
              word 0)
     ==> read (memory :> bytes(a,16 * n)) s = 0`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * SUC n = 16 + 16 * n`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[S2N_HMAC_INIT_BYTES16] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[LT_0; MULT_CLAUSES; WORD_ADD_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; MULT_EQ_0] THEN
  DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN ASM_REWRITE_TAC[LT_SUC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `16 + 16 * i = 16 * SUC i`]);;

let S2N_HMAC_INIT_NUM_REPLICATE = prove
 (`!k. num_of_bytelist(REPLICATE k (word 0:byte)) = 0`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; num_of_bytelist; VAL_WORD_0] THEN ARITH_TAC);;

let S2N_HMAC_INIT_ZSPLIT = prove
 (`!(a:int64) m k s.
     read (memory :> bytes(a,m + k)) s = 0
     ==> read (memory :> bytes(a,m)) s = 0 /\
         read (memory :> bytes(word_add a (word m),k)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE; ADD_EQ_0;
              MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  MESON_TAC[]);;

let S2N_HMAC_INIT_PAD = prove
 (`!(a:int64) (l:byte list) n B s.
     read (memory :> bytes(a,n)) s = num_of_bytelist l /\ LENGTH l = n /\
     read (memory :> bytes(word_add a (word n),128 - n)) s = 0 /\
     n <= B /\ B <= 128
     ==> read (memory :> bytelist(a,B)) s =
         APPEND l (REPLICATE (B - n) (word 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`l:byte list`,`l1:byte list`;
               `REPLICATE (B - n) (word 0):byte list`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= B ==> n + B - n = B`] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_REPLICATE;
              S2N_HMAC_INIT_NUM_REPLICATE] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`word_add a (word n):int64`; `B - n`; `128 - B`;
                `s:armstate`] S2N_HMAC_INIT_ZSPLIT) THEN
  ASM_SIMP_TAC[ARITH_RULE
   `n <= B /\ B <= 128 ==> (B - n) + (128 - B) = 128 - n`]);;

let S2N_HMAC_INIT_PAD0 = prove
 (`!(a:int64) B s.
     read (memory :> bytes(a,128)) s = 0 /\ B <= 128
     ==> read (memory :> bytelist(a,B)) s =
         APPEND [] (REPLICATE (B - 0) (word 0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_HMAC_INIT_PAD THEN
  ASM_REWRITE_TAC[LENGTH; LE_0; WORD_ADD_0; SUB_0; num_of_bytelist;
                  READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]);;

let S2N_HMAC_INIT_ZERO128 = prove
 (`!(st:int64) s.
     read (memory :> bytes128 (word_add st (word 240))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 256))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 272))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 288))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 304))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 320))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 336))) s = word 0 /\
     read (memory :> bytes128 (word_add st (word 352))) s = word 0
     ==> read (memory :> bytes(word_add st (word 240),128)) s = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`8`; `word_add st (word 240):int64`; `s:armstate`]
    S2N_HMAC_INIT_ZEROS) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The padded key: K for a key of at most B bytes (SHORT), its digest padded *)
(* for a longer one (LONG, LONG1) or no bytes for the algorithm 0 (LONG0),   *)
(* and the length of the padded bytes.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_KEY_SHORT = prove
 (`!H alg (kb:byte list) n.
     LENGTH kb = n /\ n <= s2n_hmac_block_gcc13_O2 alg
     ==> tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                      (s2n_hmac_block_gcc13_O2 alg) kb =
         APPEND kb (REPLICATE (s2n_hmac_block_gcc13_O2 alg - n) (word 0))`,
  SIMP_TAC[tls_hmac_key]);;

let S2N_HMAC_INIT_KEY_LONG = prove
 (`!H alg (kb:byte list) dn.
     ~(alg = 0) /\ s2n_hmac_block_gcc13_O2 alg < LENGTH kb /\
     LENGTH(H alg kb) = dn
     ==> tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                      (s2n_hmac_block_gcc13_O2 alg) kb =
         APPEND (H alg kb)
                (REPLICATE (s2n_hmac_block_gcc13_O2 alg - dn) (word 0))`,
  SIMP_TAC[tls_hmac_key; s2n_hmac_hash_gcc13_O2; GSYM NOT_LT]);;

let S2N_HMAC_INIT_KEY_LONG1 = prove
 (`!H alg (kb:byte list) dn.
     ~(alg = 0) /\ s2n_hmac_block_gcc13_O2 alg < LENGTH kb /\
     LENGTH(H alg (APPEND [] kb)) = dn
     ==> tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                      (s2n_hmac_block_gcc13_O2 alg) kb =
         APPEND (H alg (APPEND [] kb))
                (REPLICATE (s2n_hmac_block_gcc13_O2 alg - dn) (word 0))`,
  REWRITE_TAC[APPEND; S2N_HMAC_INIT_KEY_LONG]);;

let S2N_HMAC_INIT_KEY_LONG0 = prove
 (`!H (kb:byte list).
     s2n_hmac_block_gcc13_O2 0 < LENGTH kb
     ==> tls_hmac_key (s2n_hmac_hash_gcc13_O2 H 0)
                      (s2n_hmac_block_gcc13_O2 0) kb =
         APPEND [] (REPLICATE (s2n_hmac_block_gcc13_O2 0 - 0) (word 0))`,
  SIMP_TAC[tls_hmac_key; s2n_hmac_hash_gcc13_O2; GSYM NOT_LT; LENGTH]);;

let S2N_HMAC_INIT_LENGTH_PAD = prove
 (`!(l:byte list) n B. LENGTH l = n /\ n <= B
       ==> LENGTH(APPEND l (REPLICATE (B - n) (word 0))) = B`,
  SIMP_TAC[LENGTH_APPEND; LENGTH_REPLICATE] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* KEY: from the load of xor_pad_size after xor_pad is zeroed (offset        *)
(* 215452) to the test of the pad size before the first loop (offset         *)
(* 215492): the first B bytes of xor_pad are then the padded key, outer has  *)
(* absorbed nothing (ready if it was not used for the digest of a long key), *)
(* and only octx of AWS-LC's objects changed; or the error exit of the       *)
(* function (offset 215964) for a failure of s2n_hash_update or              *)
(* s2n_hash_digest. The stack region of the callees is the sk + 96 bytes     *)
(* below the stack pointer.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_KEY_STMT =
 `!st alg key klen kb octx mds (H:num->byte list->byte list) HL m pc
   stackpointer tga mdf duf szf fnf xff mmf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     memmove_contract mmf ea el ev /\
     alg <= 6 /\
     (~(alg = 0) ==> HL alg = EL alg s2n_hash_digest_sizes_gcc13_O2) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (st,432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 96)),sk + 96;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (key,val klen))
         [word_sub stackpointer (word(sk + 96)),sk + 96;
          tlsb,libs2n_tls_size; ka,kl; st,432; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 215452) /\
               read SP s = stackpointer /\
               read X19 s = st /\ read X20 s = word_add st (word 240) /\
               read X23 s = word_zx(klen:int32) /\ read X25 s = key /\
               read X26 s = word_add st (word 128) /\
               read (memory :> bytes16(word_add st (word 12))) s =
               word(s2n_hmac_block_gcc13_O2 alg) /\
               read (memory :> bytes8(word_add st (word 14))) s =
               word(EL alg s2n_hash_digest_sizes_gcc13_O2) /\
               read (memory :> bytes(word_add st (word 240),128)) s = 0 /\
               s2n_hash_state_gcc13_O2 pc mds mdr m (word_add st (word 128))
                 octx alg T [] s /\
               read (memory :> bytelist(key,val klen)) s = kb /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. (read PC s = word(pc + 215492) /\
                read X2 s = word(s2n_hmac_block_gcc13_O2 alg) /\
                read (memory :> bytelist(word_add st (word 240),
                                         s2n_hmac_block_gcc13_O2 alg)) s =
                tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                             (s2n_hmac_block_gcc13_O2 alg) kb /\
                LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                                    (s2n_hmac_block_gcc13_O2 alg) kb) =
                s2n_hmac_block_gcc13_O2 alg /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     (?r. s2n_hash_state_gcc13_O2 pc mds mdr m'
                            (word_add st (word 128)) octx alg r [] s) /\
                     evp_md_ctx_frame mdr ko m octx m') \/
               (read PC s = word(pc + 215964) /\ ~(alg = 0) /\
                (read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                      s = word S2N_ERR_HASH_UPDATE_FAILED \/
                 read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                      s = word S2N_ERR_HASH_DIGEST_FAILED) /\
                read (memory :> bytes64(word_add st (word 128))) s =
                word(pc + data_s2n_evp_hash) /\
                read (memory :> bytes64(word_add st (word 160))) s = octx /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     mdr m' octx 0 [] /\
                     evp_md_ctx_frame mdr ko m octx m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X23; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 128),56);
                      memory :> bytes(word_add st (word 240),192);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* The callees of KEY, with their hash states as in HASH_STATE_ALT; the      *)
(* length of a digest in X2 after the AND with 0xff (AND255).                *)

let S2N_HMAC_INIT_AND255 = prove
 (`!n. n < 256
       ==> word_and (word_zx(word_zx(word n:byte):int32):int64) (word 255) =
           word n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word n:int64 = word_zx(word n:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
                DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 256 ==> n < 18446744073709551616`];
    SPEC_TAC(`word n:byte`,`b:byte`) THEN BITBLAST_TAC]);;

let S2N_HMAC_INIT_ALT th =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HMAC_INIT_HASH_STATE_ALT] th);;

let S2N_HMAC_INIT_KEY_HU =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_HMAC_INIT_GCC13_O2_EXEC,
    S2N_HMAC_INIT_REBASE2 16 80
      (S2N_HMAC_INIT_ALT S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HMAC_INIT_KEY_HD =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_HMAC_INIT_GCC13_O2_EXEC,
    S2N_HMAC_INIT_REBASE 96
      (S2N_HMAC_INIT_ALT S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HMAC_INIT_KEY_MM =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_HMAC_INIT_GCC13_O2_EXEC,
    S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_HMAC_INIT_KEY_HU_TAC algt k =
  S2N_HMAC_INIT_W2_TAC k `klen:int32` THEN
  S2N_HMAC_INIT_KEY_HU
   [`read X0 s`; `read X1 s`; `klen:int32`; `kb:byte list`; `octx:int64`;
    algt; `T`; `[]:byte list`; `mds:num->int64`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_HMAC_INIT_KEY_HD_TAC algt dnt k =
  S2N_HMAC_INIT_W2_TAC k (mk_comb(`word:num->int32`,dnt)) THEN
  S2N_HMAC_INIT_KEY_HD
   [`read X0 s`; `read X1 s`; mk_comb(`word:num->int32`,dnt);
    `octx:int64`; algt; `T`; `APPEND [] (kb:byte list)`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* s2n_ensure_memmove_trace of n bytes l from src into xor_pad, with the     *)
(* length lt in X2 (val lt = n), after the zero bytes of xor_pad after the   *)
(* first n are stated apart (ZSPLIT).                                        *)

let S2N_HMAC_INIT_KEY_MM_TAC nt lt srct lst k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let sub t = subst [s,`s:armstate`; nt,`n:num`; lt,`lt:int64`;
                     srct,`src:int64`; lst,`l:byte list`] t in
  SUBGOAL_THEN (sub `read X2 s = lt`) MP_TAC THENL
   [ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(MATCH_MP_TAC S2N_HMAC_INIT_AND255 THEN FIRST_ASSUM ACCEPT_TAC) THEN
    NO_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = sub `read X2 s`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN (sub `read (memory :> bytes(src,n)) s = num_of_bytelist l`)
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rand c = lst &&
         can (term_match [] (sub `read (memory :> bytelist(src,n)) s`))
             (lhand c)
      then ACCEPT_TAC(CONJUNCT2(GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES]
                                 th))
      else NO_TAC); ALL_TAC] THEN
  SUBGOAL_THEN
   (sub `read (memory :> bytes(word_add st (word(240 + n)),128 - n)) s = 0`)
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_add st (word 240):int64`; nt;
                  mk_binop `(-):num->num->num` `128` nt; s]
                 S2N_HMAC_INIT_ZSPLIT) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN (mk_eq(mk_binop `(+):num->num->num` nt
                           (mk_binop `(-):num->num->num` `128` nt),`128`))
       SUBST1_TAC THENL
        [UNDISCH_TAC (mk_binop `(<=):num->num->bool` nt `128`) THEN
         ARITH_TAC;
         ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  S2N_HMAC_INIT_KEY_MM
   [`read X0 s`; `read X1 s`; lt; mk_comb(`num_of_bytelist`,lst); `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* The facts for the algorithm 0 (substituted) and for the others (dn s2n's  *)
(* length of their digests), for a key longer than B bytes and for a shorter *)
(* one, and the facts at the start.                                          *)

let S2N_HMAC_INIT_KEY_ALG0_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `alg = 0`)) THEN
  REWRITE_TAC[S2N_HMAC_INIT_EL0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HMAC_INIT_EL0]) THEN
  ASSUME_TAC(INST_TYPE [`:32`,`:N`] VAL_WORD_0) THEN
  ASSUME_TAC S2N_HMAC_INIT_EL0;;

let S2N_HMAC_INIT_KEY_ALGNZ_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(alg = 0)` &&
       can (find_term ((=) `HL:num->num`)) (concl th)
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `alg:num` S2N_HMAC_INIT_SIZES_LE) THEN
  MP_TAC(SPEC `alg:num` S2N_HMAC_INIT_SIZES_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `dn = EL alg s2n_hash_digest_sizes_gcc13_O2` THEN
  SUBGOAL_THEN `dn < 256 /\ dn < 2 EXP 32 /\ dn < 2 EXP 64 /\ ~(dn < dn) /\
                ~(alg = 8) /\ dn <= 128`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LT_REFL] THEN
    MAP_EVERY UNDISCH_TAC [`dn <= 64`; `alg <= 6`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word dn:int32) = dn /\ val(word dn:int64) = dn /\
                ~(word dn:int32 = word 0)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC];;

let S2N_HMAC_INIT_KEY_LONG_TAC =
  SUBGOAL_THEN `~(val(klen:int32) = 0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK_ZX) THEN
    UNDISCH_TAC `s2n_hmac_block_gcc13_O2 alg < val(klen:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(klen:int32 = word 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(key:int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMAC_INIT_OUT_NZ THEN EXISTS_TAC `val(klen:int32)` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP 64 <= LENGTH ([]:byte list) + val(klen:int32))`
   ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH; ADD_CLAUSES; NOT_LE] THEN
    MP_TAC(ISPEC `klen:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC; ALL_TAC];;

let S2N_HMAC_INIT_KEY_SHORT_TAC =
  SUBGOAL_THEN `val(klen:int32) <= s2n_hmac_block_gcc13_O2 alg /\
                val(klen:int32) <= 128 /\ val(klen:int32) < 2 EXP 64`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK_LE) THEN
    UNDISCH_TAC `~(s2n_hmac_block_gcc13_O2 alg < val(klen:int32))` THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_HMAC_INIT_KEY_NIL_TAC =
  SUBGOAL_THEN `kb:byte list = []` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhand(concl th) = `LENGTH(kb:byte list)` then REWRITE_TAC[th]
      else NO_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_HMAC_INIT_KEY_KNZ_TAC =
  SUBGOAL_THEN `~(klen:int32 = word 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(key:int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMAC_INIT_OUT_NZ THEN EXISTS_TAC `val(klen:int32)` THEN
    ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_HMAC_INIT_KEY_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  TRY(FIRST_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] o
        check (fun th -> is_eq(concl th) &&
                         rand(concl th) = `kb:byte list`)));;

let S2N_HMAC_INIT_KEY_RUN algt dnt srct lst =
  S2N_HMAC_INIT_RUN_TAC (S2N_HMAC_INIT_GCC13_O2_EXEC,
   [layout "s2n_hash_update", S2N_HMAC_INIT_KEY_HU_TAC algt;
    layout "s2n_hash_digest", S2N_HMAC_INIT_KEY_HD_TAC algt dnt;
    layout "s2n_ensure_memmove_trace",
      S2N_HMAC_INIT_KEY_MM_TAC
        (if srct = `key:int64` then `val(klen:int32)` else dnt)
        (if srct = `key:int64` then `word_zx(klen:int32):int64`
         else mk_comb(`word:num->int64`,dnt))
        srct lst],
   [215492; 215964]);;

let S2N_HMAC_INIT_KEY_PREP_TAC =
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:num`; `key:int64`; `klen:int32`; `kb:byte list`;
    `octx:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `mmf:int64`; `sk:num`;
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
  REWRITE_TAC[S2N_HMAC_INIT_HASH_STATE_ALT] THEN
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_HMAC_INIT_STACK_TAC 96 96 THEN
  S2N_HMAC_INIT_GWINDOW_TAC 16 80 96 THEN
  S2N_HMAC_INIT_FIXED_TAC 80 16 96 THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_INIT_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [128; 240; 368] THEN
  ASSUME_TAC(SPEC `alg:num` S2N_HMAC_INIT_BLOCK_LE) THEN
  SUBGOAL_THEN `val(word_zx(klen:int32):int64) = val klen` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `klen:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC];;

(* The end of a path: the frame apart from the rest of the postcondition     *)
(* (FINAL_TAC); evp_md_ctx_frame mdr ko m octx m' from the chain of the      *)
(* frames of the calls; at the exit the first B bytes of xor_pad, n bytes l  *)
(* and zeros (PAD), and the padded key equal to them (kth), or an error.     *)

let S2N_HMAC_INIT_FINAL_TAC tac =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then tac
    else if ocjs = [] then S2N_HMAC_INIT_FRAME_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [tac; S2N_HMAC_INIT_FRAME_TAC]);;

let S2N_HMAC_INIT_EVP_CHAIN_TAC =
  W(fun (asl,w) ->
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;_;b]) -> (a,b)
      | _ -> fail()) asl in
    let _,args = strip_comb w in
    let m0 = el 2 args and m1 = el 4 args in
    let rec chain m = if m = m1 then [] else
      let b = assoc m frs in b::chain b in
    let ms = chain m0 in
    let rec tac l = match l with
        [] -> MATCH_ACCEPT_TAC EVP_MD_CTX_FRAME_REFL
      | [_] -> FIRST_ASSUM ACCEPT_TAC
      | b::rest -> MATCH_MP_TAC EVP_MD_CTX_FRAME_TRANS THEN EXISTS_TAC b THEN
                   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; tac rest] in
    tac ms);;

let S2N_HMAC_INIT_KEY_OK_TAC algt kth rt =
  S2N_HMAC_INIT_FINAL_TAC
   (TRY DISJ1_TAC THEN REWRITE_TAC[kth] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[S2N_HMAC_INIT_BLOCK_ZX] THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC S2N_HMAC_INIT_LENGTH_PAD THEN
      ASM_REWRITE_TAC[LENGTH; LE_0] THEN
      MP_TAC(SPEC algt S2N_HMAC_INIT_BLOCK_GE) THEN
      S2N_VAL_ARITH_TAC;
      EXISTS_TAC rt THEN ASM_REWRITE_TAC[LENGTH] THEN NO_TAC;
      ASM_REWRITE_TAC[LENGTH] THEN NO_TAC;
      S2N_HMAC_INIT_EVP_CHAIN_TAC]);;

let S2N_HMAC_INIT_KEY_ERR_TAC =
  S2N_HMAC_INIT_FINAL_TAC
   (TRY DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_EVP_CHAIN_TAC);;

let S2N_HMAC_INIT_KEY_BRANCH_THS =
  [WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA; S2N_HMAC_INIT_BLOCK_ZX;
   CONJUNCT1 LT; ISPEC `word_add st (word 240):int64` VAL_EQ_0;
   GSYM(ISPEC `klen:int32` VAL_EQ_0)];;

let S2N_HMAC_INIT_KEY_DRIVE algt dnt srct lst ths =
  S2N_HMAC_INIT_DRIVE_TAC (S2N_HMAC_INIT_KEY_RUN algt dnt srct lst)
   (S2N_HMAC_INIT_KEY_BRANCH_THS @ ths);;

let S2N_HMAC_INIT_KEY_STATE w =
  match w with
    Comb(Comb(Comb(Const("eventually",_),_),_),(Var(_,_) as s)) -> s
  | _ -> failwith "S2N_HMAC_INIT_KEY_STATE";;

let S2N_HMAC_INIT_KEY_END_TAC lt nt kth rt =
  W(fun (asl,w) ->
    if is_comb w && (match w with
         Comb(Comb(Comb(Const("eventually",_),_),_),_) -> false | _ -> true)
    then ALL_TAC else
    let s = S2N_HMAC_INIT_KEY_STATE w in
    let pc = mk_comb(`read PC:armstate->int64`,s) in
    let pcv = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pc) asl))) in
    if pcv = `word(pc + 215964):int64` then S2N_HMAC_INIT_KEY_ERR_TAC else
    let algt = if mem `alg:num` (frees w) then `alg:num` else `0` in
    let padt = subst [s,`s:armstate`; lt,`l:byte list`; nt,`n:num`;
                      algt,`alg:num`]
      `read (memory :> bytelist(word_add st (word 240),
                                s2n_hmac_block_gcc13_O2 alg)) s =
       APPEND l (REPLICATE (s2n_hmac_block_gcc13_O2 alg - n) (word 0))` in
    SUBGOAL_THEN padt ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HMAC_INIT_PAD THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      ASM_REWRITE_TAC[S2N_HMAC_INIT_BLOCK_LE; LENGTH; LE_0; WORD_ADD_0;
                      SUB_0; num_of_bytelist; ADD_CLAUSES] THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC algt S2N_HMAC_INIT_BLOCK_GE) THEN
      S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    S2N_HMAC_INIT_KEY_OK_TAC algt kth rt);;

let S2N_HMAC_INIT_KEY = prove
 (S2N_HMAC_INIT_KEY_STMT,
  let kth_s0 algt = REWRITE_RULE[LENGTH; LE_0]
    (SPECL [`H:num->byte list->byte list`; algt; `[]:byte list`; `0`]
       S2N_HMAC_INIT_KEY_SHORT) in
  let kth_s algt = MP
    (SPECL [`H:num->byte list->byte list`; algt; `kb:byte list`;
            `val(klen:int32)`] S2N_HMAC_INIT_KEY_SHORT)
    (CONJ (ASSUME `LENGTH(kb:byte list) = val(klen:int32)`)
          (ASSUME (mk_binop `(<=):num->num->bool` `val(klen:int32)`
                     (mk_comb(`s2n_hmac_block_gcc13_O2`,algt))))) in
  let long algt = REWRITE_RULE[GSYM(ASSUME `LENGTH(kb:byte list) =
                                             val(klen:int32)`)]
    (ASSUME (mk_binop `(<):num->num->bool`
               (mk_comb(`s2n_hmac_block_gcc13_O2`,algt)) `val(klen:int32)`)) in
  let kth_l0 = MP
    (SPECL [`H:num->byte list->byte list`; `kb:byte list`]
       S2N_HMAC_INIT_KEY_LONG0) (long `0`) in
  let kth_l = MP
    (SPECL [`H:num->byte list->byte list`; `alg:num`; `kb:byte list`;
            `dn:num`] S2N_HMAC_INIT_KEY_LONG1)
    (CONJ (ASSUME `~(alg = 0)`)
      (CONJ (long `alg:num`)
            (ASSUME `LENGTH(H (alg:num) (APPEND [] (kb:byte list)):byte list)
                     = dn`))) in
  S2N_HMAC_INIT_KEY_PREP_TAC THEN
  (ASM_CASES_TAC `s2n_hmac_block_gcc13_O2 alg < val(klen:int32)` THENL
    [S2N_HMAC_INIT_KEY_LONG_TAC;
     S2N_HMAC_INIT_KEY_SHORT_TAC THEN ASM_CASES_TAC `val(klen:int32) = 0`])
  THEN
  (ASM_CASES_TAC `alg = 0` THENL
    [S2N_HMAC_INIT_KEY_ALG0_TAC; S2N_HMAC_INIT_KEY_ALGNZ_TAC]) THENL
   [(* A long key, the algorithm 0: no digest *)
    S2N_HMAC_INIT_KEY_INIT_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `0` `0` `word_add st (word 368):int64`
      `[]:byte list` [WORD_ZX_0; VAL_WORD_0] THEN
    S2N_HMAC_INIT_KEY_END_TAC `[]:byte list` `0` kth_l0 `F`;
    (* A long key, the other algorithms: its digest *)
    S2N_HMAC_INIT_KEY_INIT_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `alg:num` `dn:num`
      `word_add st (word 368):int64`
      `H (alg:num) (APPEND [] (kb:byte list)):byte list`
      [MP (SPEC `dn:num` S2N_HMAC_INIT_ZX8) (ASSUME `dn < 256`)] THEN
    S2N_HMAC_INIT_KEY_END_TAC
      `H (alg:num) (APPEND [] (kb:byte list)):byte list` `dn:num` kth_l `F`;
    (* No key, the algorithm 0 *)
    S2N_HMAC_INIT_KEY_INIT_TAC THEN S2N_HMAC_INIT_KEY_NIL_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `0` `0` `key:int64` `[]:byte list` [] THEN
    S2N_HMAC_INIT_KEY_END_TAC `[]:byte list` `0` (kth_s0 `0`) `T`;
    (* No key, the other algorithms *)
    S2N_HMAC_INIT_KEY_INIT_TAC THEN S2N_HMAC_INIT_KEY_NIL_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `alg:num` `dn:num` `key:int64` `[]:byte list`
      [] THEN
    S2N_HMAC_INIT_KEY_END_TAC `[]:byte list` `0` (kth_s0 `alg:num`) `T`;
    (* A short key, the algorithm 0 *)
    S2N_HMAC_INIT_KEY_KNZ_TAC THEN S2N_HMAC_INIT_KEY_INIT_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `0` `0` `key:int64` `kb:byte list` [] THEN
    S2N_HMAC_INIT_KEY_END_TAC `kb:byte list` `val(klen:int32)` (kth_s `0`)
      `T`;
    (* A short key, the other algorithms *)
    S2N_HMAC_INIT_KEY_KNZ_TAC THEN S2N_HMAC_INIT_KEY_INIT_TAC THEN
    S2N_HMAC_INIT_KEY_DRIVE `alg:num` `dn:num` `key:int64` `kb:byte list`
      [] THEN
    S2N_HMAC_INIT_KEY_END_TAC `kb:byte list` `val(klen:int32)`
      (kth_s `alg:num`) `T`]);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the pads as the code computes them, s2n_hmac_frame from   *)
(* the chain of the frames of the calls (HFRAME_TAC), the 32-bit argument    *)
(* registers, a stack address that is not NULL, the condition HI of a CMP    *)
(* with a constant, and the test for the SSLv3 algorithms (SSL).             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_IPAD = prove
 (`!H alg key.
     s2n_hmac_ipad_gcc13_O2 H alg key =
     MAP (word_xor (word 54))
         (tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                       (s2n_hmac_block_gcc13_O2 alg) key)`,
  REWRITE_TAC[s2n_hmac_ipad_gcc13_O2]);;

let S2N_HMAC_INIT_OPAD = prove
 (`!H alg key.
     s2n_hmac_opad_gcc13_O2 H alg key =
     MAP (word_xor (word 106))
         (MAP (word_xor (word 54))
              (tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                            (s2n_hmac_block_gcc13_O2 alg) key))`,
  REWRITE_TAC[s2n_hmac_opad_gcc13_O2; GSYM MAP_o] THEN REPEAT GEN_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  CONV_TAC WORD_BLAST);;

let S2N_HMAC_INIT_HFRAME_TAC =
  W(fun (asl,w) ->
    let _,args = strip_comb w in
    let m0 = el 2 args and m1 = el 4 args in
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,(b,(true,p)))
      | (Const("s2n_hmac_frame",_),[_;_;a;p;b]) -> (a,(b,(false,p)))
      | _ -> fail()) asl in
    let rec chain m =
      if m = m1 then [] else let (b,q) = assoc m frs in (b,q)::chain b in
    let one (b,(e,p)) =
      if e then
        MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC p THEN
        ASM_REWRITE_TAC[MEM]
      else
        MATCH_MP_TAC S2N_HMAC_FRAME_MONO THEN EXISTS_TAC p THEN
        ASM_REWRITE_TAC[MEM] THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] in
    let rec tac l = match l with
        [] -> MATCH_ACCEPT_TAC S2N_HMAC_FRAME_REFL
      | [q] -> one q
      | ((b,_) as q)::rest ->
          MATCH_MP_TAC S2N_HMAC_FRAME_TRANS THEN EXISTS_TAC b THEN
          CONJ_TAC THENL [one q; tac rest] in
    tac (chain m0));;

let S2N_HMAC_INIT_WREG_TAC r ths k t =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let rd = mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                           r),s) in
  SUBGOAL_THEN (mk_eq(rd,t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC(WORD_ZX_ZX_32_64::ths) THEN NO_TAC;
    ALL_TAC];;

let S2N_HMAC_INIT_VALUE asl r s =
  let l = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
                          r),s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_HMAC_INIT_SP_NZ = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(16 divides k)
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`16`; `sp:int64`; `word k:int64`]
    (CONJUNCT1 ALIGNED_WORD_ADD_EQ)) THEN
  ASM_REWRITE_TAC[ALIGNED_WORD_0; ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV));;

let S2N_HMAC_INIT_HI k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
     S2N_WORD_HI_LEMMA));;

let S2N_HMAC_INIT_SSL = prove
 (`!a:int32. val a <= 6 ==> (1 < val(word_sub a (word 7)) <=> T)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `a <= 6 ==> ~(7 <= a)`] THEN
  UNDISCH_TAC `val(a:int32) <= 6` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The stack: the region of the statement has sk + 208 bytes, the frame of   *)
(* the function the 96 bytes at the top (stackpointer + 112), and the        *)
(* callees' regions are windows in it. The facts about the window of a       *)
(* callee are added just before its call and removed after it (WINDOW_TAC,   *)
(* UNWINDOW_TAC): the simulation of a store checks each memory fact against  *)
(* the nonoverlapping facts, which are fewer that way.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_SUB th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMAC_INIT_GCC13_O2_EXEC, th);;

let S2N_HMAC_INIT_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_HMAC_INIT_GCC13_O2_EXEC;;

let S2N_HMAC_INIT_PREP_TAC =
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_HMAC_INIT_STACK_TAC 208 112 THEN
  S2N_HMAC_INIT_FIXED_TAC 112 96 208 THEN
  S2N_HMAC_INIT_FIXED_TAC 96 16 208 THEN
  S2N_HMAC_INIT_FIXED_TAC 204 4 208 THEN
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
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_ADD] o
    check (fun th -> is_eq(concl th) && rand(concl th) = `tga:int64`)) THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  S2N_WARG_TAC `klen:int32` `x3:int64`;;

let S2N_HMAC_INIT_WINDOW_TAC j l =
  if j = 0 then S2N_HMAC_INIT_SUBSTACK_TAC 208 l
  else S2N_HMAC_INIT_GWINDOW_TAC j l 208 THEN
       S2N_HMAC_INIT_ABOVE2_TAC j l 208;;

let S2N_HMAC_INIT_UNWINDOW_TAC j l =
  let w = if j = 0 then
            mk_pair(`word_sub stackpointer (word sk):int64`,
                    mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l))
          else
            mk_pair(mk_binop `word_sub:int64->int64->int64`
                      (mk_binop `word_add:int64->int64->int64`
                         `stackpointer:int64`
                         (mk_comb(`word:num->int64`,mk_small_numeral j)))
                      `word sk:int64`,
                    mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l))
  in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),a),b) -> a = w || b = w
    | _ -> false)));;

let S2N_HMAC_INIT_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `alg:int32`; `key:int64`; `klen:int32`; `kb:byte list`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 208 THEN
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
(* The calls: the leaf functions with the algorithm in W0 and an output,     *)
(* with the tables of their results afterwards; s2n_hash_init on the four    *)
(* hash states; KEY after xor_pad is zeroed; the loops; s2n_hash_update of   *)
(* inner_just_key and outer_just_key with the pads; s2n_hmac_reset, with the *)
(* keyed state proved from the facts of the simulation and its postcondition *)
(* expanded.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_BSC = S2N_HMAC_INIT_SUB
  S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_INIT_XPC = S2N_HMAC_INIT_SUB
  S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_INIT_HAC = S2N_HMAC_INIT_SUB
  S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_INIT_DSC = S2N_HMAC_INIT_SUB
  S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_INIT_HIC = S2N_HMAC_INIT_SUB
  (S2N_HMAC_INIT_REBASE2 64 48
    (S2N_HMAC_INIT_ALT S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HMAC_INIT_KEYC = S2N_HMAC_INIT_SUB
  (S2N_HMAC_INIT_REBASE2 16 96 (S2N_HMAC_INIT_ALT S2N_HMAC_INIT_KEY));;

let S2N_HMAC_INIT_L1C = S2N_HMAC_INIT_SUB S2N_HMAC_INIT_LOOP1;;

let S2N_HMAC_INIT_L2C = S2N_HMAC_INIT_SUB S2N_HMAC_INIT_LOOP2;;

let S2N_HMAC_INIT_HUC = S2N_HMAC_INIT_SUB
  (S2N_HMAC_INIT_REBASE2 32 80
    (S2N_HMAC_INIT_ALT S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HMAC_INIT_RSC = S2N_HMAC_INIT_SUB
  (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (S2N_HMAC_INIT_REBASE 112
       S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_HMAC_INIT_ALGT = `val(word_zx(x1:int64):int32)`;;

let S2N_HMAC_INIT_BT =
  `s2n_hmac_block_gcc13_O2(val(word_zx(x1:int64):int32))`;;

let S2N_HMAC_INIT_KT =
  `tls_hmac_key (s2n_hmac_hash_gcc13_O2 H (val(word_zx(x1:int64):int32)))
     (s2n_hmac_block_gcc13_O2(val(word_zx(x1:int64):int32))) kb`;;

let S2N_HMAC_INIT_LEAFCALL_TAC callth k =
  S2N_HMAC_INIT_WREG_TAC `W0` [] k `word_zx(x1:int64):int32` THEN
  callth [`word_zx(x1:int64):int32`; `read X1 s`; `pc:num`; `read X30 s`;
          `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
          `ev:num`] k THEN
  TRY(FIRST_ASSUM(fun th6 ->
    if concl th6 = `val(word_zx(x1:int64):int32) <= 6` then
      RULE_ASSUM_TAC(REWRITE_RULE
        [MP (SPEC `val(word_zx(x1:int64):int32)` S2N_HMAC_INIT_TABLES) th6;
         WORD_VAL])
    else NO_TAC));;

let S2N_HMAC_INIT_HI_TAC k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let x0 = S2N_HMAC_INIT_VALUE asl `X0` s in
    let ctx = assoc x0
     [`word_add st (word 16):int64`,`ictx:int64`;
      `word_add st (word 72):int64`,`ikctx:int64`;
      `word_add st (word 128):int64`,`octx:int64`;
      `word_add st (word 184):int64`,`okctx:int64`] in
    S2N_HMAC_INIT_WREG_TAC `W1` [] k `word_zx(x1:int64):int32` THEN
    S2N_HMAC_INIT_TRANSFER_TAC THEN
    S2N_HMAC_INIT_WINDOW_TAC 64 48 THEN
    S2N_HMAC_INIT_HIC
     [`read X0 s`; `word_zx(x1:int64):int32`; ctx; `mds:num->int64`;
      `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `dif:int64`; `sk:num`; `ka:int64`;
      `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_HMAC_INIT_UNWINDOW_TAC 64 48);;

let S2N_HMAC_INIT_KEY_CALL_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (subst [s,`s:armstate`]
    `read (memory :> bytes(word_add st (word 240),128)) s = 0`)
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HMAC_INIT_ZERO128 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_HMAC_INIT_TRANSFER_TAC THEN
  S2N_HMAC_INIT_WINDOW_TAC 16 96 THEN
  S2N_HMAC_INIT_KEYC
   [`st:int64`; S2N_HMAC_INIT_ALGT; `key:int64`; `word_zx(x3:int64):int32`;
    `kb:byte list`; `octx:int64`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `stackpointer:int64`;
    `tga:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `mmf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_HMAC_INIT_UNWINDOW_TAC 16 96;;

let S2N_HMAC_INIT_L1_TAC k =
  S2N_HMAC_INIT_L1C [`pc:num`; `st:int64`; S2N_HMAC_INIT_BT;
                     S2N_HMAC_INIT_KT] k;;

let S2N_HMAC_INIT_L2_TAC k =
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HMAC_INIT_BLOCK_ZX]) THEN
  S2N_HMAC_INIT_L2C [`pc:num`; `st:int64`; S2N_HMAC_INIT_BT;
                     mk_comb(`MAP (word_xor (word 54):byte->byte)`,
                             S2N_HMAC_INIT_KT)] k;;

let S2N_HMAC_INIT_HU_TAC k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let x0 = S2N_HMAC_INIT_VALUE asl `X0` s in
    let ipad = mk_comb(`MAP (word_xor (word 54):byte->byte)`,
                       S2N_HMAC_INIT_KT) in
    let ctx,d =
      if x0 = `word_add st (word 72):int64` then `ikctx:int64`,ipad
      else `okctx:int64`,mk_comb(`MAP (word_xor (word 106):byte->byte)`,ipad)
    in
    S2N_HMAC_INIT_WREG_TAC `W2` [S2N_HMAC_INIT_WB; S2N_HMAC_INIT_BLOCK_ZX] k
      (mk_comb(`word:num->int32`,S2N_HMAC_INIT_BT)) THEN
    S2N_HMAC_INIT_TRANSFER_TAC THEN
    S2N_HMAC_INIT_WINDOW_TAC 32 80 THEN
    S2N_HMAC_INIT_HUC
     [`read X0 s`; `read X1 s`; mk_comb(`word:num->int32`,S2N_HMAC_INIT_BT);
      d; ctx; S2N_HMAC_INIT_ALGT; `T`; `[]:byte list`; `mds:num->int64`;
      `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`;
      `sk:num`; `ka:int64`; `kl:num`;
      `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_HMAC_INIT_UNWINDOW_TAC 32 80);;

let S2N_HMAC_INIT_READY_TAC =
  W(fun (asl,w) ->
    let v,bod = dest_exists w in
    let c = find_term (fun t -> is_cond t &&
              let b = rand(rator(rator t)) in is_var b && not(b = v)) bod in
    EXISTS_TAC (rand(rator(rator c))) THEN ASM_REWRITE_TAC[]);;

let S2N_HMAC_INIT_EXPAND_STATE_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    REWRITE_RULE[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
                 s2n_hmac_ctxs_gcc13_O2; S2N_HMAC_INIT_HASH_STATE_ALT] o
    check (fun th -> match strip_comb(concl th) with
             (Const(("s2n_hmac_state_gcc13_O2"|"s2n_hmac_ctxs_gcc13_O2"),_),
              _) -> true
           | _ -> false)));;

let S2N_HMAC_INIT_RS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_HMAC_INIT_TRANSFER_TAC THEN
  W(fun (asl,w) ->
    let kat = subst [s,`s:armstate`] `read (memory :> bytes(ka,kl)) s` in
    let mv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                   lhand(concl th) = kat) asl))) in
    SUBGOAL_THEN (subst [s,`s:armstate`; mv,`mm:num`]
      `s2n_hmac_keyed_gcc13_O2 pc mds mdr H mm
         st ictx ikctx octx okctx (val(word_zx(x1:int64):int32)) kb s`)
     ASSUME_TAC THENL
     [REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
                  S2N_HMAC_INIT_HASH_STATE_ALT; S2N_HMAC_INIT_IPAD;
                  S2N_HMAC_INIT_OPAD] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[APPEND]) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_VAL] THEN
      S2N_HMAC_INIT_READY_TAC;
      ALL_TAC]) THEN
  S2N_HMAC_INIT_WINDOW_TAC 0 112 THEN
  S2N_HMAC_INIT_RSC
   [`st:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    S2N_HMAC_INIT_ALGT; `kb:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `read (memory :> bytes(ka,kl)) s`;
    `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`; `cpf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_HMAC_INIT_UNWINDOW_TAC 0 112 THEN
  S2N_HMAC_INIT_EXPAND_STATE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The facts for the algorithms up to 6, and the end of a path: success,     *)
(* with the representation expanded and xor_pad zero (OK_TAC), or an error.  *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_MAIN_FACTS_TAC =
  SUBGOAL_THEN `val(alg:int32) <= 6` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(8 < val(alg:int32))`; `~(val(alg:int32) = 7)`;
                           `~(val(alg:int32) = 8)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `HL:num->num`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(SPEC `val(alg:int32)` S2N_HMAC_INIT_BLOCK_LE) THEN
  ASSUME_TAC(SPEC `val(alg:int32)` S2N_HMAC_INIT_WB) THEN
  SUBGOAL_THEN
   `0 < s2n_hmac_block_gcc13_O2(val(alg:int32)) /\
    ~(word(s2n_hmac_block_gcc13_O2(val(alg:int32))):int32 = word 0) /\
    ~(2 EXP 64 <= LENGTH([]:byte list) +
                  s2n_hmac_block_gcc13_O2(val(alg:int32)))`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `val(alg:int32)` S2N_HMAC_INIT_BLOCK_ZX) THEN
    MP_TAC(SPEC `val(alg:int32)` S2N_HMAC_INIT_WB) THEN
    REWRITE_TAC[GSYM VAL_EQ_0; LENGTH; ADD_CLAUSES] THEN
    MP_TAC(SPEC `val(alg:int32)` S2N_HMAC_INIT_BLOCK_LE) THEN
    SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `204`] S2N_HMAC_INIT_SP_NZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    REWRITE_TAC[];
    DISCH_TAC];;

let S2N_HMAC_INIT_OK_TAC =
  DISJ1_TAC THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [MATCH_MP_TAC S2N_HMAC_INIT_ZERO128 THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    S2N_HMAC_INIT_HFRAME_TAC THEN NO_TAC;
    REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
                s2n_hmac_ctxs_gcc13_O2; S2N_HMAC_INIT_HASH_STATE_ALT] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_READY_TAC];;

(* A failure: the contexts of the hash states are still contexts, along     *)
(* the frames of the calls                                                   *)

let S2N_HMAC_INIT_FAIL_TAC =
  S2N_HMAC_INIT_TRANSFER_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_HFRAME_TAC;;

let S2N_HMAC_INIT_END_TAC =
  S2N_HMAC_INIT_FINAL_TAC
   (ASM_REWRITE_TAC[] THEN
    FIRST [S2N_HMAC_INIT_OK_TAC THEN NO_TAC;
           DISJ2_TAC THEN S2N_HMAC_INIT_FAIL_TAC THEN NO_TAC;
           CONV_TAC WORD_REDUCE_CONV THEN S2N_HMAC_INIT_FAIL_TAC THEN NO_TAC;
           S2N_HMAC_INIT_FAIL_TAC THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let cs = layout "s2n_calculate_stacktrace",
           (fun k -> S2N_HMAC_INIT_CS [`pc:num`; `read X30 s`] k) in
  let bs = layout "s2n_hmac_hash_block_size",
           S2N_HMAC_INIT_LEAFCALL_TAC S2N_HMAC_INIT_BSC in
  let run subs =
    S2N_HMAC_INIT_RUN_TAC (S2N_HMAC_INIT_GCC13_O2_EXEC, subs, []) in
  let subs =
   [cs; bs;
    layout "s2n_hmac_xor_pad_size",
      S2N_HMAC_INIT_LEAFCALL_TAC S2N_HMAC_INIT_XPC;
    layout "s2n_hmac_hash_alg", S2N_HMAC_INIT_LEAFCALL_TAC S2N_HMAC_INIT_HAC;
    layout "s2n_hash_digest_size_fn",
      S2N_HMAC_INIT_LEAFCALL_TAC S2N_HMAC_INIT_DSC;
    layout "s2n_hash_init", S2N_HMAC_INIT_HI_TAC;
    215452, S2N_HMAC_INIT_KEY_CALL_TAC;
    215496, S2N_HMAC_INIT_L1_TAC;
    215564, S2N_HMAC_INIT_L2_TAC;
    layout "s2n_hash_update", S2N_HMAC_INIT_HU_TAC;
    layout "s2n_hmac_reset", S2N_HMAC_INIT_RS_TAC] in
  let le6 = ASSUME `val(word_zx(x1:int64):int32) <= 6` in
  let branches =
   [WORD_ZX_ZX_32_64; S2N_HMAC_INIT_HI 128; S2N_HMAC_INIT_HI 64;
    S2N_HMAC_INIT_HI 1; S2N_HMAC_INIT_BLOCK_ZX; S2N_HMAC_INIT_WB;
    MP (SPEC S2N_HMAC_INIT_ALGT S2N_HMAC_INIT_DS) le6;
    MP (SPEC `word_zx(x1:int64):int32` S2N_HMAC_INIT_SSL) le6] in
  S2N_HMAC_INIT_INTRO_TAC THEN
  (* A NULL state *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_PREP_TAC THEN run [cs] THEN
    S2N_HMAC_INIT_FINAL_TAC (ASM_REWRITE_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_INIT_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [4; 12; 14; 16; 72; 128; 184; 240] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  SUBGOAL_THEN `~(val(st:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* An algorithm above 8 *)
  ASM_CASES_TAC `8 < val(alg:int32)` THENL
   [ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_PREP_TAC THEN run [cs; bs] THEN
    S2N_HMAC_INIT_FINAL_TAC S2N_HMAC_INIT_FAIL_TAC;
    ALL_TAC] THEN
  (* The algorithms up to 6, with or without an AWS-LC object *)
  S2N_HMAC_INIT_MAIN_FACTS_TAC THEN
  ASM_CASES_TAC
   `~(val(alg:int32) = 0) /\ (mds:num->int64)(val(alg:int32)) = word 0` THEN
  ASM_REWRITE_TAC[] THEN S2N_HMAC_INIT_PREP_TAC THEN
  S2N_HMAC_INIT_DRIVE_TAC (run subs) branches THEN S2N_HMAC_INIT_END_TAC);;
