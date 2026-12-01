(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_digest_spec.ml: the call of              *)
(* s2n_hmac_state_validate, whose error path ends the function for a NULL    *)
(* state; then, with the representation of the state expanded at the start   *)
(* (with the relations of its hash states as implications, HASH_STATE_ALT),  *)
(* the paths for the algorithm 0 (substituted, with digests of no bytes) and *)
(* for the others (with s2n's length of the digests abbreviated to dn): the  *)
(* call of s2n_hash_digest on inner (REBASE: its stack region is at the      *)
(* bottom of the region of the statement), of s2n_hash_copy on outer and     *)
(* s2n_hash_update on outer (REBASE2, windows 48 and 16 bytes above the      *)
(* bottom), and the tail call of s2n_hash_digest on outer (REBASE2, a window *)
(* 64 bytes above the bottom), split just before it on whether the size is   *)
(* s2n's length of the digests. Facts about the regions of the digests in    *)
(* the forms of the callees' preconditions are proved before the simulation  *)
(* (NOV_TAC), and that a NULL output cannot come with a size (OUTNULL_TAC).  *)
(* At the end the relations of the other contexts are carried over the       *)
(* frames of the calls (TRANSFER_TAC), the frames are combined (FRAME_CHAIN) *)
(* and the digest is the HMAC of RFC 2104 (TLS_HMAC). The stack is handled   *)
(* as in s2n_hash_reset_proof.ml (the helpers are copies of those there).    *)
(*                                                                           *)
(* On a failure the hash states still have their implementations and         *)
(* contexts (FAIL_TAC, FAILS_TAC), with the frames of the calls up to it     *)
(* (FAIL_FRAME_TAC); the copy into outer uses the statement of s2n_hash_copy *)
(* of s2n_hmac_reset_spec.ml, by which a failed copy keeps the               *)
(* implementation of outer.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_DIGEST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_digest"; "s2n_hmac_state_validate"; "s2n_hash_state_validate";
    "s2n_hash_digest"; "s2n_evp_hash_digest"; "s2n_hash_digest_size_fn";
    "s2n_hash_copy"; "s2n_evp_hash_copy"; "s2n_hash_update";
    "s2n_evp_hash_update"; "plt_tls_get_addr"; "plt_EVP_MD_CTX_md";
    "plt_EVP_MD_CTX_size"; "plt_EVP_DigestFinal_ex";
    "plt_EVP_DigestFinalXOF"; "plt_EVP_MD_CTX_copy_ex";
    "plt_EVP_DigestUpdate"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_DIGEST_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_DIGEST_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_DIGEST_CONTAINED_TAC");;

let S2N_HMAC_DIGEST_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_DIGEST_CONTAINED_TAC in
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

let S2N_HMAC_DIGEST_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_DIGEST_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_DIGEST_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_DIGEST_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_DIGEST_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_DIGEST_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_DIGEST_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_DIGEST_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_DIGEST_FLIP (MATCH_MP S2N_HMAC_DIGEST_SUBREGION
                         (CONJ (S2N_HMAC_DIGEST_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HMAC_DIGEST_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_DIGEST_STACK_BOUND = prove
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

let S2N_HMAC_DIGEST_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_DIGEST_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_DIGEST_STACK_ABOVE) THEN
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

let S2N_HMAC_DIGEST_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HMAC_DIGEST_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HMAC_DIGEST_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_HMAC_DIGEST_GWINDOW = prove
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

let S2N_HMAC_DIGEST_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HMAC_DIGEST_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HMAC_DIGEST_FLIP (MATCH_MP th (S2N_HMAC_DIGEST_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_HMAC_DIGEST_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_HMAC_DIGEST_STACK_ABOVE) THEN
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

let S2N_HMAC_DIGEST_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HMAC_DIGEST_OUT_NZ = prove
 (`!(a:int64) n. nonoverlapping (a,n) (word 0,1) /\ ~(n = 0)
                 ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`] S2N_HMAC_DIGEST_NONZERO) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The representation of a hash state with its relations as implications     *)
(* instead of a conditional, which the rewriting of the simulation keeps     *)
(* intact for a symbolic algorithm.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_HASH_STATE_ALT = prove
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
(* Lengths: s2n's lengths of the digests, the block sizes, the pads, the     *)
(* zero extensions of the digest_size byte, and the HMAC of the algorithm 0  *)
(* (no bytes) and of the others (TLS_HMAC).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SIZES_LE = prove
 (`!alg. alg <= 6 ==> EL alg s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  REWRITE_TAC[ARITH_RULE `alg <= 6 <=> alg < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HMAC_DIGEST_EL0 = prove
 (`EL 0 s2n_hash_digest_sizes_gcc13_O2 = 0`,
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let S2N_HMAC_DIGEST_ZX8 = prove
 (`!n. n < 256 ==> word_zx(word n:byte):int32 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 256 ==> n < 4294967296`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN]);;

let S2N_HMAC_DIGEST_VALW = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_HMAC_DIGEST_BLOCK = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg = 64 \/
         s2n_hmac_block_gcc13_O2 alg = 128`,
  REWRITE_TAC[s2n_hmac_block_gcc13_O2] THEN MESON_TAC[]);;

let S2N_HMAC_DIGEST_BLOCK_LE = prove
 (`!alg. s2n_hmac_block_gcc13_O2 alg <= 128`,
  GEN_TAC THEN DISJ_CASES_TAC(SPEC `alg:num` S2N_HMAC_DIGEST_BLOCK) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HMAC_DIGEST_LENGTH_IPAD = prove
 (`!H alg key. LENGTH(s2n_hmac_ipad_gcc13_O2 H alg key) =
               LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                                   (s2n_hmac_block_gcc13_O2 alg) key)`,
  REWRITE_TAC[s2n_hmac_ipad_gcc13_O2; LENGTH_MAP]);;

let S2N_HMAC_DIGEST_IS_KEYLEN th =
  is_eq(concl th) &&
  (match lhand(concl th) with
     Comb(Const("LENGTH",_),
          Comb(Comb(Comb(Const("tls_hmac_key",_),_),_),_)) -> true
   | _ -> false);;

let S2N_HMAC_DIGEST_LENGTH_OPAD = prove
 (`!H alg key. LENGTH(s2n_hmac_opad_gcc13_O2 H alg key) =
               LENGTH(tls_hmac_key (s2n_hmac_hash_gcc13_O2 H alg)
                                   (s2n_hmac_block_gcc13_O2 alg) key)`,
  REWRITE_TAC[s2n_hmac_opad_gcc13_O2; LENGTH_MAP]);;

let S2N_HMAC_DIGEST_NONE = prove
 (`!B k t. tls_hmac (\m:byte list. []:byte list) B k t = []`,
  REWRITE_TAC[tls_hmac]);;

let S2N_HMAC_DIGEST_HASH0 = prove
 (`!H:num->byte list->byte list. s2n_hmac_hash_gcc13_O2 H 0 = (\m. [])`,
  REWRITE_TAC[s2n_hmac_hash_gcc13_O2]);;

let S2N_HMAC_DIGEST_TLS_HMAC = prove
 (`!H alg key msg.
     ~(alg = 0)
     ==> tls_hmac (s2n_hmac_hash_gcc13_O2 H alg)
                  (s2n_hmac_block_gcc13_O2 alg) key msg =
         H alg (APPEND (s2n_hmac_opad_gcc13_O2 H alg key)
                       (H alg (APPEND (s2n_hmac_ipad_gcc13_O2 H alg key)
                                      msg)))`,
  SIMP_TAC[tls_hmac; s2n_hmac_hash_gcc13_O2; s2n_hmac_ipad_gcc13_O2;
           s2n_hmac_opad_gcc13_O2]);;

let S2N_HMAC_DIGEST_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,val(word 0:int32))) s = []`,
  REWRITE_TAC[VAL_WORD_0; READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_HMAC_DIGEST_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* ------------------------------------------------------------------------- *)
(* Relations of contexts carried over the frames of calls on other contexts  *)
(* (for each evp_md_ctx_frame mdr ko m p m', from mdr m q a bs, or an        *)
(* implication with it, for a q different from p, the same in m'), and four  *)
(* frames as one.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_IMP_TRANSFER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q a bs
    (P:bool) R.
     evp_md_ctx_frame mdr ko m p m' /\ ~(q = p) /\
     (P ==> mdr m q a bs /\ R)
     ==> (P ==> mdr m' q a bs /\ R)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_HMAC_DIGEST_TRANSFER_TAC =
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
                 let th' = MATCH_MP S2N_HMAC_DIGEST_IMP_TRANSFER
                             (CONJ fr (CONJ nth th)) in
                 if exists (fun t -> concl t = concl th') ths then fail()
                 else th'
             | _ -> fail())
          else fail()) ths) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

let S2N_HMAC_DIGEST_FRAME_CHAIN = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 m3 m4 p q.
     evp_md_ctx_frame mdr ko m p m1 /\ evp_md_ctx_frame mdr ko m1 q m2 /\
     evp_md_ctx_frame mdr ko m2 q m3 /\ evp_md_ctx_frame mdr ko m3 q m4
     ==> s2n_hmac_frame mdr ko m [p; q] m4`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

let S2N_HMAC_DIGEST_FRAME_POST_TAC =
  W(fun (asl,w) ->
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,(p,b))
      | _ -> fail()) asl in
    let rec chain m =
      try let (p,b) = assoc m frs in (p,b)::chain b with Failure _ -> [] in
    let l = chain `m:num` in
    let ms = map snd l in
    MATCH_MP_TAC S2N_HMAC_DIGEST_FRAME_CHAIN THEN
    MAP_EVERY EXISTS_TAC (butlast ms) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts proved before the simulation: nonoverlapping facts (or lists of     *)
(* them) in the forms of the callees' preconditions (NOV_TAC), the number of *)
(* bytes absorbed by outer cannot overflow (OPAD_OVF_TAC), and a NULL output *)
(* cannot come with a size (OUTNULL_TAC); the assumptions split.             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_NOV_TAC tms =
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
     ALL_TAC]) tms;;

let S2N_HMAC_DIGEST_OPADT algt =
  list_mk_comb(`s2n_hmac_opad_gcc13_O2`,
               [`H:num->byte list->byte list`; algt; `key:byte list`]);;

let S2N_HMAC_DIGEST_IPADT algt =
  list_mk_comb(`s2n_hmac_ipad_gcc13_O2`,
               [`H:num->byte list->byte list`; algt; `key:byte list`]);;

let S2N_HMAC_DIGEST_OPAD_OVF_TAC algt dt =
  FIRST_ASSUM((fun kl ->
    SUBGOAL_THEN (mk_neg(mk_binop `(<=):num->num->bool` `2 EXP 64`
       (mk_binop `(+):num->num->num`
          (mk_comb(`LENGTH:byte list->num`,S2N_HMAC_DIGEST_OPADT algt)) dt)))
     ASSUME_TAC THENL
     [REWRITE_TAC[S2N_HMAC_DIGEST_LENGTH_OPAD; kl; VAL_WORD_0] THEN
      MP_TAC(SPEC algt S2N_HMAC_DIGEST_BLOCK_LE) THEN
      ASM_ARITH_TAC;
      ALL_TAC]) o check S2N_HMAC_DIGEST_IS_KEYLEN);;

let S2N_HMAC_DIGEST_OUTNULL_TAC =
  SUBGOAL_THEN `~(~(word_zx(x2:int64):int32 = word 0) /\ out:int64 = word 0)`
   ASSUME_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM] THEN
    ASM_CASES_TAC `word_zx(x2:int64):int32 = word 0` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HMAC_DIGEST_OUT_NZ THEN
    EXISTS_TAC `val(word_zx(x2:int64):int32)` THEN
    ASM_REWRITE_TAC[VAL_EQ_0];
    ALL_TAC];;

let S2N_HMAC_DIGEST_SPLIT_TAC =
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)));;

(* The size argument W2 of a call as t                                       *)

let S2N_HMAC_DIGEST_W2_TAC k t =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (mk_eq(mk_comb(`read W2`,s),t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(MATCH_MP_TAC S2N_HMAC_DIGEST_ZX8 THEN ASM_ARITH_TAC) THEN NO_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, an error result (on an early failure for    *)
(* either case of the size), or the success case of the postcondition with   *)
(* the representation expanded (POST_TAC).                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_POST_TAC =
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              S2N_HMAC_DIGEST_HASH_STATE_ALT; LENGTH] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
           DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_SIMP_TAC[S2N_HMAC_DIGEST_TLS_HMAC; S2N_HMAC_DIGEST_NONE;
               S2N_HMAC_DIGEST_HASH0; S2N_HMAC_DIGEST_BYTELIST_0; LENGTH] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_DIGEST_FRAME_POST_TAC THEN NO_TAC;
         EXISTS_TAC `F` THEN ASM_REWRITE_TAC[LENGTH] THEN NO_TAC;
         ALL_TAC];;

(* A failure: the contexts of the hash states are still contexts, with only *)
(* the contexts of inner and outer changed, along the frames of the calls    *)
(* (FAIL_FRAME_TAC); before the tail call the size is not split on           *)
(* (FAILS_TAC)                                                               *)

let S2N_HMAC_DIGEST_FRAME_STEP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 p ps.
     s2n_hmac_frame mdr ko m ps m1 /\ evp_md_ctx_frame mdr ko m1 p m2 /\
     MEM p ps
     ==> s2n_hmac_frame mdr ko m ps m2`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame] THEN MESON_TAC[]);;

let rec S2N_HMAC_DIGEST_FAIL_FRAME_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let m0 = el 2 args and mn = el 4 args in
  if mn = m0 then MATCH_ACCEPT_TAC S2N_HMAC_FRAME_REFL g else
  let fth = snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("evp_md_ctx_frame",_),[_;_;_;_;b]) -> b = mn
    | _ -> false) asl) in
  let fargs = snd(strip_comb(concl fth)) in
  (MATCH_MP_TAC S2N_HMAC_DIGEST_FRAME_STEP THEN
   MAP_EVERY EXISTS_TAC [el 2 fargs; el 3 fargs] THEN
   REPEAT CONJ_TAC THENL
    [S2N_HMAC_DIGEST_FAIL_FRAME_TAC; ACCEPT_TAC fth; REWRITE_TAC[MEM]]) g;;

let S2N_HMAC_DIGEST_FAIL_TAC =
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
  REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN S2N_HMAC_DIGEST_FAIL_FRAME_TAC;;

let S2N_HMAC_DIGEST_FAILS_TAC =
  FIRST [S2N_HMAC_DIGEST_FAIL_TAC THEN NO_TAC;
         DISJ2_TAC THEN S2N_HMAC_DIGEST_FAIL_TAC THEN NO_TAC;
         COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
         FIRST [S2N_HMAC_DIGEST_FAIL_TAC THEN NO_TAC;
                DISJ2_TAC THEN S2N_HMAC_DIGEST_FAIL_TAC THEN NO_TAC]];;

let S2N_HMAC_DIGEST_END_TAC =
  S2N_HMAC_DIGEST_TRANSFER_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HMAC_DIGEST_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         S2N_HMAC_DIGEST_POST_TAC THEN NO_TAC;
         DISJ1_TAC THEN S2N_HMAC_DIGEST_POST_TAC THEN NO_TAC;
         COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_HMAC_DIGEST_FAILS_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_DIGEST_GCC13_O2_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let alt th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                 (REWRITE_RULE[S2N_HMAC_DIGEST_HASH_STATE_ALT] th) in
  let sv = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and hd1 = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_DIGEST_REBASE 96
      (alt S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
  and hd2 = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_DIGEST_REBASE2 64 96
      (alt S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
  and hc = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_DIGEST_REBASE2 48 48
      (alt S2N_HMAC_RESET_HASH_COPY_GCC13_O2))
  and hu = S2N_SUBROUTINE_SIM_TAC (len, ex,
    S2N_HMAC_DIGEST_REBASE2 16 80
      (alt S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let state_value asl c s =
    let l = mk_comb(c,s) in
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl))) in
  let append = `APPEND:byte list->byte list->byte list` in
  (* s2n_hash_digest: on inner, at SP + 96, or the tail call on outer *)
  let hdig algt dnt d1t k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let sp = state_value asl `read SP:armstate->int64` s in
      if sp = `word_add stackpointer (word 96):int64` then
        S2N_HMAC_DIGEST_W2_TAC k (mk_comb(`word:num->int32`,dnt)) THEN
        hd1 [`read X0 s`; `read X1 s`; mk_comb(`word:num->int32`,dnt);
             `ictx:int64`; algt; `T`;
             mk_binop append (S2N_HMAC_DIGEST_IPADT algt) `msg:byte list`;
             `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
             `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
             `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
             `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
      else
        let eqt = mk_eq(`val(word_zx(x2:int64):int32)`,dnt) in
        S2N_HMAC_DIGEST_TRANSFER_TAC THEN
        S2N_HMAC_DIGEST_W2_TAC k `word_zx(x2:int64):int32` THEN
        S2N_HMAC_DIGEST_OUTNULL_TAC THEN
        ASM_CASES_TAC eqt THEN
        FIRST_ASSUM(fun th -> if concl th = eqt then
           RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
           else ALL_TAC) THEN
        hd2 [`read X0 s`; `read X1 s`; `word_zx(x2:int64):int32`;
             `octx:int64`; algt; `T`;
             mk_binop append (S2N_HMAC_DIGEST_OPADT algt) d1t;
             `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
             `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
             `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
             `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) in
  (* s2n_hash_copy of outer_just_key into outer *)
  let hcopy algt k =
    S2N_HMAC_DIGEST_TRANSFER_TAC THEN
    hc [`read X0 s`; `read X1 s`; `word(pc + data_s2n_evp_hash):int64`;
        `octx:int64`; `okctx:int64`; algt; `T`;
        S2N_HMAC_DIGEST_OPADT algt; `mds:num->int64`;
        `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
        `stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`;
        `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
        `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  (* s2n_hash_update of outer with the digest of inner *)
  let hupd algt dnt d1t k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    S2N_HMAC_DIGEST_TRANSFER_TAC THEN
    S2N_HMAC_DIGEST_W2_TAC k (mk_comb(`word:num->int32`,dnt)) THEN
    (if d1t = `[]:byte list` then
       ASSUME_TAC(SPECL [`word_add (st:int64) (word 368)`; s]
                    S2N_HMAC_DIGEST_BYTELIST0) THEN
       ASSUME_TAC(SPECL [`word_add (st:int64) (word 368)`; s]
                    S2N_HMAC_DIGEST_BYTELIST_0)
     else ALL_TAC) THEN
    hu [`read X0 s`; `read X1 s`; mk_comb(`word:num->int32`,dnt); d1t;
        `octx:int64`; algt; `T`; S2N_HMAC_DIGEST_OPADT algt;
        `mds:num->int64`; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
        `read X30 s`; `stackpointer:int64`; `tga:int64`; `mdf:int64`;
        `duf:int64`; `sk:num`; `ka:int64`; `kl:num`;
        `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k in
  let run algt dnt d1t = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_state_validate",
     (fun k -> sv [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k);
     layout "s2n_hash_digest", hdig algt dnt d1t;
     layout "s2n_hash_copy", hcopy algt;
     layout "s2n_hash_update", hupd algt dnt d1t]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 160):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HMAC_DIGEST_STACK_TAC 160 96 THEN
    S2N_HMAC_DIGEST_SUBSTACK_TAC 160 96 THEN
    S2N_HMAC_DIGEST_GWINDOW_TAC 48 48 160 THEN
    S2N_HMAC_DIGEST_ABOVE2_TAC 48 48 160 THEN
    S2N_HMAC_DIGEST_GWINDOW_TAC 16 80 160 THEN
    S2N_HMAC_DIGEST_ABOVE2_TAC 16 80 160 THEN
    S2N_HMAC_DIGEST_GWINDOW_TAC 64 96 160 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64` in
  (* The regions of the output in the forms of the tail call *)
  let nov_out =
   [`nonoverlapping (word_sub (word_add (stackpointer:int64) (word 64))
                              (word sk),sk + 96)
                    (out:int64,val(word_zx(x2:int64):int32))`;
    `nonoverlapping (out:int64,val(word_zx(x2:int64):int32))
                    (word_add (st:int64) (word 128),56)`;
    `ALL (nonoverlapping (out:int64,val(word_zx(x2:int64):int32)))
         [word pc,846976; word (pc + 1016080),205832; ea:int64,el;
          ka:int64,kl; word_add (st:int64) (word 128),56]`] in
  (* and of digest_pad *)
  let nov_pad =
   [`nonoverlapping (word_sub (stackpointer:int64) (word sk),sk + 96)
                    (word_add (st:int64) (word 368),dn)`;
    `ALL (nonoverlapping (word_add (st:int64) (word 368),dn))
         [word pc,846976; word (pc + 1016080),205832; ea:int64,el;
          ka:int64,kl; word_add st (word 16),56]`;
    `nonoverlapping (word_add (st:int64) (word 368),dn) (ka:int64,kl)`;
    `nonoverlapping (word_sub (word_add (stackpointer:int64) (word 16))
                              (word sk),sk + 80)
                    (word_add (st:int64) (word 368),dn)`] in
  (* The algorithm 0, substituted *)
  let alg0_tac =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `alg = 0`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_HMAC_DIGEST_EL0]) THEN
    S2N_HMAC_DIGEST_SPLIT_TAC THEN
    S2N_HMAC_DIGEST_NOV_TAC nov_out THEN
    S2N_HMAC_DIGEST_OPAD_OVF_TAC `0` `val(word 0:int32)` THEN
    ASSUME_TAC(INST_TYPE [`:32`,`:N`] VAL_WORD_0) THEN
    ASSUME_TAC S2N_HMAC_DIGEST_EL0 THEN
    run `0` `0` `[]:byte list` THEN S2N_HMAC_DIGEST_END_TAC in
  (* The other algorithms, with dn s2n's length of their digests *)
  let algnz_tac =
    FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                          ASSUME_TAC th) THEN
    S2N_HMAC_DIGEST_SPLIT_TAC THEN
    MP_TAC(SPEC `alg:num` S2N_HMAC_DIGEST_SIZES_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `dn = EL alg s2n_hash_digest_sizes_gcc13_O2` THEN
    SUBGOAL_THEN `val(word dn:int32) = dn` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HMAC_DIGEST_VALW THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(dn < dn) /\ ~(alg = 8)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LT_REFL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    S2N_HMAC_DIGEST_NOV_TAC (nov_pad @ nov_out) THEN
    S2N_HMAC_DIGEST_OPAD_OVF_TAC `alg:num` `dn:num` THEN
    run `alg:num` `dn:num`
     `H (alg:num) (APPEND (s2n_hmac_ipad_gcc13_O2 H alg key) msg):byte list`
    THEN S2N_HMAC_DIGEST_END_TAC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `out:int64`; `size:int32`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `alg:num`; `key:byte list`; `msg:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `cpf:int64`; `duf:int64`; `sk:num`;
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
   [ASM_REWRITE_TAC[] THEN prep THEN run `alg:num` `0` `[]:byte list` THEN
    S2N_HMAC_DIGEST_END_TAC;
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
                 S2N_HMAC_DIGEST_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 128; 184; 368] THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; S2N_HMAC_DIGEST_HASH_STATE_ALT] THEN
  prep THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    REWRITE_RULE[LENGTH]) THEN
  ASM_CASES_TAC `alg = 0` THENL [alg0_tac; algnz_tac]);;
