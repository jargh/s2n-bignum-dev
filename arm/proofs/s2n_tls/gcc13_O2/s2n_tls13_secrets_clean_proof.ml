(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_secrets_clean_spec.ml: the case of a    *)
(* protocol version of TLS 1.2 or below (the branch resolved with HI33), and *)
(* otherwise for each of the two PRFs (so that the digest length is a        *)
(* numeral) the four calls of s2n_hmac_digest_size and s2n_blob_zero with    *)
(* their theorems specialized to the numerals (SPEC_RULE, with the length    *)
(* zeroed MAX hl 0 evaluated). The generic helpers are copies of those of    *)
(* s2n_derive_secret_without_context_proof.ml, with the prefix S2N_TSC_.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_clean_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_SECRETS_CLEAN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_secrets_clean"];;


(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TSC_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TSC_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TSC_CONTAINED_TAC");;

let S2N_TSC_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TSC_CONTAINED_TAC in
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

let S2N_TSC_SUBSUMED_TAC =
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
      | _ -> S2N_TSC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TSC_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TSC_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TSC_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TSC_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TSC_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TSC_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TSC_FLIP (MATCH_MP S2N_TSC_SUBREGION
                         (CONJ (S2N_TSC_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TSC_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TSC_STACK_BOUND = prove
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

let S2N_TSC_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TSC_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TSC_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* A callee theorem specialized to numerals for some of its variables, with  *)
(* val of numerals, the tables of digest lengths and the comparisons of      *)
(* numerals evaluated (leaving 2 EXP 64 alone); addresses in the writable    *)
(* data of the library are not NULL; the fact read wr s = v for a 32-bit     *)
(* register, and the substitution of a 32-bit argument.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_SPEC_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th1 in
  let th3 = REWRITE_RULE[s2n_hmac_digest_sizes_gcc13_O2;
                         s2n_hash_digest_sizes_gcc13_O2] th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV EL_CONV THENC
                      DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_LT_CONV ORELSEC
                                 NUM_LE_CONV ORELSEC NUM_EQ_CONV) THENC
                      DEPTH_CONV WORD_RED_CONV) th3 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th4);;

let S2N_TSC_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_TSC_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_TSC_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_TSC_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_TSC_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_TSC_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TSC_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_TSC_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TSC_WARG_TAC r w x =
  SUBGOAL_THEN (mk_eq(w,mk_comb(`word_zx:int64->int32`,x)))
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = r)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, the stack pointer, the contents of AWS-LC's *)
(* region (KA) and the result.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_KA_TAC =
  (REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
   NO_TAC) ORELSE
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let s = rand(lhand c1) in
    let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
    let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                               lhand(concl th) = ka) asl))) in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL]);;

let S2N_TSC_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TSC_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TSC_KA_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The test of the protocol version (a byte, zero-extended): the condition   *)
(* HI of the comparison with 33, as the simulation states it.                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSC_ZXV8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 256 ==> x < 4294967296 /\ x < 18446744073709551616`]);;

let S2N_TSC_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The calls, for the PRF a with digests of hl bytes.                        *)
(* ------------------------------------------------------------------------- *)

(* A zero 64-bit word as two zero 32-bit words (the size and allocated size *)
(* of the blob of the frame, before the size is stored)                      *)

let S2N_TSC_ZERO64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 4))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  CONV_TAC WORD_BLAST);;

let S2N_TSC_ZSPLIT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let t = mk_eq(mk_comb(`read (memory :> bytes64
                             (word_add stackpointer (word 96)))`,s),
                  `word 0:int64`) in
    FIRST_ASSUM(fun th ->
      if concl th = t
      then STRIP_ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV
             NORMALIZE_RELATIVE_ADDRESS_CONV) (MATCH_MP S2N_TSC_ZERO64 th))
      else NO_TAC));;

let S2N_TSC_HDS_TH a =
  S2N_TSC_SPEC_RULE ["alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TSC_BZ_TH hl =
  CONV_RULE(DEPTH_CONV(REWR_CONV MAX THENC
                       RATOR_CONV(LAND_CONV NUM_LE_CONV) THENC
                       GEN_REWRITE_CONV I [COND_CLAUSES]))
   (S2N_TSC_SPEC_RULE ["size",mk_comb(`word:num->int32`,mk_small_numeral hl);
                      "allocated",`word 0:int32`]
     S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TSC_RUN_TAC a hl =
  let ex = S2N_TLS13_SECRETS_CLEAN_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let hds = S2N_TSC_HDS_TH a and bz = S2N_TSC_BZ_TH hl in
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  S2N_RUN_TAC (ex,
   [layout "s2n_hmac_digest_size_fn",
    (fun k -> S2N_TSC_WREG_TAC `read W0` (w32 a) THEN
              TRY S2N_TSC_ZSPLIT_TAC THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,hds)
               [`read X1 s`; `pc:num`; `read X30 s`;
                `word_add stackpointer (word 32):int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_blob_zero",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (lth,ex,bz)
               [`word_add stackpointer (word 88):int64`;
                `read (memory :> bytes64 (word_add stackpointer (word 88))) s`;
                `pc:num`; `read X30 s`;
                `word_add stackpointer (word 32):int64`; `tga:int64`;
                `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                `ev:num`] k)]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TSC_SPNONZERO_TAC 112 [87; 88] THEN
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`;
                    mk_small_numeral k] S2N_TSC_NONZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                      DISCH_TAC]) [184; 232; 280; 328] THEN
    SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(sec:int64) = 0) /\
                  ~(val(cs:int64) = 0)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let run a hl =
    prep THEN S2N_TSC_RUN_TAC a hl THEN
    S2N_PC_TAC[S2N_TSC_HI33; S2N_TSC_ZXV8] THEN
    S2N_TSC_RUN_TAC a hl THEN S2N_TSC_END_TAC in
  let alg_tac =
    CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
    REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `ver:byte`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
  FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC
   (REWRITE_RULE[th] (ISPEC `alg:int32` (GSYM WORD_VAL)))) THEN
  alg_tac THEN
  ASM_CASES_TAC `33 < val(ver:byte)` THEN ASM_REWRITE_TAC[] THENL
   [run 4 32; run 4 32; run 5 48; run 5 48]);;
