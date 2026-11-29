(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_pkey_evp_sign_spec.ml. The paths are         *)
(* simulated with S2N_RUN_TAC: the calls of the AWS-LC functions through     *)
(* their PLT stubs with their contracts (a handler per function, which      *)
(* splits on the result and carries the facts about the decoders from one    *)
(* contents of AWS-LC's region to the next), the calls of s2n_hash_digest,   *)
(* s2n_hash_digest_size and s2n_hash_alg_to_evp_md with their theorems for  *)
(* the stack pointer of the call (REBASE, as in s2n_hash_digest_proof.ml),   *)
(* and the code of s2n_libcrypto_is_awslc_fips, s2n_is_in_fips_mode and     *)
(* s2n_hash_use_custom_md5_sha1, which is simulated. The cases of the        *)
(* signature algorithm and of the FIPS mode are split before the             *)
(* simulation. The change of AWS-LC's region is composed along the path in a *)
(* running evp_sign_frame fact for the context made and the digest context   *)
(* of the state, and the context made, freed at the end, leaves no trace.    *)
(* The stack region has the symbolic size sk + 224 (the frame tactics are    *)
(* copies of those of s2n_hash_digest_proof.ml).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_sign_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_pkey_evp_sign"; "s2n_libcrypto_is_awslc_fips";
    "s2n_is_in_fips_mode"; "s2n_hash_use_custom_md5_sha1";
    "plt_tls_get_addr"; "plt_EVP_PKEY_CTX_new"; "plt_EVP_PKEY_CTX_free";
    "plt_EVP_PKEY_sign_init"; "plt_EVP_PKEY_sign";
    "plt_EVP_PKEY_CTX_set_signature_md"; "plt_EVP_PKEY_CTX_set_rsa_padding";
    "plt_EVP_PKEY_CTX_set_rsa_pss_saltlen"; "plt_EVP_MD_CTX_set_pkey_ctx";
    "plt_EVP_DigestSignFinal"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path, with the stack regions of the form        *)
(* (word_sub stackpointer (word sk),sk + k) (copies of the tactics of        *)
(* s2n_hash_digest_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_PES_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_PES_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_PES_CONTAINED_TAC");;

let S2N_PES_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_PES_CONTAINED_TAC in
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

let S2N_PES_SUBSUMED_TAC =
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
      | _ -> S2N_PES_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PES_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PES_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The stack: the theorem of a callee for the stack pointer                  *)
(* word_add stackpointer (word k) (REBASE); the facts about its stack region *)
(* from those about the caller's (SUBSTACK); the frame of the caller above   *)
(* it (STACK); the window of sk bytes of the AWS-LC functions, called with   *)
(* the stack pointer word_add stackpointer (word j) (WINDOW); and that the   *)
(* addresses in the region are not NULL (NZ, since (word 0,1) is apart from  *)
(* the region).                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_PES_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_PES_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_PES_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_PES_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_PES_FLIP (MATCH_MP S2N_PES_SUBREGION
                         (CONJ (S2N_PES_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_PES_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_PES_STACK_BOUND = prove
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

let S2N_PES_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_PES_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

let S2N_PES_WINDOW = prove
 (`!(sp:int64) sk j k b l.
     j <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,l)
     ==> nonoverlapping (word_sub (word_add sp (word j)) (word sk),sk) (b,l)`,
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

let S2N_PES_WINDOW_TAC j k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
                                    (mk_small_numeral j) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral k] S2N_PES_WINDOW) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun t -> try ASSUME_TAC(MATCH_MP th t) with Failure _ ->
                          ALL_TAC) ths);;

(* A slot (word_add sp (word i),l) of the frame, inside the region of size   *)
(* sk + k, is apart from the window of the AWS-LC functions called at        *)
(* word_add sp (word j) with j <= i.                                         *)

let S2N_PES_SLOT = prove
 (`!(sp:int64) sk j i l k.
     sk + k <= 2 EXP 64 /\ j <= i /\ i + l <= k
     ==> nonoverlapping (word_add sp (word i),l)
                        (word_sub (word_add sp (word j)) (word sk),sk)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_add sp (word j):int64,k - j)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_add sp (word i)) (word_add sp (word j)):int64 =
      word(i - j)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`i - j:num`; `i - j:num`]
             (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC ALLOC_STACK_DISJOINT THEN ASM_ARITH_TAC]);;

let S2N_PES_INSIDE = prove
 (`!(sp:int64) sk i l k.
     i + l <= k
     ==> contained (word_add sp (word i),l) (word_sub sp (word sk),sk + k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add sp (word i)) (word_sub sp (word sk)):int64 =
    word(sk + i)`] THEN
  MP_TAC(REWRITE_RULE[LE_REFL]
   (ISPECL [`sk + i:num`; `sk + i:num`]
           (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

let S2N_PES_NZ = prove
 (`!(sp:int64) sk i k.
     i < k /\ nonoverlapping (word_sub sp (word sk),sk + k) (word 0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word i):int64,1) (word 0,1)`
   MP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PES_INSIDE THEN ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[TAUT `(p ==> ~q) <=> (q ==> ~p)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                VAL_WORD_0; NOT_FORALL_THM; NOT_IMP] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN ARITH_TAC]);;

let S2N_PES_FRAME_PART = prove
 (`!(sp:int64) k i l b n.
     nonoverlapping (sp,k) (b,n) /\ i + l <= k
     ==> nonoverlapping (word_add sp (word i),l) (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sp:int64,k:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word_add sp (word i)) sp:int64 = word i`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Small facts: the conditions of the branches on the signature algorithm   *)
(* (CMP with 226; SUB 224 then CMP with 1 and LS) and on the results, the    *)
(* digest sizes, the zero extensions of the size and of the length.          *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_PSS = prove
 (`!x:int32. val(word_sub x (word 224)) <= 1 <=>
             val x = 224 \/ val x = 225`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_PES_SIZES_LE = prove
 (`!alg. alg <= 8 ==> EL alg s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  REWRITE_TAC[ARITH_RULE `alg <= 8 <=> alg < 9`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PES_VAL_ALG = prove
 (`!alg. alg <= 8 ==> val(word alg:int32) = alg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC);;

let S2N_PES_ZX_BYTE = prove
 (`!n. n <= 64 ==> word_zx(word n:byte):int32 = word n /\
                   val(word_zx(word n:byte):int64) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `n <= 64` THEN ARITH_TAC);;

let S2N_PES_ZX_LEN = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
                           DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PES_ZX32 = prove
 (`!y:int32. val(word_zx y:int64) = val y`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decoders along a path. A call with the frame evp_sign_frame ... m1 p  *)
(* q m2 keeps the facts scv m1 x = v for x not p and the relations          *)
(* mdr m1 x a bs for x not q (x not NULL); a call of the digest group has an *)
(* evp_md_ctx_frame, which is one with p NULL. The running frame             *)
(* evp_sign_frame pkv scv mdr ko m r ctx mi from the initial contents m is   *)
(* extended by each call (STEP).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_KEEP_SCV = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 p q m2 x v.
        evp_sign_frame pkv scv mdr ko m1 p q m2 /\ scv m1 x = v /\
        ~(x = word 0) /\ ~(x = p)
        ==> scv m2 x = v`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let S2N_PES_KEEP_MDR = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m1 p q m2 x a bs.
        evp_sign_frame pkv scv mdr ko m1 p q m2 /\ mdr m1 x a bs /\
        ~(x = word 0) /\ ~(x = q)
        ==> mdr m2 x a bs`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let S2N_PES_STEP = prove
 (`!(pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) m0 m1 m2 p q p' q'.
        evp_sign_frame pkv scv mdr ko m0 p q m1 /\
        evp_sign_frame pkv scv mdr ko m1 p' q' m2 /\
        (p' = word 0 \/ p' = p) /\ (q' = word 0 \/ q' = q)
        ==> evp_sign_frame pkv scv mdr ko m0 p q m2`,
  REWRITE_TAC[evp_sign_frame] THEN MESON_TAC[]);;

let S2N_PES_FRAMES_TAC =
  (* The evp_md_ctx_frame facts of the digest group as sign frames *)
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    MAP_EVERY (fun (_,th) ->
      match strip_comb(concl th) with
        Const("evp_md_ctx_frame",_),_ ->
          let th' = MATCH_MP EVP_SIGN_FRAME_OF_MD_CTX_FRAME th in
          if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      | _ -> ALL_TAC) asl);;

let s2n_pes_frames asl =
  mapfilter (fun (_,th) ->
    match strip_comb(concl th) with
      Const("evp_sign_frame",_),[_;_;_;_;m1;p;q;m2] -> (m1,p,q,m2,th)
    | _ -> fail()) asl;;

(* The facts about scv and mdr at contents m1 carried to m2 by the frames.   *)

let S2N_PES_PROPAGATE_TAC =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let nz x = mem (mk_neg(mk_eq(x,`word 0:int64`))) cs in
    let frames = s2n_pes_frames asl in
    let news = flat(map (fun (m1,p,q,m2,fth) ->
      mapfilter (fun (_,th) ->
        let c = concl th in
        match c with
          Comb(Comb(Const("=",_),Comb(Comb(Var("scv",_),m1'),x)),v)
            when m1' = m1 && x <> p && nz x ->
              let tgt = mk_eq(mk_comb(mk_comb(rator(rator(lhs c)),m2),x),v) in
              if mem tgt cs then fail() else
              MATCH_MP S2N_PES_KEEP_SCV
               (CONJ fth (CONJ th
                 (CONJ (ASSUME(mk_neg(mk_eq(x,`word 0:int64`))))
                       (if p = `word 0:int64`
                        then ASSUME(mk_neg(mk_eq(x,p)))
                        else ASSUME(mk_neg(mk_eq(x,p)))))))
        | _ ->
          (match strip_comb c with
             Var("mdr",_),[m1';x;a;bs] when m1' = m1 && x <> q && nz x ->
               let tgt = list_mk_comb(fst(strip_comb c),[m2;x;a;bs]) in
               if mem tgt cs then fail() else
               MATCH_MP S2N_PES_KEEP_MDR
                (CONJ fth (CONJ th
                  (CONJ (ASSUME(mk_neg(mk_eq(x,`word 0:int64`))))
                        (ASSUME(mk_neg(mk_eq(x,q)))))))
           | _ -> fail())) asl) frames) in
    MAP_EVERY (fun th ->
      let hs = hyp th in
      if forall (fun h -> mem h cs) hs then ASSUME_TAC th
      else ALL_TAC) news);;

(* The composed frame from the initial contents m0 to mf, for the context p  *)
(* made and the digest context q of the state, along the chain of the        *)
(* frames of the calls.                                                      *)

let S2N_PES_COMPOSE asl m0 p q mf =
  let frames = s2n_pes_frames asl in
  let disj p' p =
    if p' = `word 0:int64` then DISJ1 (REFL p') (mk_eq(p',p))
    else if p' = p then DISJ2 (mk_eq(p',`word 0:int64`)) (REFL p')
    else failwith "S2N_PES_COMPOSE" in
  let refl = match frames with
      (_,_,_,_,fth)::_ ->
        let fs = snd(strip_comb(concl fth)) in
        ISPECL [el 0 fs; el 1 fs; el 2 fs; el 3 fs; m0; p; q]
               EVP_SIGN_FRAME_REFL
    | [] -> failwith "S2N_PES_COMPOSE: no frames" in
  let rec go th cur =
    if cur = mf then th else
    let (_,p',q',m2,fth) = find (fun (m1,_,_,_,_) -> m1 = cur) frames in
    let th' = MATCH_MP S2N_PES_STEP
                (CONJ th (CONJ fth (CONJ (disj p' p) (disj q' q)))) in
    go th' m2 in
  go refl m0;;

(* ------------------------------------------------------------------------- *)
(* The calls of the AWS-LC functions through their PLT stubs (the first      *)
(* instruction of the stub at step k): the contract with the label, at the   *)
(* arguments that mk_ilist gives in the state of the call (as terms in s).   *)
(* Its side conditions are shown with NONOVERLAPPING_TAC, the facts about    *)
(* the decoders, and the existential of a pkey context.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_SIDE_TAC =
  let is_dec t = can (find_term (fun u ->
    match u with Var("scv",_) -> true | Var("mdr",_) -> true
               | Const("SOME",_) -> true | _ -> false)) t in
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    NONOVERLAPPING_TAC;
    W(fun (asl,w) ->
      if is_dec w then
        ASM_REWRITE_TAC[option_INJ; option_DISTINCT; EVP_SIGN_CTX_INJ] THEN
        MESON_TAC[]
      else (print_string "S2N_PES_SIDE_TAC: "; print_term w;
            print_newline(); FAIL_TAC "S2N_PES_SIDE_TAC"))];;

let S2N_PES_CONTRACT_SIM_TAC execth contract_th ilist0 n =
  let sname' = "s"^string_of_int n in
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  MP_TAC(SPECL ilist contract_th) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE] THEN
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if is_imp w && is_imp(lhand w) then
      ANTS_TAC THENL [S2N_PES_SIDE_TAC; ALL_TAC]
    else ALL_TAC) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  TRY(ASM_REWRITE_TAC[C_ARGUMENTS] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC);;

(* The contents of AWS-LC's region in the state sN, and the value of the     *)
(* pkey context x in contents mi                                             *)

let s2n_pes_ka n (asl,w) =
  let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,
                   mk_var("s"^string_of_int n,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let s2n_pes_scv mi x (asl,w) =
  let t = mk_comb(mk_comb(`scv:num->int64->evp_sign_ctx option`,mi),x) in
  let vs = mapfilter (fun (_,th) ->
    let c = concl th in
    if is_eq c && lhs c = t && is_comb(rhs c) && is_const(rator(rhs c)) &&
       fst(dest_const(rator(rhs c))) = "SOME" then rand(rhs c)
    else fail()) asl in
  try find (fun v -> not(is_var v)) vs with Failure _ -> hd vs;;

let s2n_pes_x0 k (asl,w) =
  let lt = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = lt) asl)));;

let S2N_PES_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let S2N_PES_CALL_TAC ex label mk_ilist k =
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  W(fun g ->
    let ilist = mk_ilist (k + 3) g in
    REMOVE_THEN label (fun th ->
      S2N_PES_CONTRACT_SIM_TAC ex th ilist n THEN LABEL_TAC label th)) THEN
  S2N_PES_FRAMES_TAC THEN S2N_PES_PROPAGATE_TAC;;

(* Two facts scv mi x = SOME a and scv mi x = SOME b with a variable b: b is *)
(* replaced by a everywhere.                                                 *)

let S2N_PES_UNIFY_TAC =
  let step (asl,w as g) =
    let fs = mapfilter (fun (_,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("=",_),Comb(Comb(Var("scv",_),mi),x)),
             Comb(Const("SOME",_),v)) -> (mi,x,v,th)
      | _ -> fail()) asl in
    let pairs = flat(map (fun (m1,x1,a,th1) ->
      mapfilter (fun (m2,x2,b,th2) ->
        if m1 = m2 && x1 = x2 && a <> b && is_var b && not(is_var a)
        then (th1,th2) else fail()) fs) fs) in
    match pairs with
      (th1,th2)::_ ->
        let eth = REWRITE_RULE[option_INJ] (TRANS (SYM th2) th1) in
        SUBST_ALL_TAC eth g
    | [] -> failwith "S2N_PES_UNIFY_TAC" in
  REPEAT step;;

(* The result of an int call in sN: split on its being 1, with the           *)
(* implications of the postcondition resolved in that case.                  *)

let S2N_PES_INT_RESULT_TAC n =
  W(fun g ->
    let r = s2n_pes_x0 n g in
    let t = mk_eq(mk_comb(`word_zx:int64->int32`,r),`word 1:int32`) in
    ASM_CASES_TAC t THENL
     [S2N_PES_RESOLVE_TAC THEN S2N_PES_PROPAGATE_TAC THEN S2N_PES_UNIFY_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* More small facts: the branch on ML-DSA (226), the comparison of the       *)
(* digest size with 64, the branch on RSA-PSS (SUB 224, CMP with 1, LS),     *)
(* bit 0 of the FIPS byte, the zero extensions of bytes and the digest       *)
(* sizes that are not 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_EQ226 = prove
 (`!x:int32. x = word 226 <=> val x = 226`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PES_HI64 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 64:int32`] S2N_WORD_HI_LEMMA));;

let S2N_PES_NC1 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 1:int32`] NOCARRY_WORD_SUB));;

let S2N_PES_PSS2 = prove
 (`!x:int32. ~(1 <= val(word_sub x (word 224)) /\
               ~(word_sub x (word 224) = word 1)) <=>
             val x = 224 \/ val x = 225`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_PES_PSS] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_1] THEN ARITH_TAC);;

let S2N_PES_BIT0 = prove
 (`!x:byte. bit 0 (word_zx x:N word) <=> bit 0 x`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_ZX] THEN
  REWRITE_TAC[LT_NZ; DIMINDEX_NONZERO]);;

let S2N_PES_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_PES_ZXZX = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN MATCH_MP_TAC S2N_PES_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PES_SIZES_NZ = prove
 (`!alg. alg <= 8 /\ ~(alg = 0)
         ==> ~(EL alg s2n_hash_digest_sizes_gcc13_O2 = 0)`,
  REWRITE_TAC[ARITH_RULE `alg <= 8 <=> alg < 9`; IMP_CONJ] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* The length of a signature that fits the 32-bit size, as a 64-bit word,   *)
(* and the bytes of a prefix of a region, determined by those of the region *)

let S2N_PES_VAL_LEN = prove
 (`!l (x:int32). l <= val x ==> val(word l:int64) = l /\ ~(val x < l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `l <= val(x:int32)` THEN ARITH_TAC;
    UNDISCH_TAC `l <= val(x:int32)` THEN ARITH_TAC]);;

let S2N_PES_PREFIX = prove
 (`!(a:int64) n l s s'.
     l <= n /\ read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(a,l)) s' = read (memory :> bytes(a,l)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MIN n l = l` (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM READ_BYTES_MOD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorems of the image callees for this use: s2n_hash_digest_size and  *)
(* s2n_hash_alg_to_evp_md for an algorithm of at most 8 (and a non-NULL     *)
(* output), and s2n_hash_digest for a ready state with an algorithm, the     *)
(* digest of s2n's length HL alg = n into a buffer of n bytes, with its      *)
(* postcondition merged over the XOF and the other algorithms and the ko of  *)
(* the digest group the keys, the pkey contexts and ko (HD_COR), for the     *)
(* stack pointer of the call (HD).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_DS =
  let th0 = S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th0)) in
  let th = SPEC_ALL th0 in
  let a1 = `~(out:int64 = word 0)` and a2 = `~(8 < val(alg:int32))` in
  GENL vs (REWRITE_RULE[IMP_IMP]
   (DISCH a1 (DISCH a2 (REWRITE_RULE[ASSUME a1; ASSUME a2] th))));;

let S2N_PES_MD =
  let th0 = S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th0)) in
  let th = SPEC_ALL th0 in
  let a2 = `~(8 < val(alg:int32))` in
  GENL vs (DISCH a2 (REWRITE_RULE[ASSUME a2] th));;

let S2N_PES_HD_COR =
  let ty = `:(int64->num option)#(int64->evp_sign_ctx option)#K` in
  let th0 =
    INST_TYPE [ty,`:K`] S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`T`,`ready:bool`] (SPEC_ALL th0) in
  let ant,ens = dest_imp(concl th1) in
  let q = rand(rator ens) in
  let q' = `\s. read PC s = returnaddress /\
             ((read X0 s = word 0 /\
               read (memory :> bytelist(out,n)) s =
               (H:num->byte list->byte list) alg bs /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg F [] s /\
                    evp_md_ctx_frame (mdr:num->int64->num->byte list->bool)
                      (ko:num->(int64->num option)#
                              (int64->evp_sign_ctx option)#K)
                      m ctx m') \/
              (read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
               word S2N_ERR_HASH_DIGEST_FAILED /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    mdr m' ctx 0 [] /\
                    evp_md_ctx_frame mdr ko m ctx m'))` in
  let hyps = `~(st:int64 = word 0) /\ ~(out:int64 = word 0) /\ ~(alg = 0) /\
              (HL:num->num) alg = n /\
              EL alg s2n_hash_digest_sizes_gcc13_O2 = n /\
              val(size:int32) = n /\ ~(size = word 0)` in
  let ens' = mk_comb(mk_comb(rator(rator ens),q'),rand ens) in
  let goal = mk_imp(mk_conj(hyps,ant),ens') in
  let fv = frees goal in
  let vs = map (fun nm -> find (fun v -> fst(dest_var v) = nm) fv)
   ["st"; "out"; "size"; "ctx"; "alg"; "bs"; "mds"; "H"; "HL"; "m"; "n";
    "pc"; "returnaddress"; "stackpointer"; "tga"; "mdf"; "szf"; "fnf"; "xff";
    "sk"; "ka"; "kl"; "mdr"; "ko"; "tlsb"; "ea"; "el"; "ev"] in
  if length vs <> length fv then failwith "S2N_PES_HD_COR: variables" else
  let th = prove(goal,
    STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC q THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC th1 THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[LT_REFL] THEN
    ASM_CASES_TAC `alg = 8` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MESON_TAC[]) in
  GENL vs th;;

let S2N_PES_HD =
  S2N_PES_REBASE 96 (REWRITE_RULE[s2n_hash_state_gcc13_O2] S2N_PES_HD_COR);;

(* ------------------------------------------------------------------------- *)
(* The handlers of S2N_RUN_TAC for the calls, by the step k after the bl.    *)
(* ------------------------------------------------------------------------- *)

let s2n_pes_ctxv n g =
  let mi = s2n_pes_ka n g and r = s2n_pes_x0 n g in
  (mi, r, s2n_pes_scv mi r g);;

(* read W s = v for a 32-bit register W in the state sv, from its X value   *)

let S2N_PES_WFACT_TAC sv w v =
  let tm = mk_eq(list_mk_comb(
    `read:(armstate,int32)component->armstate->int32`,[w;sv]),v) in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_PES_ZXZX] THEN
    CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
    ALL_TAC];;

let S2N_PES_NEW_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "new"
    (fun n g -> [`epk:int64`; `k:num`; s2n_pes_ka n g; `read SP s`;
                 `read X30 s`]) k THEN
  W(fun g ->
    let r = s2n_pes_x0 (k + 4) g in
    ASM_CASES_TAC (mk_eq(r,`word 0:int64`)) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC;
      S2N_PES_RESOLVE_TAC THEN
      W(fun (asl,w) ->
        let fresh = snd(find (fun (_,th) ->
          match concl th with
            Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,Comb(Const("~",_),
              b))))) -> (match strip_comb b with
                           Var("mdr",_),[_;x;_;_] -> x = r | _ -> false)
          | _ -> false) asl) in
        let init = snd(find (fun (_,th) ->
          concl th = `(mdr:num->int64->num->byte list->bool) m ctx 0 []`)
          asl) in
        SUBGOAL_THEN (mk_neg(mk_eq(`ctx:int64`,r))) ASSUME_TAC THENL
         [MESON_TAC[fresh; init]; ALL_TAC] THEN
        SUBGOAL_THEN (mk_neg(mk_eq(r,`ctx:int64`))) ASSUME_TAC THENL
         [MESON_TAC[fresh; init]; ALL_TAC]) THEN
      S2N_PES_PROPAGATE_TAC]);;

let S2N_PES_INIT_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "init"
    (fun n g -> let mi,r,v = s2n_pes_ctxv n g in
                [r; v; mi; `read SP s`; `read X30 s`]) k THEN
  S2N_PES_INT_RESULT_TAC (k + 4);;

let S2N_PES_FREE_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "free"
    (fun n g -> let mi = s2n_pes_ka n g and r = s2n_pes_x0 n g in
                [r; mi; `read SP s`; `read X30 s`]) k THEN
  S2N_PES_RESOLVE_TAC;;

let S2N_PES_DS_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PES_WFACT_TAC sv `W0` `word alg:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC,
    S2N_PES_DS)
   [`word alg:int32`; `read X1 s`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_PES_MD_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PES_WFACT_TAC sv `W0` `word alg:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC,
    S2N_PES_MD)
   [`word alg:int32`; `mds:num->int64`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_PES_HD_CALL_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PES_WFACT_TAC sv `W2` `word n:int32` THEN
  W(fun g ->
    let mi = s2n_pes_ka (k - 1) g in
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC,
      S2N_PES_HD)
     [`st:int64`; `read X1 s`; `word n:int32`; `ctx:int64`; `alg:num`;
      `bs:byte list`; `mds:num->int64`; `H:num->byte list->byte list`;
      `HL:num->num`; mi; `n:num`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
      `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
      `mdr:num->int64->num->byte list->bool`;
      `\m:num. (pkv:num->int64->num option) m,
               (scv:num->int64->evp_sign_ctx option) m,(ko:num->K) m`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) || is_conj(concl th)))) THEN
  S2N_PES_FRAMES_TAC THEN S2N_PES_PROPAGATE_TAC;;

(* After a signing call: the length of the signature (it fits the size of   *)
(* the blob), its bytes at sd as a bytes fact, and these kept for the later  *)
(* states as a fact about the bytes sgb of the whole space at sd (SAVE).     *)

let S2N_PES_LEN_TAC =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_binary "<=" c &&
         (match lhand c with
            Comb(Const("LENGTH",_),t) ->
              can (find_term (fun u -> match u with
                     Var("SIGN",_) -> true | _ -> false)) t
          | _ -> false)
      then th else fail()) asl in
    MAP_EVERY (fun th ->
      let th' = REWRITE_RULE[S2N_PES_ZX32] th in
      ASSUME_TAC th' THEN
      STRIP_ASSUME_TAC(MATCH_MP S2N_PES_VAL_LEN th')) ths);;

let S2N_PES_BYTES_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
           Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),
             Comb(Comb(Const(",",_),a),l)))),sv)),v)
        when a = `sd:int64` ->
          ASSUME_TAC(CONJUNCT2(EQ_MP
            (ISPECL [a; v; l; sv] READ_BYTELIST_EQ_BYTES) th))
    | _ -> NO_TAC));;

let S2N_PES_SAVE_TAC n =
  let sv = mk_var("s"^string_of_int n,`:armstate`) in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
             Comb(Comb(Const(":>",_),_),Comb(Const("bytes",_),
               Comb(Comb(Const(",",_),a),l)))),sv')),v)
          when a = `sd:int64` && sv' = sv && l <> `val(ssz:int32)` ->
            (l,v,th)
      | _ -> fail()) asl in
    match facts with
      [] -> ALL_TAC
    | (l,v,th)::_ ->
        let rd = `read (memory :> bytes(sd:int64,val(ssz:int32)))` in
        let bt = mk_comb(rd,sv) in
        let sv' = `s':armstate` in
        let lt = mk_comb(rator(lhs(concl th)),sv') in
        let goal = mk_forall(sv',mk_imp(mk_eq(mk_comb(rd,sv'),`sgb:num`),
                                        mk_eq(lt,v))) in
        ABBREV_TAC(mk_eq(`sgb:num`,bt)) THEN
        SUBGOAL_THEN goal ASSUME_TAC THENL
         [X_GEN_TAC sv' THEN DISCH_TAC THEN
          TRANS_TAC EQ_TRANS (lhs(concl th)) THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC S2N_PES_PREFIX THEN
            EXISTS_TAC `val(ssz:int32)` THEN ASM_REWRITE_TAC[];
            ACCEPT_TAC th];
          ALL_TAC]);;

let S2N_PES_SIGN_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "sign"
    (fun n g -> let mi,r,v = s2n_pes_ctxv n g in
                [r; v; `read X1 s`; `read X2 s`;
                 `read (memory :> bytes64 (word_add stackpointer (word 152)))
                       s`;
                 `read X3 s`; `read X4 s`;
                 `(H:num->byte list->byte list) alg bs`;
                 mi; `read SP s`; `read X30 s`]) k THEN
  S2N_PES_INT_RESULT_TAC (k + 4) THEN S2N_PES_LEN_TAC THEN
  S2N_PES_BYTES_TAC THEN S2N_PES_SAVE_TAC (k + 4);;

(* The settings of the context; for those of an int in w1, read W1 first   *)

let S2N_PES_SET_CALL_TAC label arg k =
  let ex = S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC in
  let wtac = if type_of arg = `:int32` then
               S2N_PES_WFACT_TAC (mk_var("s"^string_of_int(k + 3),
                                         `:armstate`)) `W1` arg
             else ALL_TAC in
  let n = k + 4 in
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN wtac THEN
  W(fun g ->
    let mi,r,v = s2n_pes_ctxv (k + 3) g in
    let _,args = strip_comb v in
    let ilist = [r] @ args @ [arg; mi; `read SP s`; `read X30 s`] in
    REMOVE_THEN label (fun th ->
      S2N_PES_CONTRACT_SIM_TAC ex th ilist n THEN LABEL_TAC label th)) THEN
  S2N_PES_FRAMES_TAC THEN S2N_PES_PROPAGATE_TAC THEN
  S2N_PES_INT_RESULT_TAC (k + 4);;

(* Attaching the context to the digest context keeps all its relations      *)

let S2N_PES_KEEP_REL_TAC =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let imps = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
          Comb(Comb(Const("==>",_),l),r))))) ->
          (match strip_comb l with
             Var("mdr",_),_ -> th | _ -> fail())
      | _ -> fail()) asl in
    let rels = mapfilter (fun (_,th) ->
      match strip_comb(concl th) with
        Var("mdr",_),[_;_;_;_] -> th | _ -> fail()) asl in
    let news = flat(map (fun imp ->
      mapfilter (fun rel ->
        let th = MATCH_MP imp rel in
        if mem (concl th) cs then fail() else th) rels) imps) in
    MAP_EVERY ASSUME_TAC news);;

let S2N_PES_ATTACH_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "attach"
    (fun n g -> [`read X0 s`; `read X1 s`; s2n_pes_ka n g; `read SP s`;
                 `read X30 s`]) k THEN
  S2N_PES_KEEP_REL_TAC;;

let S2N_PES_DSF_CALL_TAC k =
  S2N_PES_CALL_TAC S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC "dsf"
    (fun n g -> let mi = s2n_pes_ka n g in
                let r = rhs(concl(snd(find (fun (_,th) ->
                  let c = concl th in
                  is_eq c && (match lhs c with
                     Comb(Comb(Var("mpc",_),mi'),x) ->
                       mi' = mi && x = `ctx:int64`
                   | _ -> false)) (fst g)))) in
                [`ctx:int64`; r; s2n_pes_scv mi r g; `read X1 s`;
                 `read X2 s`;
                 `read (memory :> bytes64 (word_add stackpointer (word 160)))
                       s`;
                 `alg:num`; `bs:byte list`; mi; `read SP s`;
                 `read X30 s`]) k THEN
  S2N_PES_INT_RESULT_TAC (k + 4) THEN S2N_PES_LEN_TAC THEN
  S2N_PES_BYTES_TAC THEN S2N_PES_SAVE_TAC (k + 4);;

(* ------------------------------------------------------------------------- *)
(* The simulation of the paths: S2N_RUN_TAC with the handlers, and the       *)
(* branches it stops at resolved by S2N_PC_TAC with the facts above.         *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_RUN_TAC =
  let ex = S2N_PKEY_EVP_SIGN_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_CTX_new", S2N_PES_NEW_CALL_TAC;
    layout "plt_EVP_PKEY_sign_init", S2N_PES_INIT_CALL_TAC;
    layout "plt_EVP_PKEY_CTX_free", S2N_PES_FREE_CALL_TAC;
    layout "s2n_hash_digest_size_fn", S2N_PES_DS_CALL_TAC;
    layout "s2n_hash_alg_to_evp_md", S2N_PES_MD_CALL_TAC;
    layout "s2n_hash_digest", S2N_PES_HD_CALL_TAC;
    layout "plt_EVP_PKEY_sign", S2N_PES_SIGN_CALL_TAC;
    layout "plt_EVP_PKEY_CTX_set_signature_md",
      S2N_PES_SET_CALL_TAC "md" `alg:num`;
    layout "plt_EVP_PKEY_CTX_set_rsa_padding",
      S2N_PES_SET_CALL_TAC "pad" `word 6:int32`;
    layout "plt_EVP_PKEY_CTX_set_rsa_pss_saltlen",
      S2N_PES_SET_CALL_TAC "salt" `word 0xffffffff:int32`;
    layout "plt_EVP_MD_CTX_set_pkey_ctx", S2N_PES_ATTACH_CALL_TAC;
    layout "plt_EVP_DigestSignFinal", S2N_PES_DSF_CALL_TAC]);;

let S2N_PES_PC_TAC =
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0; S2N_PES_EQ226;
             WORD_ZX_ZX_32_64; S2N_PES_HI64; S2N_PES_NC1; NOCARRY_WORD_SUB;
             S2N_PES_PSS2; S2N_PES_BIT0];;

let s2n_pes_pc_is_cond (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`, rand w) in
  try is_cond(rhs(concl(snd(find (fun (_,th) ->
        is_eq(concl th) && lhs(concl th) = pct) asl))))
  with Failure _ -> false;;

let rec S2N_PES_LOOP_TAC g =
  (S2N_PES_RUN_TAC THEN W(fun g' ->
     if s2n_pes_pc_is_cond g' then
       S2N_PES_PC_TAC THEN W(fun g'' ->
         if s2n_pes_pc_is_cond g'' then FAIL_TAC "S2N_PES_LOOP_TAC"
         else S2N_PES_LOOP_TAC)
     else ALL_TAC)) g;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, and the postcondition with the contents of  *)
(* AWS-LC's region at the end, the composed frame (with the context made and *)
(* freed removed), the relation of the digest context, the signature for    *)
(* the success and the error code for the failures.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PES_SUCCESS_TAC =
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let sgs = mapfilter (fun (_,th) ->
      let c = concl th in
      let c = if is_forall c then rand(snd(dest_forall c)) else c in
      match c with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
             Comb(Comb(Const(":>",_),_),Comb(Const("bytes",_),
               Comb(Comb(Const(",",_),a),l)))),_)),
             Comb(Const("num_of_bytelist",_),v))
          when a = `sd:int64` -> v
      | _ -> fail()) asl in
    let sg = hd sgs in
    let rnd = rand sg in
    EXISTS_TAC sg THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    ASM_SIMP_TAC[S2N_PES_ZX_LEN] THEN
    EXISTS_TAC rnd THEN
    REWRITE_TAC[s2n_pkey_evp_sign_ctx_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[]);;

let S2N_PES_POST_TAC =
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  W(fun (asl,w) ->
    let conjs = conjuncts w in
    let fr = find (fun t -> match strip_comb t with
                     Const("evp_sign_frame",_),_ -> true | _ -> false) conjs in
    let mf = last(snd(strip_comb fr)) in
    let fth =
      try S2N_PES_COMPOSE asl `m:num` `word 0:int64` `ctx:int64` mf
      with Failure _ ->
        let frames = s2n_pes_frames asl in
        let ps = filter (fun p -> p <> `word 0:int64`)
                  (map (fun (_,p,_,_,_) -> p) frames) in
        let r = hd ps in
        let cth = S2N_PES_COMPOSE asl `m:num` r `ctx:int64` mf in
        let n0 = snd(find (fun (_,th) -> concl th =
          mk_eq(mk_comb(mk_comb(`scv:num->int64->evp_sign_ctx option`,
                                `m:num`),r),`NONE:evp_sign_ctx option`)) asl)
        and n1 = snd(find (fun (_,th) -> concl th =
          mk_eq(mk_comb(mk_comb(`scv:num->int64->evp_sign_ctx option`,mf),r),
                `NONE:evp_sign_ctx option`)) asl) in
        MATCH_MP EVP_SIGN_FRAME_TEMP (CONJ cth (CONJ n0 n1)) in
    ASM_REWRITE_TAC[fth; MEM] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
    TRY S2N_PES_SUCCESS_TAC);;

let S2N_PES_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_PES_ZX_LEN] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_PES_FRAME_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         S2N_PES_POST_TAC THEN NO_TAC];;

(* In FIPS mode, for an algorithm other than ML-DSA, alg is at most 7       *)

let S2N_PES_ALG7_TAC =
  SUBGOAL_THEN `alg <= 7` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_imp(concl th) && rand(concl th) = `alg <= 7`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The flip of the facts about the stack region with it on the right, so    *)
(* that ALLOC_STACK_TAC splits them too                                      *)

let S2N_PES_FLIP_STACK_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          let th' = S2N_PES_FLIP th in
          if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      | _ -> ALL_TAC) asl);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let start_tac =
    ASM_REWRITE_TAC[] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `sig_alg:int32` `x1:int64` in
  (* The facts about the algorithm and s2n's length n of its digests *)
  let arith_tac =
    MP_TAC(SPEC `alg:num` S2N_PES_VAL_ALG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(8 < val(word alg:int32))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `1 <= alg` ASSUME_TAC THENL
     [UNDISCH_TAC `~(alg = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `alg:num` S2N_PES_SIZES_LE) THEN
    MP_TAC(SPEC `alg:num` S2N_PES_SIZES_NZ) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `n = EL alg s2n_hash_digest_sizes_gcc13_O2` THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(SPEC `n:num` S2N_PES_ZX_BYTE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `n <= 64` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(word n:int32 = word 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(64 < n)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_zx(word n:int32):int64) = n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_PES_ZX32]; ALL_TAC] THEN
    (* the buffer of the digest, n bytes at stackpointer + 160 *)
    MP_TAC(SPECL [`stackpointer:int64`; `224`; `160`; `n:num`; `ka:int64`;
                  `kl:num`] S2N_PES_FRAME_PART) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n <= 64` THEN ARITH_TAC;
      DISCH_TAC] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (word_add stackpointer (word 160):int64,64)
          (word_sub (word_add stackpointer (word 96)) (word sk),sk)`
      then ASSUME_TAC(MATCH_MP S2N_PES_SUBREGION
                       (CONJ th (ASSUME `n <= 64`)))
      else NO_TAC) in
  let path_tac = S2N_PES_LOOP_TAC THEN S2N_PES_FINAL_TAC in
  MAP_EVERY X_GEN_TAC
   [`pkey:int64`; `sig_alg:int32`; `st:int64`; `sig:int64`; `epk:int64`;
    `k:num`; `ctx:int64`; `alg:num`; `bs:byte list`; `sd:int64`;
    `ssz:int32`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`;
    `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 224 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `cff:int64`;
    `sif:int64`; `sgf:int64`; `smf:int64`; `spf:int64`; `slf:int64`;
    `mpf:int64`; `dsf:int64`; `mdf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `pkv:num->int64->num option`; `scv:num->int64->evp_sign_ctx option`;
    `mpc:num->int64->int64`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; s2n_hash_state_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let l = ref rest in
    let take (name,def) =
      let c,r = CONJ_PAIR !l in l := r;
      LABEL_TAC name (REWRITE_RULE[def] c) in
    let labels = MAP_EVERY take
      ["new",evp_pkey_ctx_new_sign_contract;
       "free",evp_pkey_ctx_free_sign_contract;
       "init",evp_pkey_sign_init_contract;
       "sign",evp_pkey_sign_contract;
       "md",evp_pkey_ctx_set_signature_md_contract;
       "pad",evp_pkey_ctx_set_rsa_padding_contract;
       "salt",evp_pkey_ctx_set_rsa_pss_saltlen_contract;
       "attach",evp_md_ctx_set_pkey_ctx_contract;
       "dsf",evp_digestsignfinal_contract] in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    labels THEN STRIP_ASSUME_TAC !l) THEN
  (* The stack: its parts, the frame above the region of s2n_hash_digest,   *)
  (* the window of AWS-LC, the slots of the frame and their facts           *)
  S2N_PES_FLIP_STACK_TAC THEN ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 224):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 96):int64)`
   ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `224`; `word pc:int64`;
                `libs2n_size:num`] S2N_PES_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  S2N_PES_STACK_TAC 224 96 THEN S2N_PES_SUBSTACK_TAC 224 96 THEN
  S2N_PES_WINDOW_TAC 96 224 THEN
  MAP_EVERY (fun (i,l) ->
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `96`; mk_small_numeral i;
                  mk_small_numeral l; `224`] S2N_PES_SLOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC])
   [152,8; 160,64; 160,8] THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral i;
                  `224`] S2N_PES_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC])
   [151; 152; 160] THEN
  ASSUME_TAC(ISPEC `ssz:int32` S2N_PES_ZX32) THEN
  MAP_EVERY (fun (i,l,r) ->
    MP_TAC(SPECL [`stackpointer:int64`; `224`; mk_small_numeral i;
                  mk_small_numeral l; fst(dest_pair r); snd(dest_pair r)]
                 S2N_PES_FRAME_PART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC;
                    DISCH_THEN(fun th -> ASSUME_TAC th THEN
                                         ASSUME_TAC(S2N_PES_FLIP th))])
   [152,8,`sd:int64,val(ssz:int32)`; 160,8,`sd:int64,val(ssz:int32)`;
    152,8,`ka:int64,kl:num`; 160,8,`ka:int64,kl:num`;
    152,8,`ea:int64,el:num`; 160,8,`ea:int64,el:num`] THEN
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let win = `word_sub (word_add stackpointer (word 96)) (word sk):int64,
               sk` in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) when a = win || b = win ->
          let th' = S2N_PES_FLIP th in
          if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      | _ -> ALL_TAC) asl) THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  (* A NULL key of AWS-LC, on which the frame depends *)
  ASM_CASES_TAC `epk:int64 = word 0` THENL
   [start_tac THEN path_tac; ALL_TAC] THEN
  S2N_PES_RESOLVE_TAC THEN start_tac THEN arith_tac THEN
  (* ML-DSA, RSA-PSS and the FIPS mode *)
  ASM_CASES_TAC `val(word_zx(x1:int64):int32) = 226` THENL
   [path_tac; ALL_TAC] THEN
  ASM_CASES_TAC
   `val(word_zx(x1:int64):int32) = 224 \/ val(word_zx(x1:int64):int32) = 225`
  THEN ASM_CASES_TAC `bit 0 (fips:byte)` THEN
  W(fun (asl,w) ->
    if mem `bit 0 (fips:byte)` (map (concl o snd) asl)
    then S2N_PES_ALG7_TAC else ALL_TAC) THEN
  path_tac);;
