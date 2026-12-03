(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_reset_hash_state_spec.ml, as that   *)
(* of s2n_handshake_copy_hash_state_proof.ml: the cases of NULL pointers and *)
(* of the algorithm, decided by the theorem of                               *)
(* s2n_handshake_get_hash_state_ptr_spec.ml, and the reset with the theorem  *)
(* of s2n_hash_reset_spec.ml (REBASE, for its stack region) with the state   *)
(* expanded into its fields, after a split on the condition of its error     *)
(* when AWS-LC has no object for the algorithm; each path is simulated with  *)
(* S2N_RUN_TAC until the return. Then the lemma for the contract that        *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml states for the         *)
(* function (SHRRT_CONTRACT below).                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_reset_hash_state_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_spec.ml";;

let S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_reset_hash_state"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions, and the leaves of a frame with it    *)
(* (these helpers are copies of those of                                     *)
(* s2n_handshake_copy_hash_state_proof.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_HRH_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HRH_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HRH_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HRH_CONTAINED_TAC");;

let S2N_HRH_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HRH_CONTAINED_TAC in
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
(* assumption) and R subsumed by the frame of the statement.                 *)

let S2N_HRH_SUBSUMED_TAC =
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
      | _ -> S2N_HRH_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HRH_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HRH_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)
(* (REBASE), and the facts about that region from those about the caller's  *)
(* larger one (SUBSTACK_TAC), with SUBREGION and FLIP.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HRH_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HRH_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HRH_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HRH_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HRH_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HRH_FLIP (MATCH_MP S2N_HRH_SUBREGION
                         (CONJ (S2N_HRH_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HRH_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HRH_STACK_BOUND = prove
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

let S2N_HRH_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HRH_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HRH_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HRH_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HRH_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HRH_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HRH_PC_COND g then
          (S2N_HRH_PC_TAC ths THEN
           (fun g' -> if S2N_HRH_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_HRH_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HRH_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64] THEN
         CONV_TAC NUM_REDUCE_CONV THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof. The callees are called with the stack pointer                  *)
(* stackpointer + 80, where stackpointer is the bottom of the 112 bytes      *)
(* above the window of sk bytes (WORD_FORALL_OFFSET_TAC); the pointer to the *)
(* state is returned in the frame at stackpointer + 104.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_EXEC in
  let ghsp = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `alg:int32`; `word_add stackpointer (word 104):int64`;
    `hs:int64`; `pc:num`; `read X30 s`;
    `word_add stackpointer (word 80):int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
  and hreset = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HRH_REBASE 80 (REWRITE_RULE[s2n_hash_state_gcc13_O2]
      S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
   [`word_add hs (word(56 * (val(alg:int32) - 1))):int64`; `ctx:int64`;
    `a:num`; `ready:bool`; `bs:byte list`; `mds:num->int64`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `rsf:int64`; `dif:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_handshake_get_hash_state_ptr", ghsp;
    layout "s2n_hash_reset", hreset]) in
  let path =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HRH_STACK_TAC 112 80 THEN S2N_HRH_SUBSTACK_TAC 112 80 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_HRH_RUN_TAC run [VAL_EQ_0] THEN S2N_HRH_END_TAC in
  (* An algorithm that is not 1 to 7 *)
  let inval_tac =
    SUBGOAL_THEN `val(alg:int32) = 0 \/ 7 < val alg` ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `alg:int32`; `hs:int64`; `ctx:int64`; `a:num`;
    `ready:bool`; `bs:byte list`; `mds:num->int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `rsf:int64`; `dif:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; s2n_hash_state_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path; ALL_TAC] THEN
  ASM_CASES_TAC `hs:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path; ALL_TAC] THEN
  ASM_CASES_TAC `1 <= val(alg:int32)` THENL [ALL_TAC; inval_tac] THEN
  ASM_CASES_TAC `val(alg:int32) <= 7` THENL [ALL_TAC; inval_tac] THEN
  (* The reset, split on the condition of its error for the algorithm a *)
  SUBGOAL_THEN `~(val(alg:int32) = 0 \/ 7 < val alg)` ASSUME_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `~(a = 0) /\ (mds:num->int64) a = word 0` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_server_hello_retry_recreate_transcript_spec.ml for    *)
(* the function (SHRRT_CONTRACT). For each algorithm alg from 1 to 7, the    *)
(* theorem for the state of alg in the handshake hashes, with the numbers    *)
(* for alg reduced (ALG_TH), is one step from the entry; the fields of the   *)
(* other states are apart from its frame, and their contexts keep their      *)
(* relations as they are not that of alg (STATE_FRAME), so that the          *)
(* handshake hashes are rebuilt after it.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HRH_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' st c
    a r bs s.
     evp_md_ctx_frame mdr ko m p m' /\ ~(c = p) /\
     s2n_hash_state_gcc13_O2 pc mds mdr m st c a r bs s
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st c a r bs s`,
  REWRITE_TAC[s2n_hash_state_gcc13_O2; evp_md_ctx_frame] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_HRH_STATE_REL = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st c a r bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st c a r bs s ==> mdr m c 0 []`,
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HRH_NONZERO = prove
 (`!(hs:int64) k n. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\
                (val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HRH_NUM_CONV =
  DEPTH_CONV(S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_SUB_CONV ORELSEC
             NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC NUM_EQ_CONV ORELSEC
             NUM_LE_CONV ORELSEC NUM_LT_CONV);;

let S2N_HRH_ALG_TH i =
  let th = S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let it = mk_small_numeral i in
  let ctxf = `ctx:num->int64` and bssf = `bss:num->byte list` in
  let theta =
    [mk_comb(`word:num->int32`,it),`alg:int32`;
     mk_comb(ctxf,it),`ctx:int64`; it,`a:num`; `T`,`ready:bool`;
     mk_comb(bssf,it),`bs:byte list`] in
  let vs' = filter (fun v -> not(mem v (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_HRH_NUM_CONV th1) in
  let vs'' = [`conn:int64`; `hs:int64`; ctxf; bssf] @
             filter (fun v -> not(mem v [`conn:int64`; `hs:int64`])) vs' in
  GENL vs'' th2;;

(* The fields of the states at s0 and their initial relations, keeping the   *)
(* representations of the states (for the step), and the different contexts *)
(* both ways round                                                           *)

let S2N_HRH_EXPAND_TAC =
  let is_state th = match strip_comb(concl th) with
      Const("s2n_hash_state_gcc13_O2",_),_ -> true
    | _ -> false in
  W(fun (asl,w) ->
    let sts = filter is_state (map snd asl) in
    MAP_EVERY (fun th ->
      ASSUME_TAC(MATCH_MP S2N_HRH_STATE_REL th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[] (CONV_RULE S2N_HRH_NUM_CONV
        (REWRITE_RULE[s2n_hash_state_gcc13_O2] th)))) sts) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] o
    check (fun th -> match strip_comb(concl th) with
              Const("PAIRWISE",_),_ -> true | _ -> false)) THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th -> ASSUME_TAC(GSYM th))
     (filter (fun th -> match concl th with
          Comb(Const("~",_),Comb(Comb(Const("=",_),Comb(Var("ctx",_),_)),
                                 Comb(Var("ctx",_),_))) -> true
        | _ -> false) ths));;

(* A state of the postcondition: that of alg from the theorem, another from  *)
(* its fields and relations, through the frame of AWS-LC's region; or the    *)
(* live state, likewise                                                      *)

let S2N_HRH_STATE_TAC =
  let fold_tac = REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
                 CONV_TAC S2N_HRH_NUM_CONV THEN ASM_REWRITE_TAC[] in
  W(fun (asl,w) ->
    let fth = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("evp_md_ctx_frame",_),_ -> true | _ -> false) asl) in
    let args = snd(strip_comb(concl fth)) in
    let exs = MAP_EVERY EXISTS_TAC [`ko:num->K`; el 2 args; el 3 args] in
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_HRH_STATE_FRAME THEN exs THEN ASM_REWRITE_TAC[] THEN
      fold_tac THEN NO_TAC;
      REWRITE_TAC[s2n_handshake_hash_live_gcc13_O2] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EVP_MD_CTX_FRAME_OTHER THEN exs THEN
      ASM_REWRITE_TAC[] THEN NO_TAC]);;

let S2N_HRH_POST_TAC =
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if not(is_disj w) then ALL_TAC
    else if exists (fun (_,th) -> concl th = `read X0 s1 = word 0`) asl
    then DISJ1_TAC else DISJ2_TAC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN S2N_HRH_STATE_TAC;;

let S2N_HRH_CONTRACT_CASE_TAC i =
  let it = mk_small_numeral i in
  let off = mk_small_numeral(56 * (i - 1)) in
  let sim = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_EXEC, S2N_HRH_ALG_TH i)
   [`conn:int64`; `hs:int64`; `ctx:num->int64`; `bss:num->byte list`;
    `mds:num->int64`; `m:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `rsf:int64`; `dif:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 1 in
  FIRST_X_ASSUM(SUBST_ALL_TAC o
                check (fun th -> concl th = mk_eq(`alg:num`,it))) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(mk_comb(`word_add:int64->int64->int64`,
                  `hs:int64`),mk_comb(`word:num->int64`,off)),`word 0:int64`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HRH_NONZERO THEN
    EXISTS_TAC `s2n_handshake_hashes_size:num` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_live_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV THENC S2N_HRH_NUM_CONV) THEN
  REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_HRH_EXPAND_TAC THEN
  sim THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_HRH_FRAME_TAC THEN NO_TAC; S2N_HRH_POST_TAC];;

let S2N_HANDSHAKE_RESET_HASH_STATE_SHRRT_CONTRACT_GCC13_O2 = prove
 (`!pc mds tga rsf dif sk ka kl (mdr:num->int64->num->byte list->bool)
    (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl]
     ==> s2n_shrrt_reset_hash_state_contract_gcc13_O2 pc mds tga rsf dif sk
           ka kl mdr ko tlsb ea el ev`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_shrrt_reset_hash_state_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `hs:int64`; `alg:num`; `ctx:num->int64`;
    `bss:num->byte list`; `wa:num`; `wr:bool`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `alg = 1 \/ alg = 2 \/ alg = 3 \/ alg = 4 \/ alg = 5 \/
                alg = 6 \/ alg = 7` MP_TAC THENL
   [UNDISCH_TAC `1 <= alg` THEN UNDISCH_TAC `alg <= 7` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   (map S2N_HRH_CONTRACT_CASE_TAC (1--7)));;
