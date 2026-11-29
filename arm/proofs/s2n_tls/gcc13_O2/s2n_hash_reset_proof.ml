(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hash_reset_spec.ml: the error report for a    *)
(* NULL state, the loads of the implementation and of its reset function,    *)
(* the call through the pointer, simulated with the theorem of               *)
(* s2n_evp_hash_reset_spec.ml for the stack pointer of the call (REBASE2:    *)
(* its stack region is a window 32 bytes above the bottom of the region of   *)
(* the statement), and then the call of s2n_hash_init, with the theorem of   *)
(* s2n_hash_init_spec.ml (REBASE, with the representation expanded), for     *)
(* the cases of the algorithm. The frames of the two calls on the context    *)
(* are combined (EVP_MD_CTX_FRAME_TRANS). The stack is handled as in         *)
(* s2n_hash_init_proof.ml (the helpers are copies of those there).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HASH_RESET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hash_reset"; "s2n_evp_hash_reset"; "s2n_hash_init";
    "s2n_evp_hash_init"; "plt_tls_get_addr"; "plt_EVP_MD_CTX_reset";
    "plt_EVP_DigestInit_ex"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_RESET_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HASH_RESET_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HASH_RESET_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HASH_RESET_CONTAINED_TAC");;

let S2N_HASH_RESET_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HASH_RESET_CONTAINED_TAC in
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

let S2N_HASH_RESET_SUBSUMED_TAC =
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
      | _ -> S2N_HASH_RESET_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HASH_RESET_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HASH_RESET_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_HASH_RESET_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID;
                  WORD_VAL] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HASH_RESET_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
         CONV_TAC NUM_REDUCE_CONV THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* Calls of the functions of s2n_evp_hash through the table: the theorem of  *)
(* a callee for the stack pointer word_add stackpointer (word k), with its   *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_RESET_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HASH_RESET_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HASH_RESET_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HASH_RESET_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HASH_RESET_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HASH_RESET_FLIP (MATCH_MP S2N_HASH_RESET_SUBREGION
                         (CONJ (S2N_HASH_RESET_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HASH_RESET_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HASH_RESET_STACK_BOUND = prove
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

let S2N_HASH_RESET_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HASH_RESET_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HASH_RESET_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_RESET_PC_NZ k =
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

(* The slot at offset k of the table data_s2n_evp_hash in the state sn, at   *)
(* the address that the load from the implementation pointer computes        *)

let S2N_HASH_RESET_SLOT_TAC n k v =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let tm = subst [s,`s:armstate`; mk_small_numeral k,`k:num`;
                  mk_small_numeral v,`v:num`]
   `read (memory :> bytes64
          (word_add (word (pc + data_s2n_evp_hash)) (word k))) s =
    word(pc + v):int64` in
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_evp_hash_reset, whose stack region (sk + 16 bytes) ends   *)
(* 48 bytes above the bottom of the region of the statement (the window      *)
(* word_sub (word_add stackpointer (word 32)) (word sk)): its theorem for    *)
(* the stack pointer word_add stackpointer (word(j + l)) with that region    *)
(* (REBASE2), and the facts about it (GWINDOW_TAC) and about the frame of    *)
(* the caller above it (ABOVE2_TAC).                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_RESET_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_HASH_RESET_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HASH_RESET_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_HASH_RESET_GWINDOW = prove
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

let S2N_HASH_RESET_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HASH_RESET_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HASH_RESET_FLIP (MATCH_MP th (S2N_HASH_RESET_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_HASH_RESET_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_HASH_RESET_STACK_ABOVE) THEN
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

(* The context of a state that is consistent with something is a context     *)

let S2N_HASH_RESET_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HASH_RESET_VAL_ALG = prove
 (`!alg. alg <= 8 ==> val(word alg:int32) = alg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC);;

(* The frames of two calls on the context, as one                            *)

let S2N_HASH_RESET_TRANS_TAC =
  W(fun (asl,w) ->
    let fr = filter (fun th -> is_comb(concl th) &&
               (match strip_comb(concl th) with
                  (Const("evp_md_ctx_frame",_),_) -> true | _ -> false))
             (map snd asl) in
    let pairs = List.concat (map (fun a -> map (fun b -> (a,b)) fr) fr) in
    MAP_EVERY (fun (a,b) ->
      try ASSUME_TAC(MATCH_MP EVP_MD_CTX_FRAME_TRANS (CONJ a b))
      with Failure _ -> ALL_TAC) pairs);;

let S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HASH_RESET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let evr = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HASH_RESET_REBASE2 32 16
      S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`st:int64`; `ctx:int64`; `m:num`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `rsf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and evi = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HASH_RESET_REBASE 48
      (REWRITE_RULE[s2n_hash_state_gcc13_O2; LENGTH]
        S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
   [`st:int64`; `read W1 s`; `ctx:int64`; `mds:num->int64`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `dif:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HASH_RESET_STACK_TAC 80 48 THEN S2N_HASH_RESET_SUBSTACK_TAC 80 48 THEN
    S2N_HASH_RESET_GWINDOW_TAC 32 16 80 THEN
    S2N_HASH_RESET_ABOVE2_TAC 32 16 80 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC[VAL_EQ_0] in
  let tail_tac =
    ARM_STEPS_TAC ex (17--20) THEN S2N_HASH_RESET_TRANS_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_HASH_RESET_VAL_ALG
      (ASSUME `alg <= 8`)]) THEN
    S2N_HASH_RESET_END_TAC in
  (* After the reset: s2n_hash_init(state, alg), for the cases of alg *)
  let init_tac =
    ARM_STEPS_TAC ex (12--15) THEN
    SUBGOAL_THEN `read W1 s15 = word alg:int32` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]; ALL_TAC] THEN
    MP_TAC(SPEC `alg:num` S2N_HASH_RESET_VAL_ALG) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_CASES_TAC `alg = 0` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `alg = 0`)) THEN
      ASSUME_TAC(INST_TYPE [`:32`,`:N`] VAL_WORD_0) THEN
      ASSUME_TAC(ARITH_RULE `~(8 < 0)`) THEN evi 16 THEN tail_tac;
      SUBGOAL_THEN `~(8 < val(word alg:int32)) /\ ~(val(word alg:int32) = 0)`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        concl th = `val(word alg:int32) = alg`)) THEN
      ASM_CASES_TAC `mds(val(word alg:int32)):int64 = word 0` THENL
       [evi 16 THEN tail_tac;
        evi 16 THENL [tail_tac; tail_tac]]] in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `ctx:int64`; `alg:num`; `ready:bool`; `bs:byte list`;
    `mds:num->int64`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `rsf:int64`; `dif:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; s2n_hash_state_gcc13_O2; LENGTH;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL state *)
  ASM_CASES_TAC `st:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_HASH_RESET_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(S2N_HASH_RESET_PC_NZ 1017680) THEN
  MP_TAC(S2N_HASH_RESET_PC_NZ 204192) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  (* The reset function from the table, and its result *)
  prep THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HASH_RESET_LIVE o
    check (is_cond o concl)) THEN
  ARM_STEPS_TAC ex (4--7) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  S2N_HASH_RESET_SLOT_TAC 7 40 204192 THEN
  ARM_STEPS_TAC ex (8--9) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex [10] THEN evr 11 THENL
   [init_tac;
    ARM_STEPS_TAC ex (12--17) THEN S2N_HASH_RESET_END_TAC]);;
