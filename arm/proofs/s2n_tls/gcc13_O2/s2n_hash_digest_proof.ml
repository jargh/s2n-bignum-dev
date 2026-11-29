(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hash_digest_spec.ml: the error reports for a  *)
(* NULL state, a NULL output with a size and a state not ready, the loads of *)
(* the implementation and of its digest function, the call through the       *)
(* pointer, simulated with the theorem of s2n_evp_hash_digest_spec.ml for    *)
(* the stack pointer of the call (REBASE), split before the call into the    *)
(* cases of its postcondition, and the stores of the fields. As in           *)
(* s2n_hash_update_proof.ml, the equations of the cases are put into all the *)
(* assumptions before the call. The stack is handled as in                   *)
(* s2n_hash_init_proof.ml (the helpers are copies of those there).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HASH_DIGEST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hash_digest"; "s2n_evp_hash_digest"; "s2n_hash_digest_size_fn";
    "plt_tls_get_addr"; "plt_EVP_MD_CTX_md"; "plt_EVP_MD_CTX_size";
    "plt_EVP_DigestFinal_ex"; "plt_EVP_DigestFinalXOF"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_DIGEST_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HASH_DIGEST_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HASH_DIGEST_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HASH_DIGEST_CONTAINED_TAC");;

let S2N_HASH_DIGEST_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HASH_DIGEST_CONTAINED_TAC in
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

let S2N_HASH_DIGEST_SUBSUMED_TAC =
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
      | _ -> S2N_HASH_DIGEST_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HASH_DIGEST_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HASH_DIGEST_SUBSUMED_TAC;;

(* The end of a path: the postcondition (with s2n's lengths of the digests   *)
(* at numerals evaluated, for the algorithm 0), its existentials, and the    *)
(* frame.                                                                    *)

let S2N_HASH_DIGEST_EL_CONV tm =
  match tm with
    Comb(Comb(Const("EL",_),n),Const("s2n_hash_digest_sizes_gcc13_O2",_))
      when is_numeral n ->
      (RAND_CONV(REWR_CONV s2n_hash_digest_sizes_gcc13_O2) THENC EL_CONV) tm
  | _ -> failwith "S2N_HASH_DIGEST_EL_CONV";;

let S2N_HASH_DIGEST_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  CONV_TAC(DEPTH_CONV S2N_HASH_DIGEST_EL_CONV) THEN
  REWRITE_TAC[VAL_WORD_0] THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HASH_DIGEST_FRAME_TAC;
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

let S2N_HASH_DIGEST_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HASH_DIGEST_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HASH_DIGEST_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HASH_DIGEST_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HASH_DIGEST_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HASH_DIGEST_FLIP (MATCH_MP S2N_HASH_DIGEST_SUBREGION
                         (CONJ (S2N_HASH_DIGEST_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HASH_DIGEST_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HASH_DIGEST_STACK_BOUND = prove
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

let S2N_HASH_DIGEST_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HASH_DIGEST_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HASH_DIGEST_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_DIGEST_PC_NZ k =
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

let S2N_HASH_DIGEST_SLOT_TAC n k v =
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
(* Small facts: regions of no bytes, s2n's lengths of the digests, and the   *)
(* resolution of branches without rewriting the postcondition.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_DIGEST_NONOVERLAPPING_0 = prove
 (`!(a:int64) b n. nonoverlapping (a,0) (b,n) /\ nonoverlapping (b,n) (a,0)`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN ARITH_TAC);;

let S2N_HASH_DIGEST_SIZES_LE = prove
 (`!alg. alg <= 8 ==> EL alg s2n_hash_digest_sizes_gcc13_O2 <= 64`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
   `i <= 8 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/
               i = 6 \/ i = 7 \/ i = 8`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HASH_DIGEST_SIZES_NZ = prove
 (`!alg. alg <= 8 /\ ~(alg = 0)
         ==> ~(EL alg s2n_hash_digest_sizes_gcc13_O2 = 0)`,
  REWRITE_TAC[ARITH_RULE `alg <= 8 <=> alg < 9`; IMP_CONJ] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* Resolve a branch by rewriting the PC fact of the current state with ths   *)
(* and the other assumptions, without rewriting the goal (as S2N_PC_TAC      *)
(* does), so that the case equations do not get into the postcondition.      *)

let S2N_HASH_DIGEST_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let is_pc th = is_eq(concl th) && lhand(concl th) = pct in
    let others = filter (fun th -> not(is_pc th)) (map snd asl) in
    FIRST_X_ASSUM(fun th ->
      if is_pc th then ASSUME_TAC(REWRITE_RULE (ths @ others) th)
      else NO_TAC));;

(* The context of a state that is consistent with something is a context     *)

let S2N_HASH_DIGEST_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HASH_DIGEST_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let evp = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HASH_DIGEST_REBASE 64
      S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`st:int64`; `read X1 s`; `word_zx(x2:int64):int32`; `alg:num`;
    `ctx:int64`; `bs:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `read X30 s`; `stackpointer:int64`; `tga:int64`; `mdf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HASH_DIGEST_STACK_TAC 96 64 THEN
    S2N_HASH_DIGEST_SUBSTACK_TAC 96 64 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64` THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_HASH_DIGEST_PC_TAC[VAL_EQ_0] in
  (* The case assumption just made, normalised for the size 0 if it is 0   *)
  let norm_tac =
    W(fun (asl,w) ->
      let eqs = filter (fun th ->
        concl th = `word_zx(x2:int64):int32 = word 0`) (map snd asl) in
      if eqs = [] then ALL_TAC else
      FIRST_X_ASSUM(fun th ->
        ASSUME_TAC(REWRITE_RULE(eqs @ [VAL_WORD_0]) th))) in
  (* The cases of the size (with the facts about the output for size 0)    *)
  (* and of the output, and the error report for a NULL output with a size *)
  let size_out_tac =
    ASM_CASES_TAC `size:int32 = word 0` THENL
     [SUBGOAL_THEN
       `nonoverlapping (word_sub stackpointer (word sk),sk + 96)
                       (out,val(size:int32)) /\
        nonoverlapping (out,val(size:int32)) (word pc,libs2n_size) /\
        nonoverlapping (out,val(size:int32))
                       (word(pc + libs2n_data),libs2n_data_size) /\
        nonoverlapping (out,val(size:int32)) (ea:int64,el) /\
        nonoverlapping (out,val(size:int32)) (ka:int64,kl) /\
        nonoverlapping (out,val(size:int32)) (st,56)`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_WORD_0; S2N_HASH_DIGEST_NONOVERLAPPING_0];
        ALL_TAC];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(size:int32 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    prep THEN ARM_STEPS_TAC ex (4--6) THEN
    ASM_CASES_TAC `out:int64 = word 0` THEN
    S2N_HASH_DIGEST_PC_TAC[WORD_SUB_0; VAL_EQ_0; WORD_ZX_ZX_32_64] in
  let prec_err =
    TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HASH_DIGEST_LIVE o
          check (is_cond o concl))) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 7 THEN
    ARM_STEPS_TAC ex (35--38) THEN S2N_HASH_DIGEST_END_TAC in
  (* Not ready for input *)
  let notready =
    ARM_STEPS_TAC ex (7--10) THEN S2N_ERROR_REPORT_TAC (ex,cs) 11 THEN
    ARM_STEPS_TAC ex (39--43) THEN S2N_HASH_DIGEST_END_TAC in
  (* The end: the flag and the number of bytes cleared, or the failure *)
  let ok_tac =
    ARM_STEPS_TAC ex (17--23) THEN S2N_HASH_DIGEST_END_TAC
  and failed_tac =
    ARM_STEPS_TAC ex (17--22) THEN S2N_HASH_DIGEST_END_TAC in
  let ok_xof_tac =
    ASM_CASES_TAC `(HL:num->num) 8 = val(word_zx(x2:int64):int32)` THEN
    norm_tac THENL
     [FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(fun imp ->
        if is_imp(concl imp) && lhand(concl imp) = concl(SYM th)
        then STRIP_ASSUME_TAC(MP imp (SYM th)) THEN ASSUME_TAC th
        else NO_TAC) THEN ASSUME_TAC th);
      ALL_TAC] THEN
    ok_tac
  and ok_final_tac =
    FIRST_ASSUM(fun th -> FIRST_ASSUM(fun le ->
      if concl le = `HL(alg:num) <= val(word_zx(x2:int64):int32)` &&
         (match concl th with
            Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),
                 _)),Comb(Comb(Const(",",_),b),_)) ->
              a = `out:int64` && b = `st:int64`
          | _ -> false)
      then ASSUME_TAC(MATCH_MP S2N_HASH_DIGEST_SUBREGION (CONJ th le))
      else NO_TAC)) THEN
    ok_tac in
  (* The digest function from the table, for the cases of the algorithm *)
  let ready_rest =
    ARM_STEPS_TAC ex (7--12) THEN S2N_HASH_DIGEST_PC_TAC[VAL_EQ_0] THEN
    S2N_HASH_DIGEST_SLOT_TAC 12 24 205392 THEN
    ARM_STEPS_TAC ex (13--14) THEN S2N_HASH_DIGEST_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex [15] THEN
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `out:int64 = word 0`))) THEN
    TRY(FIRST_X_ASSUM(fun eq ->
      if concl eq = `word_zx(x2:int64):int32 = word 0` then
        RULE_ASSUM_TAC(REWRITE_RULE[eq; VAL_WORD_0]) THEN ASSUME_TAC eq THEN
        ASSUME_TAC(INST_TYPE [`:32`,`:N`] VAL_WORD_0)
      else NO_TAC)) THEN
    MP_TAC(SPEC `alg:num` S2N_HASH_DIGEST_SIZES_LE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    let size_check k =
      ASM_CASES_TAC `EL alg s2n_hash_digest_sizes_gcc13_O2 =
                     val(word_zx(x2:int64):int32)` THEN norm_tac THENL
       [k; evp 16 THEN failed_tac] in
    ASM_CASES_TAC `alg = 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [(* The algorithm 0, whose digests have s2n's length 0: the digest   *)
      (* (of no bytes) for the size 0, S2N_ERR_SAFETY otherwise            *)
      SUBGOAL_THEN `EL alg s2n_hash_digest_sizes_gcc13_O2 = 0` ASSUME_TAC
      THENL
       [FIRST_ASSUM(fun th ->
          if concl th = `alg = 0` then
            REWRITE_TAC[th; s2n_hash_digest_sizes_gcc13_O2] THEN
            CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC
          else NO_TAC);
        ALL_TAC] THEN
      W(fun (asl,_) ->
        if exists (fun (_,th) ->
             concl th = `word_zx(x2:int64):int32 = word 0`) asl
        then evp 16 THEN ok_tac
        else
          SUBGOAL_THEN `~(val(word_zx(x2:int64):int32) = 0)` ASSUME_TAC
          THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
          evp 16 THEN failed_tac);
      size_check
       ((* For the size 0 only the algorithm 0 has s2n's length of its *)
        (* digests                                                      *)
        TRY(FIRST_ASSUM(MP_TAC o check (fun th ->
              concl th = `EL alg s2n_hash_digest_sizes_gcc13_O2 = 0`)) THEN
            ASM_SIMP_TAC[S2N_HASH_DIGEST_SIZES_NZ] THEN NO_TAC) THEN
        ASM_CASES_TAC `alg = 8` THENL
         [SUBGOAL_THEN `(mdr:num->int64->num->byte list->bool) m ctx 8 bs`
           ASSUME_TAC THENL
           [UNDISCH_TAC
             `(mdr:num->int64->num->byte list->bool) m ctx alg bs` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          evp 16 THENL [ok_xof_tac; failed_tac];
          ASM_CASES_TAC `val(word_zx(x2:int64):int32) < (HL:num->num) alg`
          THENL
           [evp 16 THEN failed_tac;
            SUBGOAL_THEN `HL(alg:num) <= val(word_zx(x2:int64):int32)`
             ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
            evp 16 THENL [ok_final_tac; failed_tac]]])] in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `out:int64`; `size:int32`; `ctx:int64`; `alg:num`;
    `ready:bool`; `bs:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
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
    ARM_STEPS_TAC ex (32--35) THEN S2N_HASH_DIGEST_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(S2N_HASH_DIGEST_PC_NZ 1017680) THEN
  MP_TAC(S2N_HASH_DIGEST_PC_NZ 205392) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `ready:bool` THEN ASM_REWRITE_TAC[] THENL
   [size_out_tac THENL [ready_rest; ready_rest; prec_err; ready_rest];
    size_out_tac THENL [notready; notready; prec_err; notready]]);;
