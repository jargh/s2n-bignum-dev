(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hash_update_spec.ml: the error reports for a  *)
(* NULL state, NULL data with a size and a state not ready, the loads of the *)
(* implementation and of its update function (s2n_evp_hash_update), the call *)
(* through the pointer, simulated with the theorem of                        *)
(* s2n_evp_hash_update_spec.ml for the stack pointer of the call (REBASE),   *)
(* and the addition to the number of bytes absorbed, with its overflow. The  *)
(* cases of the readiness and of the size are split before the simulation,   *)
(* and the equations of the cases (NULL data, size 0, algorithm 0) are put   *)
(* into all the assumptions before the call, so that they match the instance *)
(* of the callee's theorem. The stack is handled as in                       *)
(* s2n_hash_init_proof.ml (the helpers are copies of those there).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HASH_UPDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hash_update"; "s2n_evp_hash_update"; "plt_tls_get_addr";
    "plt_EVP_MD_CTX_md"; "plt_EVP_DigestUpdate"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is       *)
(* word c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of         *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_UPDATE_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HASH_UPDATE_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HASH_UPDATE_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HASH_UPDATE_CONTAINED_TAC");;

let S2N_HASH_UPDATE_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HASH_UPDATE_CONTAINED_TAC in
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

let S2N_HASH_UPDATE_SUBSUMED_TAC =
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
      | _ -> S2N_HASH_UPDATE_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HASH_UPDATE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HASH_UPDATE_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_HASH_UPDATE_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  REWRITE_TAC[GSYM WORD_ADD; COND_ID] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_HASH_UPDATE_FRAME_TAC;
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

let S2N_HASH_UPDATE_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HASH_UPDATE_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HASH_UPDATE_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HASH_UPDATE_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HASH_UPDATE_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HASH_UPDATE_FLIP (MATCH_MP S2N_HASH_UPDATE_SUBREGION
                         (CONJ (S2N_HASH_UPDATE_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_HASH_UPDATE_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HASH_UPDATE_STACK_BOUND = prove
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

let S2N_HASH_UPDATE_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HASH_UPDATE_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HASH_UPDATE_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_UPDATE_PC_NZ k =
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

let S2N_HASH_UPDATE_SLOT_TAC n k v =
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
(* Small facts: regions of no bytes, the 64-bit sum of the number of bytes   *)
(* absorbed and the zero-extended size, and the size as a 64-bit value.      *)
(* ------------------------------------------------------------------------- *)

let S2N_HASH_UPDATE_NONOVERLAPPING_0 = prove
 (`!(a:int64) b n. nonoverlapping (a,0) (b,n) /\ nonoverlapping (b,n) (a,0)`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN ARITH_TAC);;

let S2N_HASH_UPDATE_ZX64 = prove
 (`!y:int32. val(word_zx y:int64) = val y`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_HASH_UPDATE_ADD = prove
 (`!a (y:int64). word_add (word a) y = word(a + val y)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_HASH_UPDATE_VAL_LENGTH = prove
 (`!n. n < 2 EXP 64 ==> val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* The context of a state that is consistent with something is a context     *)

let S2N_HASH_UPDATE_LIVE = prove
 (`!c p q (l:bool). (if c then p /\ q /\ l else l) ==> l`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[]);;

let S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HASH_UPDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let evp = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HASH_UPDATE_REBASE 48
      S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`st:int64`; `read X1 s`; `word_zx(x2:int64):int32`; `d:byte list`;
    `alg:num`; `ctx:int64`; `bs:byte list`; `mds:num->int64`; `m:num`;
    `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`; `mdf:int64`;
    `duf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_HASH_UPDATE_STACK_TAC 80 48 THEN
    S2N_HASH_UPDATE_SUBSTACK_TAC 80 48 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64` THEN
    FIRST_ASSUM(fun th -> try
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [READ_BYTELIST_EQ_BYTES] th))
      with Failure _ -> NO_TAC) THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC[VAL_EQ_0] in
  (* The cases of the size (with the facts about the data for size 0) and *)
  (* of the data, and the error report for NULL data with a size           *)
  let size_data_tac =
    ASM_CASES_TAC `size:int32 = word 0` THENL
     [SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word sk),sk + 80)
                                   (data,val(size:int32)) /\
                    nonoverlapping (data,val(size:int32)) (ka:int64,kl)`
       STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_WORD_0; S2N_HASH_UPDATE_NONOVERLAPPING_0];
        ALL_TAC];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(size:int32 = word 0)`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    prep THEN ARM_STEPS_TAC ex (4--8) THEN
    ASM_CASES_TAC `data:int64 = word 0` THEN
    S2N_PC_TAC[WORD_SUB_0; VAL_EQ_0; WORD_ZX_ZX_32_64] in
  let prec_err =
    TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HASH_UPDATE_LIVE o
          check (is_cond o concl))) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 9 THEN
    ARM_STEPS_TAC ex (37--41) THEN S2N_HASH_UPDATE_END_TAC in
  (* Not ready for input *)
  let notready =
    ARM_STEPS_TAC ex (9--11) THEN S2N_ERROR_REPORT_TAC (ex,cs) 12 THEN
    ARM_STEPS_TAC ex (40--44) THEN S2N_HASH_UPDATE_END_TAC in
  (* The number of bytes absorbed after the update, with its overflow *)
  let count_tac =
    ARM_STEPS_TAC ex (18--21) THEN
    ASM_CASES_TAC `2 EXP 64 <= LENGTH(bs:byte list) +
                              val(word_zx(x2:int64):int32)` THEN
    W(fun (asl,w) ->
      let eqs = filter (fun th ->
        concl th = `word_zx(x2:int64):int32 = word 0`) (map snd asl) in
      FIRST_ASSUM(fun th ->
        ASSUME_TAC(REWRITE_RULE(eqs @ [VAL_WORD_0; ADD_CLAUSES]) th))) THEN
    S2N_PC_TAC[S2N_HASH_UPDATE_ZX64; VAL_WORD_0; ADD_CLAUSES;
               MATCH_MP S2N_HASH_UPDATE_VAL_LENGTH
                (ASSUME `LENGTH(bs:byte list) < 2 EXP 64`)] THENL
     [S2N_ERROR_REPORT_TAC (ex,cs) 22 THEN
      ARM_STEPS_TAC ex (50--54) THEN S2N_HASH_UPDATE_END_TAC;
      SUBGOAL_THEN `LENGTH(bs:byte list) + val(word_zx(x2:int64):int32) <
                    2 EXP 64` ASSUME_TAC THENL
       [UNDISCH_TAC `~(2 EXP 64 <= LENGTH(bs:byte list) +
                                  val(word_zx(x2:int64):int32))` THEN
        ARITH_TAC; ALL_TAC] THEN
      ARM_STEPS_TAC ex (22--26) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[S2N_HASH_UPDATE_ADD; S2N_HASH_UPDATE_ZX64])
      THEN S2N_HASH_UPDATE_END_TAC] in
  let failed_tac =
    ARM_STEPS_TAC ex (18--23) THEN S2N_HASH_UPDATE_END_TAC in
  (* The update function from the table, for no algorithm or one *)
  let ready_rest =
    ARM_STEPS_TAC ex (9--13) THEN S2N_PC_TAC[VAL_EQ_0] THEN
    S2N_HASH_UPDATE_SLOT_TAC 13 16 203940 THEN
    ARM_STEPS_TAC ex (14--15) THEN S2N_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex [16] THEN
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `data:int64 = word 0`))) THEN
    TRY(FIRST_X_ASSUM(fun eq ->
      if concl eq = `word_zx(x2:int64):int32 = word 0` then
        RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN ASSUME_TAC eq
      else NO_TAC)) THEN
    ASM_CASES_TAC `alg = 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [evp 17 THEN count_tac;
      evp 17 THENL [count_tac; failed_tac]] in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `data:int64`; `size:int32`; `d:byte list`; `ctx:int64`;
    `alg:num`; `ready:bool`; `bs:byte list`; `mds:num->int64`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; s2n_hash_state_gcc13_O2;
              LENGTH_APPEND; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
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
    ARM_STEPS_TAC ex (32--35) THEN S2N_HASH_UPDATE_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(S2N_HASH_UPDATE_PC_NZ 1017680) THEN
  MP_TAC(S2N_HASH_UPDATE_PC_NZ 203940) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `ready:bool` THEN ASM_REWRITE_TAC[] THENL
   [size_data_tac THENL [ready_rest; ready_rest; prec_err; ready_rest];
    size_data_tac THENL [notready; notready; prec_err; notready]]);;
