(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_pkey_init_hash_spec.ml: the case of the       *)
(* algorithm (on which the frame depends), split before the simulation, and  *)
(* for ML-DSA the call of s2n_mldsa_init_mu_hash, simulated with its         *)
(* contract for the stack pointer of the call (REBASE, with the facts about  *)
(* its stack region from those about the caller's, as in                     *)
(* s2n_pkey_size_proof.ml, whose helpers these are copies of), and the cases *)
(* of its outcome.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_init_hash_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PKEY_INIT_HASH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_pkey_init_hash"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_PIH_SUBSUMED_TAC =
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
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PIH_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PIH_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The callee's theorem for the stack pointer word_add stackpointer (word k) *)
(* (REBASE), and the facts about its stack region (word_sub stackpointer     *)
(* (word sk),sk + k') from those about the caller's (SUBSTACK).              *)
(* ------------------------------------------------------------------------- *)

let S2N_PIH_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_PIH_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_PIH_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_PIH_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_PIH_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_PIH_FLIP (MATCH_MP S2N_PIH_SUBREGION
                         (CONJ (S2N_PIH_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it (STACK_TAC n d for the     *)
(* region of size sk + n and the callee's of size sk + d).                   *)

let S2N_PIH_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_PIH_STACK_BOUND = prove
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

let S2N_PIH_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_PIH_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_PIH_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* The algorithm of ML-DSA as a word and as a number.                        *)

let S2N_PIH_EQ226 = prove
 (`!x:int32. x = word 226 <=> val x = 226`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PKEY_INIT_HASH_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`pkey:int64`; `sig_alg:int32`; `st:int64`; `epk:int64`; `k:num`;
    `ctx:int64`; `alg:num`; `mds:num->int64`; `mup:num->num->byte list`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 2832 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `grf:int64`;
    `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
    `rsf:int64`; `dif:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `pkv:num->int64->num option`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC mc THEN ASSUME_TAC rest) THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ASM_CASES_TAC `val(sig_alg:int32) = 226` THENL
   [ALL_TAC;
    (* Not ML-DSA: the result 0 *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_WARG_TAC `sig_alg:int32` `x1:int64` THEN
    SUBGOAL_THEN `~(word_zx(x1:int64):int32 = word 226)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_PIH_EQ226]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    ARM_STEPS_TAC ex (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* ML-DSA: the guard of the contract holds *)
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `val(sig_alg:int32) = 226` &&
       can (find_term (fun t -> match t with
           Const("s2n_mldsa_init_mu_hash_contract_gcc13_O2",_) -> true
         | _ -> false)) (concl th)
    then ASSUME_TAC(MP th (ASSUME `val(sig_alg:int32) = 226`))
    else NO_TAC) THEN
  (* ML-DSA: the call of s2n_mldsa_init_mu_hash *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `val(sig_alg:int32) = 226`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 2832):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 2816):int64)`
   ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_PIH_STACK_TAC 2832 2816 THEN S2N_PIH_SUBSTACK_TAC 2832 2816 THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> match t with
        Const("s2n_mldsa_init_mu_hash_contract_gcc13_O2",_) -> true
      | _ -> false)) (concl th)
    then LABEL_TAC "mldsa"
          (REWRITE_RULE[s2n_mldsa_init_mu_hash_contract_gcc13_O2;
                        s2n_hash_state_gcc13_O2;
                        s2n_mldsa_init_mu_hash_env_gcc13_O2] th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2;
              s2n_mldsa_init_mu_hash_env_gcc13_O2] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_WARG_TAC `sig_alg:int32` `x1:int64` THEN
  SUBGOAL_THEN `word_zx(x1:int64):int32 = word 226` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_PIH_EQ226]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--2) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ARM_STEPS_TAC ex (3--7) THEN
  USE_THEN "mldsa" (fun th ->
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      REWRITE_RULE[ALLOC_STACK_OFFSET]
       (SPECL [`st:int64`; `pkey:int64`; `epk:int64`; `k:num`;
               `ctx:int64`; `alg:num`; `m:num`; `read X30 s7`;
               `word_add stackpointer (word 2816):int64`] th)) [] 8) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
    check (is_exists o concl))) THEN
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    check (is_disj o concl))) THEN
  ARM_STEPS_TAC ex (9--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [S2N_PIH_FRAME_TAC;
    REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
    FIRST [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ALL_TAC]]);;
