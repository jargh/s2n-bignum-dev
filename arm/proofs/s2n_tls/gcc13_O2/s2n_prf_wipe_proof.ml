(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_prf_wipe_spec.ml: splits on conn and on the   *)
(* working space being NULL (the two error reports, the first joining the    *)
(* second), the test of hash_block_size (nonzero for a state with a key),    *)
(* and the call of s2n_hmac_reset with its theorem. The predicates of the    *)
(* HMAC state before and after the call depend only on the first 240 bytes   *)
(* of the state, so they are carried frozen to those bytes                   *)
(* (S2N_PRFW_KEYED_FRAME and S2N_PRFW_HMAC_FRAME). The helpers are copies of *)
(* those of s2n_prf_new_proof.ml, with the prefix of this file.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PRF_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_prf_wipe"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_PRFW_SUBSUMED_TAC =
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

let S2N_PRFW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PRFW_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions in the image, sub-reads and frozen HMAC states (as in  *)
(* s2n_prf_new_proof.ml).                                                    *)
(* ------------------------------------------------------------------------- *)

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_PRFW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_PRFW_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_PRFW_STACK_BOUND = prove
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

let S2N_PRFW_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  DEPTH_CONV(val_word ORELSEC NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
             NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC
             NUM_ADD_CONV);;

let S2N_PRFW_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_PRFW_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_PRFW_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

(* S2N_SUBROUTINE_SIM_TAC with the arguments by the names of the callee's    *)
(* variables, the sums of offsets in the theorem gathered (for stack         *)
(* windows word_sub (word_add stackpointer (word k)) (word sk)), reporting   *)
(* the conditions that it cannot prove.                                      *)

let S2N_PRFW_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_PRFW_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_PRFW_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_PRFW_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_PRFW_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                       DEPTH_CONV NUM_ADD_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_PRFW_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_PRFW_SIM_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_PRFW_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
let S2N_PRFW_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_PRFW_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        W(fun (asl,w) ->
          if exists (fun (_,a) -> concl a = c || concl a = mk_neg c) asl
          then STRIP_ASSUME_TAC(REWRITE_RULE(map snd asl) th)
          else
            ASM_CASES_TAC c THEN
            FIRST_ASSUM(fun cth ->
              if concl cth = c || concl cth = mk_neg c then
                STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
              else NO_TAC))
    | _ -> NO_TAC);;

let S2N_PRFW_READ_AS_BYTES = prove
 (`(!(x:int64) s. read (memory :> bytes64 x) s =
                  word(read (memory :> bytes(x,8)) s)) /\
   (!(x:int64) s. read (memory :> bytes32 x) s =
                  word(read (memory :> bytes(x,4)) s)) /\
   (!(x:int64) s. read (memory :> bytes16 x) s =
                  word(read (memory :> bytes(x,2)) s)) /\
   (!(x:int64) s. read (memory :> bytes8 x) s =
                  word(read (memory :> bytes(x,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_PRFW_HMAC_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s s'.
     read (memory :> bytes(st,240)) s = read (memory :> bytes(st,240)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 240
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PRFW_SUBREAD THEN
    EXISTS_TAC `240` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_PRFW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_PRFW_HMAC_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s0.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s0
     ==> !s. read (memory :> bytes(st,240)) s =
             read (memory :> bytes(st,240)) s0
             ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                   okctx alg key msg s`,
  MESON_TAC[S2N_PRFW_HMAC_FRAME]);;

let S2N_PRFW_KEYED_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key s s'.
     read (memory :> bytes(st,240)) s = read (memory :> bytes(st,240)) s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 240
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PRFW_SUBREAD THEN
    EXISTS_TAC `240` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_PRFW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_PRFW_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key s0.
     s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       s0
     ==> !s. read (memory :> bytes(st,240)) s =
             read (memory :> bytes(st,240)) s0
             ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx
                   okctx alg key s`,
  MESON_TAC[S2N_PRFW_KEYED_FRAME]);;

(* A state with a key has a nonzero hash_block_size: the branch on it, at    *)
(* the current state, resolved from the two block sizes                      *)

let S2N_PRFW_BLOCK_BRANCH_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,sv) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let c,_ = dest_cond(rhs(concl th)) in
    let cth = prove(c,REWRITE_TAC[s2n_hmac_block_gcc13_O2] THEN
                      COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN
                      CONV_TAC NUM_REDUCE_CONV) in
    FIRST_X_ASSUM(MP_TAC o check (fun th' -> concl th' = concl th)) THEN
    REWRITE_TAC[cth] THEN DISCH_TAC);;

(* The theorem of s2n_hmac_reset for the stack pointer stackpointer + 112    *)

let S2N_PRFW_HR_TH =
  S2N_PRFW_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_PRFW_STACK_NORM_CONV)
     (S2N_PRFW_REBASE 112 S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PRF_WIPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let errend =
    run THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    S2N_PRFW_FRAME_TAC in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `ps:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
    `okctx:int64`; `alg:num`; `key:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              WORD_RULE `word_sub (word_add (x:int64) (word 128)) (word 16) =
                         word_add x (word 112)`;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 128):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN errend;
    ALL_TAC] THEN
  ASM_CASES_TAC `ps:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
    [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 128):int64)` THEN
     CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]) THEN
  (SUBGOAL_THEN `sk + 128 <= 2 EXP 64` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_PRFW_STACK_BOUND THEN
     MAP_EVERY EXISTS_TAC
      [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
     ASM_REWRITE_TAC[ARITH_EQ];
     ALL_TAC]) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL working space: the error report *)
    errend;
    ALL_TAC] THEN
  (* The state has a key: frozen, with its hash_block_size *)
  SUBGOAL_THEN `~(val(ps:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_hmac_keyed_gcc13_O2",_),_) ->
        ASSUME_TAC(MATCH_MP S2N_PRFW_KEYED_FROZEN th) THEN
        ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2
          (REWRITE_RULE[s2n_hmac_keyed_gcc13_O2] th))))
    | _ -> failwith "keyed") THEN
  ABBREV_TAC `kv = read (memory :> bytes(ps:int64,240)) s0` THEN
  ARM_STEPS_TAC ex (1--7) THEN
  S2N_PRFW_BLOCK_BRANCH_TAC THEN
  ARM_STEPS_TAC ex [8] THEN
  FIRST_ASSUM(fun fz ->
    match concl fz with
      Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),c)))
        when (match strip_comb c with
                (Const("s2n_hmac_keyed_gcc13_O2",_),_) -> true
              | _ -> false) ->
        FIRST_ASSUM(fun bth ->
          if is_eq(concl bth) && rand(concl bth) = `kv:num` &&
             rand(lhand(concl bth)) = `s8:armstate`
          then ASSUME_TAC(MP (SPEC `s8:armstate` fz) bth) else NO_TAC)
    | _ -> NO_TAC) THEN
  S2N_PRFW_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_PRFW_HR_TH)
   ["st", `ps:int64`; "ictx", `ictx:int64`; "ikctx", `ikctx:int64`;
    "octx", `octx:int64`; "okctx", `okctx:int64`; "alg", `alg:num`;
    "key", `key:byte list`; "mds", `mds:num->int64`;
    "H", `H:num->byte list->byte list`; "m", `m:num`; "pc", `pc:num`;
    "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
    "tga", `tga:int64`; "cpf", `cpf:int64`; "sk", `sk:num`;
    "ka", `ka:int64`; "kl", `kl:num`;
    "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
    "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
    "ev", `ev:num`] 9 THEN
  REPEAT S2N_PRFW_COND_TAC THENL
   [(* Success: the state is frozen again, to the end *)
    FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        (Const("s2n_hmac_state_gcc13_O2",_),_) ->
          ASSUME_TAC(MATCH_MP S2N_PRFW_HMAC_FROZEN th)
      | _ -> failwith "state") THEN
    ABBREV_TAC `hv = read (memory :> bytes(ps:int64,240)) s9` THEN
    ARM_STEPS_TAC ex (10--13) THEN
    FIRST_ASSUM(fun fz ->
      match concl fz with
        Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),c)))
          when (match strip_comb c with
                  (Const("s2n_hmac_state_gcc13_O2",_),_) -> true
                | _ -> false) ->
          FIRST_ASSUM(fun bth ->
            if is_eq(concl bth) && rand(concl bth) = `hv:num` &&
               rand(lhand(concl bth)) = `s13:armstate`
            then ASSUME_TAC(MP (SPEC `s13:armstate` fz) bth) else NO_TAC)
      | _ -> NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_PRFW_FRAME_TAC;
           TRY DISJ1_TAC THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
           NO_TAC];
    (* Failure: the contexts kept *)
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    ARM_STEPS_TAC ex (10--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_PRFW_FRAME_TAC;
           TRY DISJ2_TAC THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
           NO_TAC]]);;
