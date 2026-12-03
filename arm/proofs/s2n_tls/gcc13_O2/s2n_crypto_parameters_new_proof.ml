(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_crypto_parameters_new_spec.ml. The calls      *)
(* between the first s2n_hmac_new and the test of the result of              *)
(* s2n_crypto_parameters_wipe have no allocator, and are proved first as a   *)
(* lemma of their own, S2N_CPN_MID (the two HMAC states with                 *)
(* S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2, the two session keys, the wipe; the     *)
(* objects of AWS-LC through the frames of the calls, forwards, with lemmas  *)
(* for single contexts), whose postcondition has the struct frozen to its    *)
(* 952 bytes on success, and on failure the hash states and the keys that    *)
(* the cleanup needs. The cleanup of a struct with partial HMAC states is    *)
(* s2n_crypto_parameters_free proved from its code with                      *)
(* S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 (S2N_CPN_FREE_PART), that of a complete *)
(* struct its theorem; the free of the NULL local pointer and the final      *)
(* s2n_free of the empty blob are proved from their code (S2N_CPN_FREE_NULL, *)
(* S2N_CPN_FREE_ZERO). The main proof splits on the NULL tests and the       *)
(* allocation, uses the lemma as one big step from the first call of         *)
(* s2n_hmac_new (with a simulation step that does not expand the lists of    *)
(* its postcondition, whose disjunctions would split into 2^16 cases), and   *)
(* calls the allocator through the tactics of utils/alloc_call.ml. The       *)
(* helpers are copies of those of s2n_prf_new_proof.ml,                      *)
(* s2n_crypto_parameters_free_proof.ml and                                   *)
(* s2n_crypto_parameters_wipe_proof.ml, with the prefix of this file.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_crypto_parameters_new"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero bytes, and the fields of a blob.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_ZERO_SUB = prove
 (`!(a:int64) n k m s.
     read (memory :> bytes(a,n)) s = 0 /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `read memory s`]
                READ_BYTES_DIV) THEN
  ASM_REWRITE_TAC[DIV_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `m:num`;
                 `read memory s`] READ_BYTES_MOD) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_0] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; MESON_TAC[]]);;

let S2N_CPN_ZERO_WORDS = prove
 (`(!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s = word 0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CPN_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_CPN_WORD64_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes64 a) s = word 0 <=>
                 read (memory :> bytes(a,8)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
           READ_BYTES_BOUND]);;

let S2N_CPN_WORD32_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s = word 0 <=>
                 read (memory :> bytes(a,4)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
           READ_BYTES_BOUND]);;

let S2N_CPN_BYTES64_OF_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes32 a) s = word 0 /\
     read (memory :> bytes32(word_add a (word 4))) s = word 0
     ==> read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CPN_WORD64_ZERO; S2N_CPN_WORD32_ZERO] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN SIMP_TAC[] THEN ARITH_TAC);;

let S2N_CPN_SPLIT64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 4))) s = word 0 /\
         read (memory :> bytes8 a) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CPN_WORD64_ZERO] THEN DISCH_TAC THEN
  let w32 = CONJUNCT1(CONJUNCT2 S2N_CPN_ZERO_WORDS)
  and w8 = CONJUNCT2(CONJUNCT2 S2N_CPN_ZERO_WORDS) in
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `4`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_CPN_SP_POP = prove
 (`!(x:int64) k. word_add (word_sub x (word k)) (word k) = x`,
  CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* Frames, stack windows, calls of functions in the image and runs (as in    *)
(* s2n_conn_update_handshake_hashes_proof.ml and                             *)
(* s2n_handshake_hashes_free_proof.ml, whose helpers these are copies        *)
(* of, with STEP_TAC a copy of S2N_RUN_TAC of common.ml that stops when      *)
(* the goal is no longer one of the simulation).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CPN_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CPN_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CPN_CONTAINED_TAC");;

let S2N_CPN_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CPN_CONTAINED_TAC in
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

let S2N_CPN_SUBSUMED_TAC =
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
      | _ -> S2N_CPN_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CPN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CPN_SUBSUMED_TAC;;

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_CPN_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CPN_STACK_NORM_CONV =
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

let S2N_CPN_STACK_BOUND = prove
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

(* Steps with S2N_RUN_TAC, resolving the branches that it stops at           *)

let S2N_CPN_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_CPN_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_CPN_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_CPN_PC_COND g then
          (S2N_CPN_PC_TAC ths THEN
           (fun g' -> if S2N_CPN_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

let S2N_CPN_REDUCE_CONV =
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

let S2N_CPN_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_CPN_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_CPN_WFACT_TAC n =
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

let S2N_CPN_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[option_DISTINCT] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_CPN_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CPN_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CPN_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CPN_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_CPN_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CPN_SIM_TAC: a precondition left")));;

(* S2N_CPN_SIM_TAC with the lists of the callee's precondition expanded but  *)
(* not those of its postcondition, whose disjunctions the big step would     *)
(* otherwise split into 2^n cases                                            *)

let S2N_CPN_SIMA_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[option_DISTINCT] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_CPN_SIMA_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CPN_SIMA_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CPN_SIMA_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CPN_SIMA_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w)
      then CONV_TAC(LAND_CONV(LAND_CONV(REWRITE_CONV
             [ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES])))
      else ALL_TAC) THEN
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
              print_string "S2N_CPN_SIMA_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CPN_SIMA_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_CPN_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)

(* Sub-reads of a range of memory, and the frame of a hash state: it         *)
(* depends only on the 40 bytes of its fields (as in                         *)
(* s2n_conn_update_handshake_hashes_proof.ml).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_SUBREAD = prove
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

let S2N_CPN_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_CPN_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_CPN_STATE_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_0]
     (SPECL [`st:int64`; `40`; mk_small_numeral k; `s:armstate`;
             `s':armstate`] S2N_CPN_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* Addresses inside a region that does not contain 0 are not NULL            *)

let S2N_CPN_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_CPN_COND_TAC =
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

(* S2N_RUN_TAC of common.ml, stopping (rather than failing) when the goal is *)
(* no longer an eventually goal (after the handler of the last step).        *)

let S2N_CPN_STEP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CPN_STEP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CPN_STEP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CPN_STEP_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      match (try Some(state_number w + 1) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_CPN_STEP_TAC: unknown TLS variable")
              | None -> failwith "S2N_CPN_STEP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_CPN_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_CPN_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CPN_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_CPN_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CPN_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_CPN_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_CPN_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Keeping the snapshot of the allocator across the writes into the new      *)
(* block (a live block that the snapshot does not record), which are ranges  *)
(* inside it: ALLOC_SNAPSHOT_FRAME_TAC and                                   *)
(* ALLOC_SNAPSHOT_UPDATE_TAC of utils/alloc_call.ml, with a write to a range *)
(* inside a live block (b,n), MEM (b,n) (live h) being an assumption, taken  *)
(* as a write to the whole block.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg))
  and assigns c =
    mk_icomb(`ASSIGNS:(armstate,num)component->armstate->armstate->bool`,
             c) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let hh = rand(rator(rator(rator snap))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let lv = rand(rator(rator(concl model_th))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let live_blocks = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("MEM",_),bn),Comb(lv',h')) when lv' = lv && h' = hh ->
          bn
      | _ -> failwith "live") asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let block_tac rg =
      FIRST (map (fun bn ->
        MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
        EXISTS_TAC (assigns(bytes_comp bn)) THEN
        REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
          MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
          REWRITE_TAC[GSYM contained] THEN ALLOC_CONTAINED_TAC;
          MATCH_MP_TAC mem_th THEN DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN
          NO_TAC]) live_blocks) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               ((if c = bytes_comp rg
                 then MATCH_MP_TAC mem_th THEN mem_side_tac
                 else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                      EXISTS_TAC (assigns(bytes_comp rg)) THEN
                      REWRITE_TAC[ETA_AX] THEN
                      CONJ_TAC THENL
                       [SUBSUMED_ASSIGNS_TAC;
                        MATCH_MP_TAC mem_th THEN mem_side_tac]) ORELSE
                block_tac rg) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_CPN_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CPN_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CPN_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The frame at the end: the frame of the steps since the snapshot subsumed  *)
(* by the frame of the statement, with the stack ranges contained in its     *)
(* stack region (S2N_CPN_CONTAINED_TAC) and the ranges in owned regions.     *)

let S2N_CPN_ALLOC_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_CPN_CONTAINED_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_CPN_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CPN_ALLOC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* ALLOC_REBASE_TAC of utils/alloc_call.ml with the subsumption tactic of    *)
(* this file, which also places the stack windows of the earlier calls of    *)
(* functions in the image (S2N_CPN_CONTAINED_TAC)                            *)

let S2N_CPN_REBASE_FRAME_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = S2N_CPN_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CPN_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_CPN_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_CPN_IDEMPOT_TAC THEN
    S2N_CPN_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CPN_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CPN_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CPN_REBASE_FRAME_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CPN_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_CPN_ALLOC_FINAL_TAC sv =
  S2N_CPN_IDEMPOT_TAC THEN
  S2N_CPN_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = S2N_CPN_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CPN_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CPN_READ_BYTES_0 = prove
 (`!(a:int64) s. read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;

let S2N_CPN_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h) /\
         ALL (\b. EX (contained b) regions) (live(free h p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (free (h:H) (p:int64)) =
    FILTER (\(q,n). ~(q = p)) (live h)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o REWRITE_RULE[allocator_model]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ALL_FILTER] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
        `ALL (\b. EX (contained b) (regions:(int64#num)list))
             (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]]);;

let S2N_CPN_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_CPN_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ (!x. MEM x l ==> MEM x (live h))
     ==> ALL (nonoverlapping (p,n)) (FILTER (\x. ~(x = (p,n))) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `x:int64#num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`;
                 `(p:int64,n:num)`; `x:int64#num`] S2N_CPN_PAIRWISE_MEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  DISCH_THEN DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

(* The block of the working space is apart from the live blocks after its    *)
(* release                                                                   *)

let S2N_CPN_APART_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ALL (nonoverlapping (p,n)) (live(free h p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `p:int64`] S2N_CPN_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `p:int64`; `n:num`;
                `(live:H->(int64#num)list) ((free:H->int64->H) h p)`]
               S2N_CPN_LIVE_APART) THEN
  ASM_REWRITE_TAC[MEM_FILTER] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  MESON_TAC[]);;

(* A part of a block in the owned regions is in them                         *)

let S2N_CPN_EX_CONTAINED_SUB = prove
 (`!(l:(int64#num)list) a n b m.
     EX (contained (a,n)) l /\ contained (b,m) (a,n)
     ==> EX (contained (b,m)) l`,
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The middle part: its statement, the calls and the ends of its paths.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The middle of the function, from the first call of s2n_hmac_new (at       *)
(* 0x622e0) to the test of the result of s2n_crypto_parameters_wipe (at      *)
(* 0x62324, the success) or to the common failure exit (at 0x62350): the     *)
(* two HMAC states, the two session keys and the wipe of the zeroed struct   *)
(* at p, whose address the frame keeps at stackpointer + 32. On success the  *)
(* struct is frozen to its 952 bytes z; on failure either the HMAC states    *)
(* are partial and the keys NULL (a failed s2n_hmac_new), or the HMAC states *)
(* are complete, the second key NULL and the first NULL or new (a failed     *)
(* s2n_session_key_alloc).                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_MID_STMT =
 `!p mds (H:num->byte list->byte list) HL m pc stackpointer tga mcf msf mmf
   nwf dif mdf duf szf fnf xff cpf cnf mlf zf cff sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memcpy_contract mcf ea el ev /\ memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_new_contract cnf ea el ev sk ka kl aeadv blkv cipv ko' /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko' /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1168)),sk + 1168))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (p,952))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 1168)),sk + 1168;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add stackpointer (word 32),8))
         [word_sub stackpointer (word(sk + 1168)),sk + 1168; p,952;
          tlsb,libs2n_tls_size; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 402144) /\
               read SP s = stackpointer /\
               read X0 s = word_add p (word 40) /\
               read (memory :> bytes64(word_add stackpointer (word 32))) s =
               p /\
               read (memory :> bytes(p,952)) s = 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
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
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                    s = word(pc + data_s2n_null_cipher_suite) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read (memory :> bytes64(word_add stackpointer (word 32))) s =
               p /\
               ((read PC s = word(pc + 402212) /\
                 read X0 s = word 0 /\
                 ?z m' cc1 ac1 cc2 ac2 ictx1 ikctx1 octx1 okctx1
                  ictx2 ikctx2 octx2 okctx2.
                   read (memory :> bytes(p,952)) s = z /\
                   read (memory :> bytes(ka,kl)) s = m' /\
                   (!s'. read (memory :> bytes(p,952)) s' = z
                         ==> read (memory :> bytes64 p) s' =
                             word(pc + data_s2n_null_cipher_suite) /\
                             read (memory :> bytes64(word_add p (word 8))) s' =
                             cc1 /\
                             read (memory :> bytes64(word_add p (word 16)))
                                  s' = ac1 /\
                             read (memory :> bytes64(word_add p (word 24)))
                                  s' = cc2 /\
                             read (memory :> bytes64(word_add p (word 32)))
                                  s' = ac2 /\
                             read (memory :> bytes(word_add p (word 280),128))
                                  s' = 0 /\
                             read (memory :> bytes(word_add p (word 712),128))
                                  s' = 0 /\
                             read (memory :> bytes(word_add p (word 904),48))
                                  s' = 0 /\
                             s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                               (word_add p (word 40)) ictx1 ikctx1 octx1
                               okctx1 0 [] [] s' /\
                             s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                               (word_add p (word 472)) ictx2 ikctx2 octx2
                               okctx2 0 [] [] s') /\
                   ALL (\c. !a bs. ~mdr m c a bs)
                       [ictx1; ikctx1; octx1; okctx1;
                        ictx2; ikctx2; octx2; okctx2] /\
                   PAIRWISE (\x y. ~(x = y))
                    [ictx1; ikctx1; octx1; okctx1;
                     ictx2; ikctx2; octx2; okctx2] /\
                   (!q a bs. ~(q = word 0) /\ mdr m q a bs
                             ==> mdr m' q a bs) /\
                   ~(cc1 = word 0) /\ ~(ac1 = word 0) /\
                   ~(cc2 = word 0) /\ ~(ac2 = word 0) /\
                   ~(cc1 = cc2) /\ ~(ac1 = ac2) /\
                   cipv m cc1 = NONE /\ ~(cipv m' cc1 = NONE) /\
                   cipv m cc2 = NONE /\ ~(cipv m' cc2 = NONE) /\
                   blkv m ac1 = NONE /\ blkv m' ac1 = SOME 584 /\
                   blkv m ac2 = NONE /\ blkv m' ac2 = SOME 584 /\
                   ~(aeadv m' ac1 = NONE) /\ ~(aeadv m' ac2 = NONE) /\
                   (!x. ~(x = ac1) /\ ~(x = ac2)
                        ==> aeadv m' x = aeadv m x /\ blkv m' x = blkv m x) /\
                   (!x. ~(x = cc1) /\ ~(x = cc2)
                        ==> cipv m' x = cipv m x)) \/
                (read PC s = word(pc + 402256) /\
                 ?i0 i1 i2 i3 c0 c1 c2 c3 j0 j1 j2 j3 d0 d1 d2 d3 m'.
                   read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes64(word_add p (word 8))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 16))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 24))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 32))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 56))) s = i0 /\
                   read (memory :> bytes64(word_add p (word 88))) s = c0 /\
                   read (memory :> bytes64(word_add p (word 112))) s = i1 /\
                   read (memory :> bytes64(word_add p (word 144))) s = c1 /\
                   read (memory :> bytes64(word_add p (word 168))) s = i2 /\
                   read (memory :> bytes64(word_add p (word 200))) s = c2 /\
                   read (memory :> bytes64(word_add p (word 224))) s = i3 /\
                   read (memory :> bytes64(word_add p (word 256))) s = c3 /\
                   read (memory :> bytes64(word_add p (word 488))) s = j0 /\
                   read (memory :> bytes64(word_add p (word 520))) s = d0 /\
                   read (memory :> bytes64(word_add p (word 544))) s = j1 /\
                   read (memory :> bytes64(word_add p (word 576))) s = d1 /\
                   read (memory :> bytes64(word_add p (word 600))) s = j2 /\
                   read (memory :> bytes64(word_add p (word 632))) s = d2 /\
                   read (memory :> bytes64(word_add p (word 656))) s = j3 /\
                   read (memory :> bytes64(word_add p (word 688))) s = d3 /\
                   ALL (\i. i = word 0 \/ i = word(pc + data_s2n_evp_hash))
                       [i0; i1; i2; i3; j0; j1; j2; j3] /\
                   ALL (\c. c = word 0 \/ mdr m' c 0 [])
                       [c0; c1; c2; c3; d0; d1; d2; d3] /\
                   s2n_tls13_keys_new_gcc13_O2 mdr m
                    [c0; c1; c2; c3; d0; d1; d2; d3] /\
                   s2n_tls13_keys_distinct_gcc13_O2
                    [c0; c1; c2; c3; d0; d1; d2; d3] /\
                   (!q a bs. ~(q = word 0) /\ mdr m q a bs
                             ==> mdr m' q a bs) /\
                   aeadv m' = aeadv m /\ blkv m' = blkv m /\
                   cipv m' = cipv m) \/
                (read PC s = word(pc + 402256) /\
                 ?cc1 ac1 ictx1 ikctx1 octx1 okctx1 ictx2 ikctx2 octx2 okctx2
                  m'.
                   read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes64(word_add p (word 8))) s = cc1 /\
                   read (memory :> bytes64(word_add p (word 16))) s = ac1 /\
                   read (memory :> bytes64(word_add p (word 24))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 32))) s = word 0 /\
                   read (memory :> bytes64(word_add p (word 56))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 88))) s = ictx1 /\
                   read (memory :> bytes64(word_add p (word 112))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 144))) s
                   = ikctx1 /\
                   read (memory :> bytes64(word_add p (word 168))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 200))) s = octx1 /\
                   read (memory :> bytes64(word_add p (word 224))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 256))) s
                   = okctx1 /\
                   read (memory :> bytes64(word_add p (word 488))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 520))) s = ictx2 /\
                   read (memory :> bytes64(word_add p (word 544))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 576))) s
                   = ikctx2 /\
                   read (memory :> bytes64(word_add p (word 600))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 632))) s = octx2 /\
                   read (memory :> bytes64(word_add p (word 656))) s =
                   word(pc + data_s2n_evp_hash) /\
                   read (memory :> bytes64(word_add p (word 688))) s
                   = okctx2 /\
                   ALL (\c. mdr m' c 0 [])
                       [ictx1; ikctx1; octx1; okctx1;
                        ictx2; ikctx2; octx2; okctx2] /\
                   ALL (\c. !a bs. ~mdr m c a bs)
                       [ictx1; ikctx1; octx1; okctx1;
                        ictx2; ikctx2; octx2; okctx2] /\
                   ALL (\c. ~(c = word 0))
                       [ictx1; ikctx1; octx1; okctx1;
                        ictx2; ikctx2; octx2; okctx2] /\
                   PAIRWISE (\x y. ~(x = y))
                    [ictx1; ikctx1; octx1; okctx1;
                     ictx2; ikctx2; octx2; okctx2] /\
                   (!q a bs. ~(q = word 0) /\ mdr m q a bs
                             ==> mdr m' q a bs) /\
                   (cc1 = word 0 /\ ac1 = word 0 /\
                    aeadv m' = aeadv m /\ blkv m' = blkv m /\
                    cipv m' = cipv m \/
                    ~(cc1 = word 0) /\ ~(ac1 = word 0) /\
                    cipv m cc1 = NONE /\ ~(cipv m' cc1 = NONE) /\
                    blkv m ac1 = NONE /\ ~(blkv m' ac1 = NONE) /\
                    ~(aeadv m' ac1 = NONE) /\
                    (!x. ~(x = ac1)
                         ==> aeadv m' x = aeadv m x /\
                             blkv m' x = blkv m x) /\
                    (!x. ~(x = cc1) ==> cipv m' x = cipv m x)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(p,952);
                      memory :> bytes(word_sub stackpointer (word(sk + 1168)),
                                      sk + 1168);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* Small helpers: the value of a component in a state, a fact by its shape.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_VALUE asl c s =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = l) asl)))
  with Failure _ -> failwith "S2N_CPN_VALUE";;

let S2N_CPN_KA s =
  vsubst [s,`s:armstate`] `read (memory :> bytes(ka:int64,kl:num))`;;

let S2N_CPN_FIND asl p = snd(find (fun (_,th) -> p(concl th)) asl);;

let S2N_CPN_HEAD n tm =
  match strip_comb tm with (Const(c,_),_) -> c = n | _ -> false;;

(* S2N_CPN_STEP_TAC with a list of program counters at which it stops        *)

let S2N_CPN_STEPSTOP_TAC stops =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CPN_STEPSTOP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CPN_STEPSTOP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CPN_STEPSTOP_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) ->
    let rec run (asl,w as gl) =
      match (try Some(state_number w + 1) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                    failwith "S2N_CPN_STEPSTOP_TAC: unknown TLS variable")
              | None ->
                  failwith "S2N_CPN_STEPSTOP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The callees for the stack pointer stackpointer + 1168 of the calls.       *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_STACK_FIX = prove
 (`(!(x:int64). word_sub (word_add x (word 1168)) (word 16) =
                word_add x (word 1152)) /\
   (!(x:int64). word_sub (word_add x (word 1168)) (word 32) =
                word_add x (word 1136)) /\
   (!(x:int64). word_sub (word_add x (word 1168)) (word 960) =
                word_add x (word 208))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CPN_CALLEE k th =
  S2N_CPN_ADDR_RULE
   (REWRITE_RULE[S2N_CPN_STACK_FIX]
     (CONV_RULE(ONCE_DEPTH_CONV S2N_CPN_STACK_NORM_CONV)
       (S2N_CPN_REBASE k th)));;

let S2N_CPN_HN_TH =
  S2N_CPN_CALLEE 1168 S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2;;

let S2N_CPN_SKA_TH =
  S2N_CPN_CALLEE 1168
   (S2N_CPN_SPEC_RULE ["cc", `word 0:int64`; "ac", `word 0:int64`]
     (INST_TYPE [`:L`,`:K`]
       S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_CPN_WIPE_TH =
  S2N_CPN_CALLEE 1168
   (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2]
     (S2N_CPN_SPEC_RULE ["cs", `word 0:int64`; "ra", `word 0:int64`;
                         "ci", `word 0:int64`; "dk", `word 0:int64`]
       S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* The calls of the middle part.                                             *)
(* ------------------------------------------------------------------------- *)

(* The state predicates of the callees' posts as facts: for a successful     *)
(* s2n_hmac_new its contexts (the hash-state predicates are dropped, as      *)
(* they say less), otherwise its hash states                                 *)

let S2N_CPN_EXPAND_TAC =
  W(fun (asl,w) ->
    let succ = exists (fun (_,th) -> S2N_CPN_HEAD "s2n_hmac_ctxs_gcc13_O2"
                                      (concl th)) asl in
    (if succ then
       REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
         S2N_CPN_HEAD "s2n_tls13_keys_hstate_gcc13_O2" (concl th))))
     else ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      match strip_comb(concl th) with
        (Const(n,_),_) when n = "s2n_hmac_ctxs_gcc13_O2" ||
                            n = "s2n_tls13_keys_hstate_gcc13_O2" ->
          MAP_EVERY ASSUME_TAC
            (CONJUNCTS(S2N_CPN_ADDR_RULE
              (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2;
                            s2n_tls13_keys_hstate_gcc13_O2] th)))
      | _ -> NO_TAC)) THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC)));;

let S2N_CPN_HN_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let st = S2N_CPN_VALUE asl `read X0:armstate->int64` s in
    let nz = S2N_CPN_FIND asl (fun t ->
               t = mk_neg(mk_eq(st,`word 0:int64`))) in
    let th = REWRITE_RULE[nz] (S2N_CPN_SPEC_RULE ["st",st] S2N_CPN_HN_TH) in
    S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
     ["m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "nwf", `nwf:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    S2N_CPN_EXPAND_TAC);;

let S2N_CPN_SKA_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let key = S2N_CPN_VALUE asl `read X0:armstate->int64` s in
    S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPN_SKA_TH)
     ["key", key;
      "e0", `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "cnf", `cnf:int64`; "mlf", `mlf:int64`;
      "zf", `zf:int64`; "cff", `cff:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "aeadv", `aeadv:num->int64->(num#byte list)option`;
      "blkv", `blkv:num->int64->num option`;
      "cipv", `cipv:num->int64->C option`; "ko", `ko':num->L`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k);;

(* The start of the middle part: the stack window below the frame, the       *)
(* pointers into the struct that are not NULL, and the zero fields of the    *)
(* struct that the calls need                                                *)

let S2N_CPN_MID_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`p:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 1168 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mcf:int64`; `msf:int64`;
    `mmf:int64`; `nwf:int64`; `dif:int64`; `mdf:int64`; `duf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`; `cnf:int64`;
    `mlf:int64`; `zf:int64`; `cff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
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
  SUBGOAL_THEN `aligned 16 (word_add stackpointer (word 1168):int64)`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(CONV_RULE NORMALIZE_ALIGNED_WORD_CONV th)) THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1168 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPN_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:int64 = word 0) /\
                ~(word_add p (word 8):int64 = word 0) /\
                ~(word_add p (word 24):int64 = word 0) /\
                ~(word_add p (word 40):int64 = word 0) /\
                ~(word_add p (word 472):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`p:int64`; `952`; `0`] S2N_CPN_NONZERO) THEN
      REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC S2N_CPN_NONZERO THEN EXISTS_TAC `952` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  let sp32 =
    WORD_RULE `word_add (word_add stackpointer (word 1168)) (word 32) =
               word_add stackpointer (word 1200):int64` in
  REWRITE_TAC[sp32] THEN RULE_ASSUM_TAC(REWRITE_RULE[sp32]) THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),_)),z)
        when c = `memory :> bytes(p:int64,952)` && z = `0` ->
        let w64 = CONJUNCT1 S2N_CPN_ZERO_WORDS in
        MAP_EVERY (fun k ->
          ASSUME_TAC(S2N_CPN_ADDR_RULE(MATCH_MP w64 (CONJ th
            (ARITH_RULE(mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k) `8`)
              `952`))))))
          [0; 8; 16; 24; 32; 488; 520; 544; 576; 600; 632; 656; 688] THEN
        MAP_EVERY (fun k ->
          ASSUME_TAC(S2N_CPN_ADDR_RULE(MATCH_MP S2N_CPN_ZERO_SUB (CONJ th
            (ARITH_RULE(mk_binop `(<=):num->num->bool`
              (mk_binop `(+):num->num->num` (mk_small_numeral k) `432`)
              `952`))))))
          [40; 472]
    | _ -> failwith "S2N_CPN_MID_SETUP_TAC: zero struct");;

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC along the paths of the middle part, through the     *)
(* frames of the calls from the contents m at the start: facts for single    *)
(* contexts, applied forwards at the ends of the paths (MESON on all the     *)
(* facts of a path runs out of memory).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_PUSH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m1 m2 c.
     evp_md_ctx_frame mdr ko m1 (word 0) m2 /\ ~(c = word 0) /\
     mdr m1 c 0 []
     ==> mdr m2 c 0 []`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_CPN_NEWBACK = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 d.
     evp_md_ctx_frame mdr ko m (word 0) m1 /\
     (d = word 0 \/ !a bs. ~mdr m1 d a bs)
     ==> (d = word 0 \/ !a bs. ~mdr m d a bs)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_CPN_NEWBACK_NZ = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 d.
     evp_md_ctx_frame mdr ko m (word 0) m1 /\
     (d = word 0 \/ !a bs. ~mdr m1 d a bs) /\ ~(d = word 0)
     ==> !a bs. ~mdr m d a bs`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_CPN_NEW_NZ = prove
 (`!(mdr:num->int64->num->byte list->bool) m c.
     (c = word 0 \/ !a bs. ~mdr m c a bs) /\ ~(c = word 0)
     ==> !a bs. ~mdr m c a bs`,
  MESON_TAC[]);;

let S2N_CPN_CROSS = prove
 (`!(mdr:num->int64->num->byte list->bool) m1 c d.
     mdr m1 c 0 [] /\ (d = word 0 \/ !a bs. ~mdr m1 d a bs)
     ==> (c = d ==> c = word 0)`,
  MESON_TAC[]);;

let S2N_CPN_CROSS_NZ = prove
 (`!(mdr:num->int64->num->byte list->bool) m1 c d.
     mdr m1 c 0 [] /\ (d = word 0 \/ !a bs. ~mdr m1 d a bs) /\
     ~(d = word 0)
     ==> ~(c = d)`,
  MESON_TAC[]);;

let S2N_CPN_KFRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1.
     evp_md_ctx_frame mdr ko m (word 0) m1
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
         ko m1 = ko m`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_CPN_KTRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2.
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
     ko m1 = ko m /\ evp_md_ctx_frame mdr ko m1 (word 0) m2
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         ko m2 = ko m`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_CPN_TIE_AEAD = prove
 (`!(ko:num->K) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) m m1.
     ko m1 = ko m /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> aeadv m1 = aeadv m /\ blkv m1 = blkv m /\ cipv m1 = cipv m`,
  MESON_TAC[]);;

let S2N_CPN_TIE_MDR = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko':num->L) m2 m3.
     ko' m3 = ko' m2 /\ (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2)
     ==> mdr m3 = mdr m2`,
  MESON_TAC[]);;

let S2N_CPN_AEAD_KO = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m' xa xb xc.
     aead_frame aeadv blkv cipv ko' m xa xb xc m' ==> ko' m' = ko' m`,
  REWRITE_TAC[aead_frame] THEN MESON_TAC[]);;

let S2N_CPN_NOCHANGE = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m3 m4.
     aead_frame aeadv blkv cipv ko' m3 {} {} {} m4
     ==> aeadv m4 = aeadv m3 /\ blkv m4 = blkv m3 /\ cipv m4 = cipv m3`,
  REWRITE_TAC[aead_frame; NOT_IN_EMPTY; FUN_EQ_THM] THEN MESON_TAC[]);;

(* The first key: its objects relative to the start                          *)

let S2N_CPN_KEY1 = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m2 m3 cc ac.
     aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m /\
     cipv m2 cc = NONE /\ blkv m2 ac = NONE /\
     aead_frame aeadv blkv cipv ko' m2 {ac} {ac} {cc} m3
     ==> cipv m cc = NONE /\ blkv m ac = NONE /\
         (!x. ~(x = ac) ==> aeadv m3 x = aeadv m x /\ blkv m3 x = blkv m x) /\
         (!x. ~(x = cc) ==> cipv m3 x = cipv m x)`,
  REWRITE_TAC[aead_frame; IN_SING] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* The two keys after the second allocation                                  *)

let S2N_CPN_KEYS2 = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m3 m4 cc1 ac1 cc2 ac2.
     ~(cipv m3 cc1 = NONE) /\ blkv m3 ac1 = SOME 584 /\
     aeadv m3 ac1 = SOME(0,[]) /\
     cipv m3 cc2 = NONE /\ blkv m3 ac2 = NONE /\
     aead_frame aeadv blkv cipv ko' m3 {ac2} {ac2} {cc2} m4
     ==> ~(cc1 = cc2) /\ ~(ac1 = ac2) /\
         ~(cipv m4 cc1 = NONE) /\ ~(aeadv m4 ac1 = NONE) /\
         blkv m4 ac1 = SOME 584`,
  REWRITE_TAC[aead_frame; IN_SING] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(cc1:int64 = cc2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((cipv:num->int64->C option) m3 cc2 = NONE)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ac1:int64 = ac2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `blkv (m3:num) (ac2:int64) = SOME 584` THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The HMAC states that s2n_crypto_parameters_wipe leaves, frozen to their   *)
(* 432 bytes (as in s2n_crypto_parameters_wipe_proof.ml).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_SUBREAD2 = prove
 (`!(a:int64) b n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(b,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add b (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(c:int64) t.
      read (memory :> bytes(word_add c (word k),l)) t =
      (read (memory :> bytes(c,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CPN_READ_AS_BYTES = prove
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

let S2N_CPN_HMAC_COPY = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st st' ictx ikctx octx
    okctx alg key msg s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st',432)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st' ictx ikctx octx okctx alg
            key msg s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 432
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st' (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CPN_SUBREAD2 THEN
    EXISTS_TAC `432` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_CPN_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CPN_HMAC_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s0.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s0
     ==> !a s. read (memory :> bytes(a,432)) s =
               read (memory :> bytes(st,432)) s0
               ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m a ictx ikctx octx
                     okctx alg key msg s`,
  MESON_TAC[S2N_CPN_HMAC_COPY]);;

(* The reads of the struct at another state with the same 952 bytes          *)

let S2N_CPN_SUB952 = prove
 (`!(p:int64) s s' k l.
     read (memory :> bytes(p,952)) s' = read (memory :> bytes(p,952)) s /\
     k + l <= 952
     ==> read (memory :> bytes(word_add p (word k),l)) s' =
         read (memory :> bytes(word_add p (word k),l)) s`,
  MESON_TAC[S2N_CPN_SUBREAD2]);;

let S2N_CPN_SUB952_64 = prove
 (`!(p:int64) s s' k.
     read (memory :> bytes(p,952)) s' = read (memory :> bytes(p,952)) s /\
     k + 8 <= 952
     ==> read (memory :> bytes64(word_add p (word k))) s' =
         read (memory :> bytes64(word_add p (word k))) s`,
  REWRITE_TAC[S2N_CPN_READ_AS_BYTES] THEN MESON_TAC[S2N_CPN_SUB952]);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths of the middle part.                                 *)
(* ------------------------------------------------------------------------- *)

(* The facts of a path along the frames of its calls from m (the first one   *)
(* from each contents), with the contexts read from the struct at the state  *)
(* s: the relations of the contexts at the last contents, that they are new  *)
(* and different, the relations of the other contexts kept, the AEAD and     *)
(* cipher objects; added as assumptions, expanded                            *)

let S2N_CPN_FRAME_FROM asl a =
  try Some(S2N_CPN_FIND asl (fun t ->
    match strip_comb t with
      (Const("evp_md_ctx_frame",_),[_;_;x;_;_]) -> x = a
    | (Const("aead_frame",_),[_;_;_;_;x;_;_;_;_]) -> x = a
    | _ -> false))
  with Failure _ -> None;;

let S2N_CPN_FRAMES asl =
  let rec chain a =
    match S2N_CPN_FRAME_FROM asl a with
      Some th -> th::chain (last(snd(strip_comb(concl th))))
    | None -> [] in
  chain `m:num`;;

let S2N_CPN_BYTES64_READ a s =
  vsubst [a,`a:int64`; s,`s:armstate`]
   `read (memory :> bytes64 a) (s:armstate)`;;

let S2N_CPN_MEMVAL asl a s =
  S2N_CPN_VALUE asl (rator(S2N_CPN_BYTES64_READ a s)) s;;

let S2N_CPN_PADDR k =
  mk_comb(`word_add (p:int64)`,mk_comb(`word:num->int64`,mk_small_numeral k));;

let S2N_CPN_CTXS asl s =
  map (fun k -> S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s);;

let S2N_CPN_ASSUME_ALL ths =
  MAP_EVERY (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) ths;;

let S2N_CPN_EXPAND_RULE =
  CONV_RULE(REWRITE_CONV[s2n_tls13_keys_new_gcc13_O2;
                         s2n_tls13_keys_distinct_gcc13_O2; ALL; PAIRWISE]);;

let S2N_CPN_MID_FACTS_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let fact t = S2N_CPN_FIND asl (fun t' -> t' = t) in
    let frs = S2N_CPN_FRAMES asl in
    let fr1 = hd frs in
    let m1 = last(snd(strip_comb(concl fr1))) in
    let cs = S2N_CPN_CTXS asl s [88; 144; 200; 256]
    and ds = S2N_CPN_CTXS asl s [520; 576; 632; 688] in
    let newth l mm = S2N_CPN_FIND asl (fun t ->
      match strip_comb t with
        (Const("s2n_tls13_keys_new_gcc13_O2",_),[_;mm';l']) ->
          mm' = mm && l' = mk_list(l,`:int64`)
      | _ -> false) in
    let distth l = S2N_CPN_FIND asl (fun t ->
      match strip_comb t with
        (Const("s2n_tls13_keys_distinct_gcc13_O2",_),[l']) ->
          l' = mk_list(l,`:int64`)
      | _ -> false) in
    let k1 = MATCH_MP S2N_CPN_KFRAME fr1 in
    let tie = S2N_CPN_FIND asl (fun t -> is_forall t &&
      free_in `aeadv:num->int64->(num#byte list)option` t &&
      free_in `ko:num->K` t) in
    let tie' = S2N_CPN_FIND asl (fun t -> is_forall t &&
      free_in `ko':num->L` t &&
      free_in `mdr:num->int64->num->byte list->bool` t) in
    let new1 = S2N_CPN_EXPAND_RULE (newth cs `m:num`) in
    if length frs = 1 then
      (* the first s2n_hmac_new failed *)
      let dist1 = S2N_CPN_EXPAND_RULE (distth cs) in
      let aw = MATCH_MP S2N_CPN_TIE_AEAD (CONJ (CONJUNCT2 k1) tie) in
      S2N_CPN_ASSUME_ALL [new1; dist1; k1; aw]
    else
    let fr2 = el 1 frs in
    let m2 = last(snd(strip_comb(concl fr2))) in
    let new2 = newth ds m1 in
    let new2s = CONJUNCTS(S2N_CPN_EXPAND_RULE new2) in
    let k2 = MATCH_MP S2N_CPN_KTRANS (CONJ (CONJUNCT1 k1)
                (CONJ (CONJUNCT2 k1) fr2)) in
    let aw2 = MATCH_MP S2N_CPN_TIE_AEAD (CONJ (CONJUNCT2 k2) tie) in
    let rel1 c = fact(list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                                   [m1; c; `0`; `[]:byte list`])) in
    let nz c = fact(mk_neg(mk_eq(c,`word 0:int64`))) in
    let push c = MATCH_MP S2N_CPN_PUSH (CONJ fr2 (CONJ (nz c) (rel1 c))) in
    let pushes = map push cs in
    if length frs = 2 then
      (* the second s2n_hmac_new failed *)
      let backs = map (fun th -> MATCH_MP S2N_CPN_NEWBACK (CONJ fr1 th))
                      new2s in
      let crosses = flat(map (fun c -> map (fun th ->
                      MATCH_MP S2N_CPN_CROSS (CONJ (rel1 c) th)) new2s) cs) in
      let dist2 = S2N_CPN_EXPAND_RULE (distth ds) in
      S2N_CPN_ASSUME_ALL ([new1; k2; aw2; dist2] @ pushes @ backs @ crosses)
    else
      (* a call of s2n_session_key_alloc failed: the AWS-LC digest state is  *)
      (* that of m2                                                          *)
      let afs = tl(tl frs) in
      let mlast = last(snd(strip_comb(concl(last afs)))) in
      let mdreqs = map (fun af -> MATCH_MP S2N_CPN_TIE_MDR
                          (CONJ (MATCH_MP S2N_CPN_AEAD_KO af) tie')) afs in
      let nzd d = fact(mk_neg(mk_eq(d,`word 0:int64`))) in
      let backs = map2 (fun d th -> MATCH_MP S2N_CPN_NEWBACK_NZ
                          (CONJ fr1 (CONJ th (nzd d)))) ds new2s in
      let news1 = map2 (fun c th -> MATCH_MP S2N_CPN_NEW_NZ (CONJ th (nz c)))
                    cs (CONJUNCTS new1) in
      let crosses = flat(map (fun c -> map2 (fun d th ->
                      MATCH_MP S2N_CPN_CROSS_NZ
                        (CONJ (rel1 c) (CONJ th (nzd d)))) ds new2s) cs) in
      let nochanges = mapfilter (fun af ->
                        MATCH_MP S2N_CPN_NOCHANGE af) afs in
      let keys = if length afs = 2 then
        let af3 = hd afs in
        let cc = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR 8) s
        and ac = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR 16) s in
        let ccn = fact(mk_eq(list_mk_comb(`cipv:num->int64->C option`,
                               [m2; cc]),`NONE:C option`))
        and acn = fact(mk_eq(list_mk_comb(`blkv:num->int64->num option`,
                               [m2; ac]),`NONE:num option`)) in
        [MATCH_MP S2N_CPN_KEY1
          (end_itlist CONJ (CONJUNCTS aw2 @ [ccn; acn; af3]))]
        else [] in
      ignore mlast;
      S2N_CPN_ASSUME_ALL ([k2; aw2] @ mdreqs @ pushes @ backs @ news1 @
                          crosses @ nochanges @ keys));;

(* The witnesses of the existentials of a postcondition from the reads of    *)
(* the state in its conjuncts                                                *)

let S2N_CPN_EXISTS_READ_TAC (asl,w as g) =
  let xs,body = strip_exists w in
  let cjs = conjuncts body in
  let wit x =
    let c = find (fun t -> is_eq t && rand t = x &&
                           (match lhand t with
                              Comb(Comb(Const("read",_),_),_) -> true
                            | _ -> false)) cjs in
    let l = lhand c in
    rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = l) asl))) in
  MAP_EVERY (EXISTS_TAC o wit) xs g;;

let S2N_CPN_MID_FAIL_END_TAC b2 =
  S2N_CPN_MID_FACTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_CPN_FRAME_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ2_TAC THEN (if b2 then DISJ2_TAC else DISJ1_TAC) THEN
         CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
         S2N_CPN_EXISTS_READ_TAC THEN
         REWRITE_TAC[ALL; PAIRWISE; s2n_tls13_keys_new_gcc13_O2;
                     s2n_tls13_keys_distinct_gcc13_O2] THEN
         ASM_REWRITE_TAC[option_DISTINCT]];;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_wipe after the four allocations: its preconditions  *)
(* about the objects of AWS-LC from the facts of the path (the two keys from *)
(* KEYS2), and its HMAC states frozen to their 432 bytes z1 and z2.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_WIPE_TAC ex k =
  S2N_CPN_MID_FACTS_TAC THEN
  W(fun (asl,w) ->
    let s = rand w in
    let v k = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s in
    let fact t = S2N_CPN_FIND asl (fun t' -> t' = t) in
    let frs = S2N_CPN_FRAMES asl in
    let af4 = el 3 frs in
    let args = snd(strip_comb(concl af4)) in
    let m3 = el 4 args and m4 = el 8 args in
    let cipv = `cipv:num->int64->C option`
    and blkv = `blkv:num->int64->num option`
    and aeadv = `aeadv:num->int64->(num#byte list)option` in
    let rd f mm x = list_mk_comb(f,[mm;x]) in
    let cc1 = v 8 and ac1 = v 16 and cc2 = v 24 and ac2 = v 32 in
    let hyps =
      [fact(mk_neg(mk_eq(rd cipv m3 cc1,`NONE:C option`)));
       fact(mk_eq(rd blkv m3 ac1,`SOME 584`));
       fact(mk_eq(rd aeadv m3 ac1,`SOME(0,[]:byte list)`));
       fact(mk_eq(rd cipv m3 cc2,`NONE:C option`));
       fact(mk_eq(rd blkv m3 ac2,`NONE:num option`)); af4] in
    let kth = MATCH_MP S2N_CPN_KEYS2 (end_itlist CONJ hyps) in
    let a2 = fact(mk_eq(rd aeadv m4 ac2,`SOME(0,[]:byte list)`)) in
    let a2th = EQT_ELIM(REWRITE_CONV[a2; option_DISTINCT]
                 (mk_neg(mk_eq(rd aeadv m4 ac2,
                               `NONE:(num#byte list)option`)))) in
    S2N_CPN_ASSUME_ALL [kth; a2th]) THEN
  W(fun (asl,w) ->
    let s = rand w in
    let v k = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s in
    let nz = S2N_CPN_FIND asl (fun t -> t = `~(p:int64 = word 0)`) in
    let th = REWRITE_RULE[nz]
               (S2N_CPN_SPEC_RULE ["params", `p:int64`] S2N_CPN_WIPE_TH) in
    S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
     ["cc1", v 8; "ac1", v 16; "cc2", v 24;
      "ac2", v 32; "ictx1", v 88; "ikctx1", v 144; "octx1", v 200;
      "okctx1", v 256; "ictx2", v 520; "ikctx2", v 576; "octx2", v 632;
      "okctx2", v 688; "mds", `mds:num->int64`;
      "H", `H:num->byte list->byte list`; "HL", `HL:num->num`;
      "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "mcf", `mcf:int64`; "msf", `msf:int64`;
      "dif", `dif:int64`; "mdf", `mdf:int64`; "duf", `duf:int64`;
      "szf", `szf:int64`; "fnf", `fnf:int64`; "xff", `xff:int64`;
      "cpf", `cpf:int64`; "mmf", `mmf:int64`;
      "acf", `read (memory :> bytes64
                (word(pc + got_EVP_AEAD_CTX_cleanup))) s`;
      "ccf", `read (memory :> bytes64
                (word(pc + got_EVP_CIPHER_CTX_cleanup))) s`;
      "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "aeadv", `aeadv:num->int64->(num#byte list)option`;
      "blkv", `blkv:num->int64->num option`;
      "cipv", `cipv:num->int64->C option`; "ko'", `ko':num->L`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k) THEN
  REPEAT S2N_CPN_COND_TAC THEN
  W(fun (asl,w) ->
    let s' = rand w in
    let sts = filter (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("s2n_hmac_state_gcc13_O2",_),l) -> last l = s'
      | _ -> false) asl in
    MAP_EVERY (fun (_,hth) ->
      ASSUME_TAC(MATCH_MP S2N_CPN_HMAC_FROZEN hth) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl hth)))
      sts THEN
    ABBREV_TAC (mk_eq(`z1:num`,
      vsubst [s',`s:armstate`]
        `read (memory :> bytes(word_add (p:int64) (word 40),432)) s`)) THEN
    ABBREV_TAC (mk_eq(`z2:num`,
      vsubst [s',`s:armstate`]
        `read (memory :> bytes(word_add (p:int64) (word 472),432)) s`)));;

(* A context new at m is not one at which a relation held                    *)

let S2N_CPN_NEWQ = prove
 (`!(mdr:num->int64->num->byte list->bool) m q c a bs.
     (!a bs. ~mdr m c a bs) /\ mdr m q a bs ==> ~(q = c)`,
  MESON_TAC[]);;

(* The success: the frame of the wipe composed with the earlier ones         *)

let S2N_CPN_END_OK = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m3 m4 m5
    c0 c1 c2 c3 d0 d1 d2 d3 cc1 ac1 cc2 ac2.
     ALL (\c. !a bs. ~mdr m c a bs) [c0; c1; c2; c3; d0; d1; d2; d3] /\
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m4 q a bs) /\
     (!x. ~(x = ac1) ==> aeadv m3 x = aeadv m x /\ blkv m3 x = blkv m x) /\
     (!x. ~(x = cc1) ==> cipv m3 x = cipv m x) /\
     cipv m3 cc2 = NONE /\ blkv m3 ac2 = NONE /\
     ~(cc1 = cc2) /\ ~(ac1 = ac2) /\
     aead_frame aeadv blkv cipv ko' m3 {ac2} {ac2} {cc2} m4 /\
     (!q a bs.
        ~MEM q [c0; c1; c2; c3; d0; d1; d2; d3] /\ mdr m4 q a bs
        ==> mdr m5 q a bs) /\
     (!p. ~(p = ac1) /\ ~(p = ac2) ==> aeadv m5 p = aeadv m4 p) /\
     blkv m5 = blkv m4 /\
     (!p. ~(p = cc1) /\ ~(p = cc2) ==> cipv m5 p = cipv m4 p)
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m5 q a bs) /\
         cipv m cc2 = NONE /\ blkv m ac2 = NONE /\
         (!x. ~(x = ac1) /\ ~(x = ac2)
              ==> aeadv m5 x = aeadv m x /\ blkv m5 x = blkv m x) /\
         (!x. ~(x = cc1) /\ ~(x = cc2) ==> cipv m5 x = cipv m x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aead_frame; IN_SING; ALL] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:int64`; `a:num`; `bs:byte list`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(mdr:num->int64->num->byte list->bool) m4 q a bs`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           free_in `m4:num` (concl th) && free_in `m:num` (concl th) &&
           free_in `mdr:num->int64->num->byte list->bool` (concl th)
        then MATCH_MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun c ->
      MP_TAC(ISPECL [`mdr:num->int64->num->byte list->bool`; `m:num`;
                     `q:int64`; c; `a:num`; `bs:byte list`] S2N_CPN_NEWQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [`c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`;
      `d0:int64`; `d1:int64`; `d2:int64`; `d3:int64`] THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         free_in `m5:num` (concl th) &&
         free_in `mdr:num->int64->num->byte list->bool` (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[MEM; DE_MORGAN_THM];
    MESON_TAC[ASSUME `!x. ~(x = cc1)
                          ==> (cipv:num->int64->C option) m3 x = cipv m x`;
              ASSUME `(cipv:num->int64->C option) m3 cc2 = NONE`;
              ASSUME `~(cc1:int64 = cc2)`];
    MESON_TAC[ASSUME `!x. ~(x = ac1)
                          ==> (aeadv:num->int64->(num#byte list)option) m3 x =
                              aeadv m x /\
                              (blkv:num->int64->num option) m3 x = blkv m x`;
              ASSUME `(blkv:num->int64->num option) m3 ac2 = NONE`;
              ASSUME `~(ac1:int64 = ac2)`];
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the success path: the struct frozen to its 952 bytes, the      *)
(* objects of AWS-LC from END_OK.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_GUARD_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Const("!",_),Abs(sv,bod)) when type_of sv = `:armstate` ->
        let s = rand(rhs(lhand bod)) in
        X_GEN_TAC sv THEN DISCH_THEN(fun h ->
          let i64 k = REWRITE_RULE[WORD_ADD_0]
            (MP (SPECL [`p:int64`; s; sv; mk_small_numeral k]
                   S2N_CPN_SUB952_64)
                (CONJ h (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binop `(<=):num->num->bool`
                      (mk_binop `(+):num->num->num`
                         (mk_small_numeral k) `8`) `952`))))) in
          let ib (k,l) =
            MP (SPECL [`p:int64`; s; sv; mk_small_numeral k;
                       mk_small_numeral l] S2N_CPN_SUB952)
               (CONJ h (EQT_ELIM(NUM_REDUCE_CONV
                  (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num`
                        (mk_small_numeral k) (mk_small_numeral l))
                     `952`)))) in
          let insts = map i64 [0; 8; 16; 24; 32] @
                      map ib [280,128; 712,128; 904,48; 40,432; 472,432] in
          REPEAT CONJ_TAC THEN
          FIRST [REWRITE_TAC insts THEN ASM_REWRITE_TAC[] THEN NO_TAC;
                 FIRST_ASSUM(fun th ->
                   if is_forall(concl th) &&
                      S2N_CPN_HEAD "s2n_hmac_state_gcc13_O2"
                        (rand(snd(strip_forall(concl th))))
                   then MATCH_MP_TAC th else NO_TAC) THEN
                 REWRITE_TAC insts THEN ASM_REWRITE_TAC[] THEN NO_TAC])
    | _ -> NO_TAC);;

let S2N_CPN_GUARD_CTXS asl z =
  let th = S2N_CPN_FIND asl (fun t ->
    is_forall t &&
    (let b = snd(strip_forall t) in
     is_imp b && rhs(lhand b) = z &&
     S2N_CPN_HEAD "s2n_hmac_state_gcc13_O2" (rand b))) in
  let args = snd(strip_comb(rand(snd(strip_forall(concl th))))) in
  [el 6 args; el 7 args; el 8 args; el 9 args];;

let S2N_CPN_MID_OK_END_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let v k = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s in
    let frs = S2N_CPN_FRAMES asl in
    let af4 = el 3 frs in
    let args = snd(strip_comb(concl af4)) in
    let m3 = el 4 args and m4 = el 8 args in
    let m5 = S2N_CPN_VALUE asl (S2N_CPN_KA s) s in
    let cs = S2N_CPN_GUARD_CTXS asl `z1:num`
    and ds = S2N_CPN_GUARD_CTXS asl `z2:num` in
    let cc1 = v 8 and ac1 = v 16 and cc2 = v 24 and ac2 = v 32 in
    let lem = ISPECL
      ([`mdr:num->int64->num->byte list->bool`;
        `aeadv:num->int64->(num#byte list)option`;
        `blkv:num->int64->num option`; `cipv:num->int64->C option`;
        `ko':num->L`; `m:num`; m3; m4; m5] @ cs @ ds @
       [cc1; ac1; cc2; ac2]) S2N_CPN_END_OK in
    MP_TAC lem THEN ANTS_TAC THENL
     [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
    FIRST
     [S2N_CPN_FRAME_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      DISJ1_TAC THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       ([mk_comb(`read (memory :> bytes(p:int64,952))`,s); m5;
         cc1; ac1; cc2; ac2] @ cs @ ds) THEN
      REPEAT CONJ_TAC THEN
      FIRST [REFL_TAC;
             S2N_CPN_GUARD_TAC;
             REWRITE_TAC[ALL; PAIRWISE] THEN
             ASM_REWRITE_TAC[option_DISTINCT] THEN NO_TAC]]);;

(* The end of a path of the middle part, by its program counter and its      *)
(* calls                                                                     *)

let S2N_CPN_MID_END_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let pcv = S2N_CPN_VALUE asl `read PC:armstate->int64` s in
    if pcv = `word(pc + 402212):int64` then S2N_CPN_MID_OK_END_TAC
    else S2N_CPN_MID_FAIL_END_TAC (length(S2N_CPN_FRAMES asl) >= 3));;

let S2N_CPN_MID = prove
 (S2N_CPN_MID_STMT,
  let ex = S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_EXEC in
  S2N_CPN_MID_SETUP_TAC THEN
  S2N_CPN_RUN_TAC (S2N_CPN_STEPSTOP_TAC [402212; 402256]
    (ex, [layout "s2n_hmac_new", S2N_CPN_HN_TAC ex;
          layout "s2n_session_key_alloc", S2N_CPN_SKA_TAC ex;
          layout "s2n_crypto_parameters_wipe", S2N_CPN_WIPE_TAC ex]))
   [VAL_EQ_0] THEN
  S2N_CPN_MID_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_free on a partial struct, and the frees of a NULL   *)
(* pointer and of the empty blob.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_AWS_HF = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 l1 l2.
     s2n_hmac_frame mdr ko m l1 m1 /\ s2n_hmac_frame mdr ko m1 l2 m2 /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m`,
  REWRITE_TAC[s2n_hmac_frame] THEN MESON_TAC[]);;

let S2N_CPN_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 144):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 144 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPN_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_CPN_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_free on a struct whose HMAC states are partial (as  *)
(* s2n_hmac_new leaves them when it fails, in the forms of                   *)
(* s2n_tls13_keys_init_spec.ml) and whose keys are NULL, from its code and   *)
(* S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2: the result is 0 and the block is freed *)
(* if both s2n_hmac_free calls succeed, and otherwise -1 with the block      *)
(* still allocated.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_PART_HFRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 c0 c1 c2 c3 d.
     (d = word 0 \/ mdr m d 0 []) /\
     s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m1 /\
     (c0 = d ==> c0 = word 0) /\ (c1 = d ==> c1 = word 0) /\
     (c2 = d ==> c2 = word 0) /\ (c3 = d ==> c3 = word 0)
     ==> (d = word 0 \/ mdr m1 d 0 [])`,
  REWRITE_TAC[s2n_hmac_frame; MEM] THEN MESON_TAC[]);;

let S2N_CPN_FP_AWS = prove
 (`(!(mdr:num->int64->num->byte list->bool) (ko:num->K)
     (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
     (cipv:num->int64->C option) m m1 c0 c1 c2 c3 d0 d1 d2 d3.
      s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m1 /\
      (!m1 m2. ko m1 = ko m2
               ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                   cipv m1 = cipv m2)
      ==> (!q a bs. ~MEM q [c0; c1; c2; c3; d0; d1; d2; d3] /\ mdr m q a bs
                    ==> mdr m1 q a bs) /\
          (!x. ~(x = word 0)
               ==> aeadv m1 x = aeadv m x /\ blkv m1 x = blkv m x /\
                   cipv m1 x = cipv m x)) /\
   (!(mdr:num->int64->num->byte list->bool) (ko:num->K)
     (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
     (cipv:num->int64->C option) m m1 m2 c0 c1 c2 c3 d0 d1 d2 d3.
      s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m1 /\
      s2n_hmac_frame mdr ko m1 [d0; d1; d2; d3] m2 /\
      (!m1 m2. ko m1 = ko m2
               ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                   cipv m1 = cipv m2)
      ==> (!q a bs. ~MEM q [c0; c1; c2; c3; d0; d1; d2; d3] /\ mdr m q a bs
                    ==> mdr m2 q a bs) /\
          (!x. ~(x = word 0)
               ==> aeadv m2 x = aeadv m x /\ blkv m2 x = blkv m x /\
                   cipv m2 x = cipv m x)) /\
   (!(mdr:num->int64->num->byte list->bool) (ko:num->K)
     (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
     (cipv:num->int64->C option) (ko':num->L) m m1 m2 m3 m4
     c0 c1 c2 c3 d0 d1 d2 d3.
      s2n_hmac_frame mdr ko m [c0; c1; c2; c3] m1 /\
      s2n_hmac_frame mdr ko m1 [d0; d1; d2; d3] m2 /\
      aead_frame aeadv blkv cipv ko' m2 {word 0} {word 0} {word 0} m3 /\
      aead_frame aeadv blkv cipv ko' m3 {word 0} {word 0} {word 0} m4 /\
      (!m1 m2. ko m1 = ko m2
               ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                   cipv m1 = cipv m2) /\
      (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2)
      ==> (!q a bs. ~MEM q [c0; c1; c2; c3; d0; d1; d2; d3] /\ mdr m q a bs
                    ==> mdr m4 q a bs) /\
          (!x. ~(x = word 0)
               ==> aeadv m4 x = aeadv m x /\ blkv m4 x = blkv m x /\
                   cipv m4 x = cipv m x))`,
  REWRITE_TAC[s2n_hmac_frame; aead_frame; IN_SING; MEM; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

(* The callees for the stack pointer stackpointer + 112 of the calls in      *)
(* s2n_crypto_parameters_free                                                *)

let S2N_CPN_FP_HF_TH =
  S2N_CPN_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPN_STACK_NORM_CONV)
     (S2N_CPN_REBASE 112
       (REWRITE_RULE[s2n_tls13_keys_hstate_gcc13_O2;
                     s2n_tls13_keys_distinct_gcc13_O2]
         S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2)));;

let S2N_CPN_FP_SKF_TH =
  S2N_CPN_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPN_STACK_NORM_CONV)
     (S2N_CPN_REBASE 112
       (S2N_CPN_SPEC_RULE ["cc", `word 0:int64`; "ac", `word 0:int64`]
         (INST_TYPE [`:L`,`:K`]
           S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))));;

let S2N_CPN_FP_FO_TH =
  S2N_CPN_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPN_STACK_NORM_CONV)
     (S2N_CPN_SPEC_RULE
       ["size", `word 952:int32`; "ini", `word 1:byte`;
        "stackpointer", `word_add stackpointer (word 112):int64`]
       S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_CPN_FP_HF_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let st = S2N_CPN_VALUE asl `read X0:armstate->int64` s in
    let first = (st = `word_add p (word 40):int64`) in
    let is,cs = if first then
        [`i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`],
        [`c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`]
      else
        [`j0:int64`; `j1:int64`; `j2:int64`; `j3:int64`],
        [`d0:int64`; `d1:int64`; `d2:int64`; `d3:int64`] in
    let mcur = S2N_CPN_VALUE asl (S2N_CPN_KA s) s in
    (if first then ALL_TAC else
     let fr = S2N_CPN_FIND asl (fun t -> S2N_CPN_HEAD "s2n_hmac_frame" t &&
                                         last(snd(strip_comb t)) = mcur) in
     let pre t = S2N_CPN_FIND asl (fun t' -> t' = t) in
     let cx = [`c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`] in
     MAP_EVERY (fun d ->
       let dth = pre(mk_disj(mk_eq(d,`word 0:int64`),
                    list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                                 [`m:num`; d; `0`; `[]:byte list`]))) in
       let nths = map (fun c -> pre(mk_imp(mk_eq(c,d),
                                           mk_eq(c,`word 0:int64`)))) cx in
       ASSUME_TAC(MATCH_MP S2N_CPN_PART_HFRAME
         (end_itlist CONJ (dth::fr::nths)))) cs) THEN
    let nz = S2N_CPN_FIND asl (fun t ->
               t = mk_neg(mk_eq(st,`word 0:int64`))) in
    let hth =
      REWRITE_RULE[nz] (S2N_CPN_SPEC_RULE ["st",st] S2N_CPN_FP_HF_TH) in
    S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, hth)
     ["i0", el 0 is; "i1", el 1 is; "i2", el 2 is;
      "i3", el 3 is; "c0", el 0 cs; "c1", el 1 cs; "c2", el 2 cs;
      "c3", el 3 cs; "m", mcur; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "fcf", `fcf:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    REPEAT S2N_CPN_COND_TAC);;

let S2N_CPN_FP_SKF_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let key = S2N_CPN_VALUE asl `read X0:armstate->int64` s in
    let mcur = S2N_CPN_VALUE asl (S2N_CPN_KA s) s in
    S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPN_FP_SKF_TH)
     ["key", key; "m", mcur; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "cff", `cff:int64`; "aff", `aff:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "aeadv", `aeadv:num->int64->(num#byte list)option`;
      "blkv", `blkv:num->int64->num option`;
      "cipv", `cipv:num->int64->C option`; "ko", `ko':num->L`;
      "ea", `ea:int64`; "el", `el:num`; "ev", `ev:num`] k);;

let S2N_CPN_FP_FO_TAC ex k =
  S2N_CPN_WFACT_TAC 1 THEN
  S2N_CPN_SUB_TAC (ex,S2N_CPN_FP_FO_TH)
   [`pp:int64`; `p:int64`; `h:H`;
    `cont:int64#num->num`; `(free:H->int64->H) h p`; `pc:num`;
    `read X30 s`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k THEN
  REPEAT S2N_CPN_COND_TAC;;

let S2N_CPN_FP_AWS_TAC =
  W(fun (asl,w) ->
    let afs = filter (fun (_,th) -> S2N_CPN_HEAD "aead_frame" (concl th)) asl
    and hfs = filter (fun (_,th) -> S2N_CPN_HEAD "s2n_hmac_frame" (concl th))
                     asl in
    let arg i th = el i (snd(strip_comb(concl th))) in
    let tie = S2N_CPN_FIND asl (fun t ->
      is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
           Comb(Var("ko",_),_)),_)),_) -> true
       | _ -> false))
    and tie' = S2N_CPN_FIND asl (fun t ->
      is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
           Comb(Var("ko'",_),_)),_)),_) -> true
       | _ -> false)) in
    let f1 = snd(find (fun (_,th) -> arg 2 th = `m:num`) hfs) in
    let m1 = arg 4 f1 in
    let ds = [`d0:int64`; `d1:int64`; `d2:int64`; `d3:int64`] in
    let l1,l2,l3 = match CONJUNCTS S2N_CPN_FP_AWS with
        [a;b;c] -> a,b,c | _ -> failwith "FP_AWS" in
    let th =
      try let f2 = snd(find (fun (_,th) -> arg 2 th = m1) hfs) in
          let m2 = arg 4 f2 in
          (try let f3 = snd(find (fun (_,th) -> arg 4 th = m2) afs) in
               let m3 = arg 8 f3 in
               let f4 = snd(find (fun (_,th) -> arg 4 th = m3) afs) in
               MATCH_MP l3 (end_itlist CONJ [f1; f2; f3; f4; tie; tie'])
           with Failure _ -> MATCH_MP l2 (end_itlist CONJ [f1; f2; tie]))
      with Failure _ ->
        SPECL ds (MATCH_MP (GENL ds (SPEC_ALL l1)) (CONJ f1 tie)) in
    let ths = CONJUNCTS th in
    let mfin = rand(rator(rator(rator(rand(snd(strip_forall
                 (concl(hd ths)))))))) in
    EXISTS_TAC mfin THEN REPEAT CONJ_TAC THEN
    FIRST (REFL_TAC :: FIRST_ASSUM ACCEPT_TAC :: map MATCH_ACCEPT_TAC ths));;

let S2N_CPN_FREE_PART = prove
 (`!pp p i0 i1 i2 i3 c0 c1 c2 c3 j0 j1 j2 j3 d0 d1 d2 d3 m h cont pc
    returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
    live alloc free ff sk tga msf fcf cff aff ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ko' /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     ~(pp = word 0) /\ ~(p = word 0) /\ MEM (p,952) (live h) /\
     ALL (\i. i = word 0 \/ i = word(pc + data_s2n_evp_hash))
         [i0; i1; i2; i3; j0; j1; j2; j3] /\
     ALL (\c. c = word 0 \/ mdr m c 0 []) [c0; c1; c2; c3; d0; d1; d2; d3] /\
     s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3; d0; d1; d2; d3] /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (pp,8)) regions /\
     ALL (nonoverlapping (pp,8))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word(sk + 144)),sk + 144;
       tlsb,libs2n_tls_size; ea,el; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pp /\
               read (memory :> bytes64 pp) s = p /\
               read (memory :> bytes64(word_add p (word 8))) s = word 0 /\
               read (memory :> bytes64(word_add p (word 16))) s = word 0 /\
               read (memory :> bytes64(word_add p (word 24))) s = word 0 /\
               read (memory :> bytes64(word_add p (word 32))) s = word 0 /\
               read (memory :> bytes64(word_add p (word 56))) s = i0 /\
               read (memory :> bytes64(word_add p (word 88))) s = c0 /\
               read (memory :> bytes64(word_add p (word 112))) s = i1 /\
               read (memory :> bytes64(word_add p (word 144))) s = c1 /\
               read (memory :> bytes64(word_add p (word 168))) s = i2 /\
               read (memory :> bytes64(word_add p (word 200))) s = c2 /\
               read (memory :> bytes64(word_add p (word 224))) s = i3 /\
               read (memory :> bytes64(word_add p (word 256))) s = c3 /\
               read (memory :> bytes64(word_add p (word 488))) s = j0 /\
               read (memory :> bytes64(word_add p (word 520))) s = d0 /\
               read (memory :> bytes64(word_add p (word 544))) s = j1 /\
               read (memory :> bytes64(word_add p (word 576))) s = d1 /\
               read (memory :> bytes64(word_add p (word 600))) s = j2 /\
               read (memory :> bytes64(word_add p (word 632))) s = d2 /\
               read (memory :> bytes64(word_add p (word 656))) s = j3 /\
               read (memory :> bytes64(word_add p (word 688))) s = d3 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(free h p)))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(free h p)) /\
               (read X0 s = word 0 /\ heap_repr (free h p) s \/
                read X0 s = word 0xffffffff /\ heap_repr h s) /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    (!q a bs.
                       ~MEM q [c0; c1; c2; c3; d0; d1; d2; d3] /\
                       mdr m q a bs
                       ==> mdr m' q a bs) /\
                    (!x. ~(x = word 0)
                         ==> aeadv m' x = aeadv m x /\
                             blkv m' x = blkv m x /\
                             cipv m' x = cipv m x))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(pp,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer
                                       (word(sk + 144)),sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  let ex = S2N_TLS_GCC13_O2_EXEC
    ["s2n_crypto_parameters_free"; "plt_tls_get_addr"] in
  MAP_EVERY X_GEN_TAC
   [`pp:int64`; `p:int64`; `i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`;
    `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`; `j0:int64`;
    `j1:int64`; `j2:int64`; `j3:int64`; `d0:int64`; `d1:int64`;
    `d2:int64`; `d3:int64`; `m:num`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `fcf:int64`; `cff:int64`; `aff:int64`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              WORD_RULE `word_sub (word_add (x:int64) (word 144)) (word 32) =
                         word_add x (word 112)`] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; ALL;
                              s2n_tls13_keys_distinct_gcc13_O2]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC)) THEN
  S2N_CPN_PREP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`] S2N_CPN_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRY DISJ2_TAC THEN EXISTS_TAC `952` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`; `952`]
               S2N_CPN_APART_FREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `EX (contained (p:int64,952)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:int64,952)` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,952)) regions` THEN
  MAP_EVERY (fun (k,n) ->
     MP_TAC(ISPECL [`regions:(int64#num)list`; `p:int64`; `952`;
                    mk_comb(`word_add (p:int64)`,
                            mk_comb(`word:num->int64`,mk_small_numeral k));
                    mk_small_numeral n]
                   S2N_CPN_EX_CONTAINED_SUB) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
       REWRITE_TAC[WORD_RULE `word_sub (word_add (p:int64) x) p = x`] THEN
       CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;
       DISCH_TAC])
   [8,16; 24,16; 64,200; 496,200] THEN
  SUBGOAL_THEN `~(word_add p (word 8):int64 = word 0) /\
                ~(word_add p (word 24):int64 = word 0) /\
                ~(word_add p (word 40):int64 = word 0) /\
                ~(word_add p (word 472):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CPN_NONZERO THEN
    EXISTS_TAC `952` THEN CONV_TAC NUM_REDUCE_CONV THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  S2N_CPN_RUN_TAC (S2N_CPN_STEP_TAC (ex,
    [layout "s2n_hmac_free", S2N_CPN_FP_HF_TAC ex;
     layout "s2n_session_key_free", S2N_CPN_FP_SKF_TAC ex;
     layout "s2n_free_object", S2N_CPN_FP_FO_TAC ex]))
   [VAL_EQ_0] THEN
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN S2N_CPN_FP_AWS_TAC);;

let S2N_CPN_FREE_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_free"; "s2n_blob_zero"; "s2n_free_without_wipe";
    "s2n_blob_validate"];;

let S2N_CPN_FREE_ZERO = prove
 (`!b pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(b = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [b,24; word pc,libs2n_size; word(pc + data_initialized),1] /\
     nonoverlapping (b,24) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = word 0 /\
               read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
               read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
               read (memory :> bytes8(word_add b (word 16))) s = word 0 /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(word_sub stackpointer (word 64),64)])`,
  MAP_EVERY X_GEN_TAC [`b:int64`; `pc:num`; `returnaddress:int64`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`word_add b (word 8):int64`; `s0:armstate`]
               S2N_CPN_BYTES64_OF_32) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_CPN_FREE_EXEC (1--15) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CPN_SP_POP]) THEN
  ARM_STEPS_TAC S2N_CPN_FREE_EXEC (16--29) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CPN_FREE_EXEC (30--44) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CPN_SP_POP]) THEN
  ARM_STEPS_TAC S2N_CPN_FREE_EXEC (45--49) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CPN_SP_POP]) THEN
  S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_free(pp) for a NULL pointer at pp, from its code:   *)
(* the result is 0 and only 32 bytes of stack change.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_FREE_NULL = prove
 (`!pp pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(pp = word 0) /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     nonoverlapping (word_sub stackpointer (word 32),32) (pp,8)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pp /\
               read (memory :> bytes64 pp) s = word 0)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`,
  MAP_EVERY X_GEN_TAC [`pp:int64`; `pc:num`; `returnaddress:int64`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(pp:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC (S2N_TLS_GCC13_O2_EXEC ["s2n_crypto_parameters_free"])
   (1--12) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CPN_SP_POP]) THEN
  S2N_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main proof.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The callees of the function for the stack pointer stackpointer + 1168 of  *)
(* its frame: s2n_alloc and s2n_blob_zero for the size 952, the middle part, *)
(* s2n_crypto_parameters_free for a complete struct and for a partial one,   *)
(* and the free of a NULL local pointer and of the empty blob.               *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_ALLOC_TH =
  S2N_CPN_CALLEE 1168
   (S2N_CPN_SPEC_RULE ["n", `word 952:int32`]
     S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CPN_BZ_TH =
  REWRITE_RULE[ARITH_RULE `MAX 952 952 = 952`]
   (S2N_CPN_CALLEE 1168
     (S2N_CPN_SPEC_RULE
       ["size", `word 952:int32`; "allocated", `word 952:int32`]
       S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_CPN_MID_TH = S2N_CPN_CALLEE 1168 S2N_CPN_MID;;

let S2N_CPN_FREE_TH =
  S2N_CPN_CALLEE 1168
   (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2]
     S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CPN_FREEP_TH = S2N_CPN_CALLEE 1168 S2N_CPN_FREE_PART;;

let S2N_CPN_ALLOC_TAC ex k =
  S2N_CPN_WFACT_TAC 1 THEN
  S2N_CPN_SUB_TAC (ex,S2N_CPN_ALLOC_TH)
   [`word_add stackpointer (word 1208):int64`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  REPEAT S2N_CPN_COND_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if free_in `word_add stackpointer (word 1208):int64` (concl th)
    then S2N_CPN_ADDR_RULE th else th);;

let S2N_CPN_SPLITB_TAC =
  let addrs = [`word_add stackpointer (word 1216):int64`;
               `word_add stackpointer (word 1224):int64`] in
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes64",_),a))),s)),z)
          when s = sv && z = `word 0:int64` && mem a addrs ->
          S2N_CPN_ADDR_RULE(MATCH_MP S2N_CPN_SPLIT64 th)
      | _ -> failwith "split") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let S2N_CPN_FREEZ_TAC ex k =
  S2N_CPN_SPLITB_TAC THEN
  S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                   S2N_CPN_FREE_ZERO)
   ["b", `word_add stackpointer (word 1208):int64`; "pc", `pc:num`;
    "returnaddress", `read X30 s`; "stackpointer", `read SP s`] k;;

let S2N_CPN_BZ_TAC ex k =
  S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPN_BZ_TH)
   ["b", `word_add stackpointer (word 1208):int64`; "data", `p:int64`;
    "pc", `pc:num`; "returnaddress", `read X30 s`;
    "stackpointer", `stackpointer:int64`; "tga", `tga:int64`;
    "msf", `msf:int64`; "tlsb", `tlsb:int64`; "ea", `ea:int64`;
    "el", `el:num`; "ev", `ev:num`] k THEN
  REPEAT S2N_CPN_COND_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `MAX 952 952 = 952`]);;

(* The middle part (S2N_CPN_MID) from the first call of s2n_hmac_new         *)

let S2N_CPN_MID_TAC ex k =
  S2N_CPN_SIMA_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPN_MID_TH)
   ["p", `p:int64`; "mds", `mds:num->int64`;
    "H", `H:num->byte list->byte list`; "HL", `HL:num->num`; "m", `m:num`;
    "pc", `pc:num`; "stackpointer", `stackpointer:int64`;
    "tga", `tga:int64`; "mcf", `mcf:int64`; "msf", `msf:int64`;
    "mmf", `mmf:int64`; "nwf", `nwf:int64`; "dif", `dif:int64`;
    "mdf", `mdf:int64`; "duf", `duf:int64`; "szf", `szf:int64`;
    "fnf", `fnf:int64`; "xff", `xff:int64`; "cpf", `cpf:int64`;
    "cnf", `cnf:int64`; "mlf", `mlf:int64`; "zf", `zf:int64`;
    "cff", `cff:int64`; "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
    "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
    "aeadv", `aeadv:num->int64->(num#byte list)option`;
    "blkv", `blkv:num->int64->num option`;
    "cipv", `cipv:num->int64->C option`; "ko'", `ko':num->L`;
    "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
    "ev", `ev:num`] k;;

(* s2n_crypto_parameters_free of the local pointer: NULL (after success), a  *)
(* struct with complete HMAC states (after a failed s2n_session_key_alloc)   *)
(* or one with partial ones (after a failed s2n_hmac_new)                    *)

let S2N_CPN_LIST_EXPAND_TAC =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      match strip_comb(concl th) with
        (Const(n,_),_) when mem n ["ALL"; "PAIRWISE";
                                   "s2n_tls13_keys_new_gcc13_O2";
                                   "s2n_tls13_keys_distinct_gcc13_O2"] ->
          REWRITE_RULE[ALL; PAIRWISE; s2n_tls13_keys_new_gcc13_O2;
                       s2n_tls13_keys_distinct_gcc13_O2] th
      | _ -> fail()) asl in
    MAP_EVERY (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) ths);;

(* The live blocks after the free of the new block are those of h            *)

let S2N_CPN_LIVE_FREE_H1_TAC =
  W(fun (asl,w) ->
    let snap = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let hr = CONJUNCT1(REWRITE_RULE[alloc_snapshot] snap) in
    let s = rand(concl hr) in
    let mem = S2N_CPN_FIND asl (fun t ->
      t = `MEM (p:int64,952) ((live:H->(int64#num)list) h1)`) in
    let model = S2N_CPN_FIND asl (fun t ->
      S2N_CPN_HEAD "allocator_model" t) in
    let lth = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                         `heap_repr:H->armstate->bool`;
                         `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                         `free:H->int64->H`; `h1:H`; s; `p:int64`]
                        S2N_CPN_LIVE_FREE)
                 (CONJ model (CONJ hr (DISJ2 `p:int64 = word 0`
                    (EXISTS (`?n. MEM (p:int64,n) ((live:H->(int64#num)list)
                                                   h1)`, `952`) mem)))) in
    SUBGOAL_THEN `(live:H->(int64#num)list) (free (h1:H) (p:int64)) = live h`
     ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1 lth] THEN
      ASM_REWRITE_TAC[FILTER] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC FILTER_ALL THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

let S2N_CPN_FREE_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let pp = `word_add stackpointer (word 1200):int64` in
    let lv = S2N_CPN_MEMVAL asl pp s in
    if lv = `word 0:int64` then
      S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                       S2N_CPN_FREE_NULL)
       ["pp", pp; "pc", `pc:num`; "returnaddress", `read X30 s`;
        "stackpointer", `read SP s`] k
    else
      let v k = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s in
      let common =
        [`pc:num`; `read X30 s`; `stackpointer:int64`;
         `regions:(int64#num)list`; `align:num`;
         `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
         `sk:num`; `tga:int64`; `msf:int64`; `fcf:int64`; `cff:int64`;
         `aff:int64`; `ka:int64`; `kl:num`;
         `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
         `aeadv:num->int64->(num#byte list)option`;
         `blkv:num->int64->num option`; `cipv:num->int64->C option`;
         `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
      let mcur = `read (memory :> bytes(ka,kl)) s` in
      S2N_CPN_LIST_EXPAND_TAC THEN S2N_CPN_LIVE_FREE_H1_TAC THEN
      (if v 56 = `word(pc + 1017680):int64` then
         S2N_CPN_SUB_TAC (ex,S2N_CPN_FREE_TH)
          ([pp; `p:int64`] @
           map v [8; 16; 24; 32; 88; 144; 200; 256; 520; 576; 632; 688] @
           [mcur; `h1:H`; `cont:int64#num->num`;
            `(free:H->int64->H) h1 p`] @ common) k THEN
         REPEAT S2N_CPN_COND_TAC
       else
         S2N_CPN_SUB_TAC (ex,S2N_CPN_FREEP_TH)
          ([pp; `p:int64`] @
           map v [56; 112; 168; 224; 88; 144; 200; 256;
                  488; 544; 600; 656; 520; 576; 632; 688] @
           [mcur; `h1:H`; `cont:int64#num->num`] @ common) k));;

let S2N_CPN_RUN2 extra =
  let ex = S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_EXEC in
  S2N_CPN_RUN_TAC (S2N_CPN_STEP_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k);
      layout "s2n_alloc", S2N_CPN_ALLOC_TAC ex;
      layout "s2n_free", S2N_CPN_FREEZ_TAC ex] @
     extra))
   [VAL_EQ_0];;

(* ------------------------------------------------------------------------- *)
(* The start of a path: the stack region in parts, the preserved registers,  *)
(* the initial snapshot of the allocator; for the paths through s2n_alloc,   *)
(* that no live block is at 0 and that the blob in the frame is not at 0;    *)
(* for the path with a new block, what the model says about it.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_PREP2_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1232):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1232 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPN_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_CPN_SNAPSHOT_TAC `s0:armstate`;;

let S2N_CPN_ALLOC_PREP_TAC =
  S2N_CPN_PREP2_TAC THEN
  SUBGOAL_THEN `FILTER (\(q,m). ~(q = word 0))
                  ((live:H->(int64#num)list) h) = live h` ASSUME_TAC THENL
   [MATCH_MP_TAC FILTER_ALL THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; `1232`; mk_small_numeral k]
                 S2N_CPN_NONZERO) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC];
                    DISCH_TAC]) [1208; 1200];;

let S2N_CPN_SUBBLOCKS_TAC =
  MAP_EVERY (fun (b,m) ->
     MP_TAC(ISPECL [`regions:(int64#num)list`; `p:int64`; `952`; b; m]
                   S2N_CPN_EX_CONTAINED_SUB) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
       REWRITE_TAC[WORD_RULE `word_sub (word_add (p:int64) x) p = x`;
                   WORD_SUB_REFL] THEN
       CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;
       DISCH_TAC])
   [`word_add p (word 56):int64`,`208`; `word_add p (word 488):int64`,`208`;
    `word_add p (word 8):int64`,`16`; `word_add p (word 24):int64`,`16`];;

let S2N_CPN_BLOCK_PREP_TAC =
  S2N_CPN_ALLOC_PREP_TAC THEN
  ALLOC_RESULT_TAC `(alloc:H->num->int64#H) h 952 = (p:int64,h1:H)` THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `p:int64 = word 0`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(p:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (p:int64,952) ((live:H->(int64#num)list) h1)`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,952)) regions` THEN
  SUBGOAL_THEN `~(word_add p (word 8):int64 = word 0) /\
                ~(word_add p (word 24):int64 = word 0) /\
                ~(word_add p (word 40):int64 = word 0) /\
                ~(word_add p (word 472):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CPN_NONZERO THEN
    EXISTS_TAC `952` THEN CONV_TAC NUM_REDUCE_CONV THEN NONOVERLAPPING_TAC;
    ALL_TAC];;

let S2N_CPN_FINAL2_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

let S2N_CPN_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`new_params:int64`; `v0:int64`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h1:H`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1232 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `mcf:int64`;
    `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`; `duf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`; `cnf:int64`;
    `mlf:int64`; `zf:int64`; `cff:int64`; `aff:int64`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              WORD_RULE `word_sub (word_add (x:int64) (word 1232)) (word 64) =
                         word_add x (word 1168)`] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC at the ends of the failure paths: the facts of the  *)
(* middle part composed with those of s2n_crypto_parameters_free (for the    *)
(* partial struct, B1; for the complete one with no key, B2_NULL, or with    *)
(* the first key, B2_KEY).                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPN_NEW_NOTMEM = prove
 (`!(mdr:num->int64->num->byte list->bool) m l q a bs.
     s2n_tls13_keys_new_gcc13_O2 mdr m l /\ ~(q = word 0) /\ mdr m q a bs
     ==> ~MEM q l`,
  REWRITE_TAC[s2n_tls13_keys_new_gcc13_O2; GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_CPN_NEWS_NOTMEM = prove
 (`!(mdr:num->int64->num->byte list->bool) m l q a bs.
     ALL (\c. !a bs. ~mdr m c a bs) l /\ mdr m q a bs ==> ~MEM q l`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_CPN_MAIN_B1 = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 l.
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
     aeadv m1 = aeadv m /\ blkv m1 = blkv m /\ cipv m1 = cipv m /\
     s2n_tls13_keys_new_gcc13_O2 mdr m l /\
     (!q a bs. ~MEM q l /\ mdr m1 q a bs ==> mdr m2 q a bs) /\
     (!x. ~(x = word 0)
          ==> aeadv m2 x = aeadv m1 x /\ blkv m2 x = blkv m1 x /\
              cipv m2 x = cipv m1 x)
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         (!x. ~(x = word 0)
              ==> blkv m2 x = blkv m x /\ cipv m2 x = cipv m x) /\
         (!x. ~(x = word 0) /\ ~(blkv m x = NONE)
              ==> aeadv m2 x = aeadv m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:int64`; `a:num`; `bs:byte list`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) && free_in `m2:num` (concl th) &&
         free_in `l:int64 list` (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_CPN_NEW_NOTMEM THEN
      MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->byte list->bool`;
                            `m:num`; `a:num`; `bs:byte list`] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let S2N_CPN_MAIN_B2_NULL = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 l.
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
     aeadv m1 = aeadv m /\ blkv m1 = blkv m /\ cipv m1 = cipv m /\
     ALL (\c. !a bs. ~mdr m c a bs) l /\
     (!q a bs. ~MEM q l /\ mdr m1 q a bs ==> mdr m2 q a bs) /\
     (!x. ~(x = word 0) /\ ~(x = word 0)
          ==> aeadv m2 x = aeadv m1 x /\ blkv m2 x = blkv m1 x) /\
     (!x. ~(x = word 0) /\ ~(x = word 0) ==> cipv m2 x = cipv m1 x)
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         (!x. ~(x = word 0)
              ==> blkv m2 x = blkv m x /\ cipv m2 x = cipv m x) /\
         (!x. ~(x = word 0) /\ ~(blkv m x = NONE)
              ==> aeadv m2 x = aeadv m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:int64`; `a:num`; `bs:byte list`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) && free_in `m2:num` (concl th) &&
         free_in `l:int64 list` (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_CPN_NEWS_NOTMEM THEN
      MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->byte list->bool`;
                            `m:num`; `a:num`; `bs:byte list`] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let S2N_CPN_MAIN_B2_KEY = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 l cc ac.
     (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs) /\
     ALL (\c. !a bs. ~mdr m c a bs) l /\
     cipv m cc = NONE /\ blkv m ac = NONE /\
     (!x. ~(x = ac) ==> aeadv m1 x = aeadv m x /\ blkv m1 x = blkv m x) /\
     (!x. ~(x = cc) ==> cipv m1 x = cipv m x) /\
     (!q a bs. ~MEM q l /\ mdr m1 q a bs ==> mdr m2 q a bs) /\
     (!x. ~(x = ac) /\ ~(x = word 0)
          ==> aeadv m2 x = aeadv m1 x /\ blkv m2 x = blkv m1 x) /\
     (!x. ~(x = cc) /\ ~(x = word 0) ==> cipv m2 x = cipv m1 x) /\
     cipv m2 cc = NONE /\ aeadv m2 ac = NONE /\ blkv m2 ac = NONE
     ==> (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m2 q a bs) /\
         (!x. ~(x = word 0)
              ==> blkv m2 x = blkv m x /\ cipv m2 x = cipv m x) /\
         (!x. ~(x = word 0) /\ ~(blkv m x = NONE)
              ==> aeadv m2 x = aeadv m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:int64`; `a:num`; `bs:byte list`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) && free_in `m2:num` (concl th) &&
         free_in `l:int64 list` (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_CPN_NEWS_NOTMEM THEN
      MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->byte list->bool`;
                            `m:num`; `a:num`; `bs:byte list`] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_CASES_TAC `x:int64 = ac` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ASM_CASES_TAC `x:int64 = cc` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:int64 = ac` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((blkv:num->int64->num option) m ac = NONE)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths through the new block.                              *)
(* ------------------------------------------------------------------------- *)

(* The witnesses of an existential goal, from its conjuncts: an equation of  *)
(* a bound variable with a term free of them, or a conjunct that matches an  *)
(* assumption with only the bound variables instantiated                     *)

let S2N_CPN_EXISTS_MATCH_TAC (asl,w as g) =
  let xs,body = strip_exists w in
  let cjs = conjuncts body in
  let asms = map (concl o snd) asl in
  let bound t = exists (fun x -> vfree_in x t) xs in
  let add inst (v,t) =
    if mem v xs && not(exists (fun (_,v') -> v' = v) inst) then (t,v)::inst
    else inst in
  let step inst c =
    let c' = vsubst inst c in
    if not(bound c') then inst else
    match c' with
      Comb(Comb(Const("=",_),l),r) when mem r xs && not(bound l) ->
        add inst (r,l)
    | Comb(Comb(Const("=",_),l),r) when mem l xs && not(bound r) ->
        add inst (l,r)
    | _ when (match fst(strip_comb c') with
                Const(n,_) -> mem n ["="; "~"; "/\\"; "\\/"; "==>"; "!"; "?"]
              | _ -> true) -> inst
    | _ ->
        let avoid = filter (fun v -> not(mem v xs)) (frees c') in
        (try
           let a = find (fun a -> can (term_match avoid c') a) asms in
           let (_,tinst,_) = term_match avoid c' a in
           itlist (fun (t,v) i -> add i (v,t)) tinst inst
         with Failure _ -> inst) in
  let rec iter inst =
    let inst' = itlist (fun c i -> step i c) cjs inst in
    if length inst' = length inst then inst else iter inst' in
  let inst = iter [] in
  let wits = map (fun x -> try rev_assoc x inst with Failure _ -> x) xs in
  MAP_EVERY EXISTS_TAC wits g;;

(* The facts of the success, thawed from the struct's 952 bytes at the       *)
(* final state                                                               *)

let S2N_CPN_THAW_TAC =
  W(fun (asl,w) ->
    let pcth = S2N_CPN_FIND asl (fun t -> is_eq t &&
      rand t = `returnaddress:int64` &&
      (match lhand t with
         Comb(Comb(Const("read",_),Const("PC",_)),_) -> true
       | _ -> false)) in
    let s = rand(lhand(concl pcth)) in
    let zth = S2N_CPN_FIND asl (fun t -> is_eq t &&
      lhand t = mk_comb(`read (memory :> bytes(p:int64,952))`, s)) in
    let z = rand(concl zth) in
    let guard = S2N_CPN_FIND asl (fun t -> is_forall t &&
      (let (_,b) = dest_forall t in
       is_imp b && is_eq(lhand b) && rand(lhand b) = z)) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC s guard) zth)));;

let S2N_CPN_OK_MAIN_END_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  S2N_CPN_THAW_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  S2N_CPN_EXISTS_MATCH_TAC THEN S2N_CPN_LIST_EXPAND_TAC THEN
  ASM_REWRITE_TAC[];;

(* A failure: the objects of AWS-LC from the facts of the middle part and of *)
(* s2n_crypto_parameters_free (MAIN_B1, _B2_NULL or _B2_KEY)                 *)

let S2N_CPN_FAIL_AWS_TAC =
  W(fun (asl,w) ->
    let keep = S2N_CPN_FIND asl (fun t -> is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("/\\",_),
           Comb(Const("~",_),Comb(Comb(Const("=",_),_),z))),
           Comb(Comb(Comb(Comb(_,m0),_),_),_))),_) ->
           z = `word 0:int64` && m0 = `m:num`
       | _ -> false)) in
    let m1 = rand(rator(rator(rator(rand(snd(strip_forall(concl keep))))))) in
    let fr = S2N_CPN_FIND asl (fun t -> is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("/\\",_),
           Comb(Const("~",_),Comb(Comb(Const("MEM",_),_),l))),
           Comb(Comb(Comb(Comb(_,m1'),_),_),_))),_) -> m1' = m1
       | _ -> false)) in
    let b = snd(strip_forall(concl fr)) in
    let l = rand(rand(lhand(lhand b))) in
    let m2 = rand(rator(rator(rator(rand b)))) in
    let gen = [`mdr:num->int64->num->byte list->bool`;
               `aeadv:num->int64->(num#byte list)option`;
               `blkv:num->int64->num option`; `cipv:num->int64->C option`;
               `m:num`; m1; m2; l] in
    let ants_tac =
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       (REWRITE_TAC[s2n_tls13_keys_new_gcc13_O2; ALL] THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
       (ASM_SIMP_TAC[] THEN NO_TAC)) in
    let try_lemma th = MP_TAC th THEN ANTS_TAC THENL [ants_tac; STRIP_TAC] in
    let keys =
      try let c = S2N_CPN_FIND asl (fun t -> is_forall t &&
            (match snd(strip_forall t) with
               Comb(Comb(Const("==>",_),Comb(Const("~",_),
                 Comb(Comb(Const("=",_),_),cc))),
                 Comb(Comb(Const("=",_),Comb(Comb(Var("cipv",_),m1'),_)),
                      Comb(Comb(Var("cipv",_),m0),_))) ->
                 m1' = m1 && m0 = `m:num`
             | _ -> false)) in
          let cc = rand(rand(lhand(snd(strip_forall(concl c))))) in
          let a = S2N_CPN_FIND asl (fun t -> is_forall t &&
            (match snd(strip_forall t) with
               Comb(Comb(Const("==>",_),Comb(Const("~",_),
                 Comb(Comb(Const("=",_),_),ac))),
                 Comb(Comb(Const("/\\",_),Comb(Comb(Const("=",_),
                   Comb(Comb(Var("aeadv",_),m1'),_)),_)),_)) -> m1' = m1
             | _ -> false)) in
          let ac = rand(rand(lhand(snd(strip_forall(concl a))))) in
          [cc; ac]
      with Failure _ -> [] in
    RULE_ASSUM_TAC(REWRITE_RULE
      (mapfilter (fun (_,th) ->
         match concl th with
           Comb(Const("~",_),Comb(Comb(Const("=",_),x),z))
             when z = `word 0:int64` && mem x keys -> th
         | _ -> fail()) asl)) THEN
    FIRST [try_lemma (ISPECL gen S2N_CPN_MAIN_B1);
           try_lemma (ISPECL gen S2N_CPN_MAIN_B2_NULL);
           (if keys = [] then NO_TAC
            else try_lemma (ISPECL (gen @ keys) S2N_CPN_MAIN_B2_KEY))]);;

let S2N_CPN_FAIL_MAIN_END_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  S2N_CPN_FAIL_AWS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  S2N_CPN_EXISTS_MATCH_TAC THEN ASM_REWRITE_TAC[];;

(* The end of a path through the new block: the success (the struct thawed   *)
(* from its guard) or a failure                                              *)

let S2N_CPN_BLOCK_END_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_forall(concl th) &&
         (let (v,b) = dest_forall(concl th) in
          type_of v = `:armstate` && is_imp b && is_eq(lhand b) &&
          lhand(lhand b) = mk_comb(`read (memory :> bytes(p:int64,952))`,v)))
         asl
    then S2N_CPN_OK_MAIN_END_TAC else S2N_CPN_FAIL_MAIN_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_EXEC in
  S2N_CPN_MAIN_SETUP_TAC THEN
  (* A NULL new_params: the error report *)
  ASM_CASES_TAC `new_params:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_CPN_PREP2_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPN_FINAL2_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(new_params:int64 = word 0)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(new_params:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(new_params:int64 = word 0)`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  (* A pointer already there: the error report *)
  ASM_CASES_TAC `v0:int64 = word 0` THENL
   [ALL_TAC;
    REWRITE_TAC[ASSUME `~(v0:int64 = word 0)`] THEN
    S2N_CPN_PREP2_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPN_FINAL2_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [(* The allocation fails *)
    REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `p:int64 = word 0`] THEN
    S2N_CPN_ALLOC_PREP_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPN_FINAL2_TAC;
    ALL_TAC] THEN
  (* The new block: the middle part and the cleanup *)
  REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `~(p:int64 = word 0)`] THEN
  S2N_CPN_BLOCK_PREP_TAC THEN
  S2N_CPN_RUN2
   [layout "s2n_blob_zero", S2N_CPN_BZ_TAC ex;
    402144, S2N_CPN_MID_TAC ex;
    layout "s2n_crypto_parameters_free", S2N_CPN_FREE_TAC ex] THEN
  S2N_CPN_BLOCK_END_TAC);;
