(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_secrets_get_spec.ml: the cases of the   *)
(* order of the types, of the type, of the completion of the handshake and   *)
(* of the mode, and on the paths that copy a secret of the PRF (so that the  *)
(* digest length is a numeral). The type and the mode are 32-bit arguments:  *)
(* where the case split makes them numerals, the facts word_zx x1 = word k   *)
(* and word_zx x2 = word j about the ghosts of the registers are added       *)
(* (WFACT), and otherwise the type is substituted by word_zx x1 (WARG). The  *)
(* branches are resolved as they come (LOOP), with the carry of the          *)
(* comparison of the types (NOCARRY_WORD_SUB); the copy uses the theorem of  *)
(* s2n_ensure_memmove_trace with the bytes as a number                       *)
(* (READ_BYTELIST_EQ_BYTES). The generic helpers are copies of those of      *)
(* s2n_derive_secret_without_context_proof.ml, with the prefix S2N_TSG_. At  *)
(* the end, the contract s2n_tls13_secrets_get_contract_gcc13_O2 of          *)
(* s2n_tls13_key_schedule_get_keying_material_spec.ml is proved from the     *)
(* theorem, for the slot of the type and the mode (the secrets of types      *)
(* already extracted, for which the facts about the handshake are not        *)
(* needed).                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_get_keying_material_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_SECRETS_GET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_secrets_get"; "plt_tls_get_addr"];;


(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TSG_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TSG_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TSG_CONTAINED_TAC");;

let S2N_TSG_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TSG_CONTAINED_TAC in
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

let S2N_TSG_SUBSUMED_TAC =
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
      | _ -> S2N_TSG_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TSG_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TSG_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TSG_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TSG_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TSG_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TSG_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TSG_FLIP (MATCH_MP S2N_TSG_SUBREGION
                         (CONJ (S2N_TSG_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TSG_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TSG_STACK_BOUND = prove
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

let S2N_TSG_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TSG_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TSG_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_NONZERO = prove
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

let S2N_TSG_SPEC_RULE ilist th =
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

let S2N_TSG_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_TSG_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_TSG_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_TSG_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_TSG_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_TSG_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TSG_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_TSG_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TSG_WARG_TAC r w x =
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

let S2N_TSG_KA_TAC =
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

let S2N_TSG_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TSG_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TSG_KA_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The calls.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_HDS_TH a =
  S2N_TSG_SPEC_RULE ["alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TSG_MM_TH hl =
  S2N_TSG_SPEC_RULE ["len",mk_comb(`word:num->int64`,mk_small_numeral hl)]
    S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TSG_RUN_TAC a hl =
  let ex = S2N_TLS13_SECRETS_GET_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let hds = S2N_TSG_HDS_TH a and mm = S2N_TSG_MM_TH hl in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_digest_size_fn",
    (fun k -> S2N_TSG_WREG_TAC `read W0` (w32 a) THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,hds)
               [`read X1 s`; `pc:num`; `read X30 s`;
                `word_add stackpointer (word 32):int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_handshake_is_complete",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (lth,ex,
                S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
               [`conn:int64`; `fl:int32`; `sm:int32`; `htype:int32`;
                `mn:int32`; `hs12:num`; `sm12:num`; `pc:num`;
                `read X30 s`] k);
    layout "s2n_ensure_memmove_trace",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (lth,ex,mm)
               [`sdata:int64`; `read X1 s`; `num_of_bytelist(sb:byte list)`;
                `pc:num`; `read X30 s`;
                `word_add stackpointer (word 32):int64`;
                `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`] k)]);;

let S2N_TSG_VAL3 = prove
 (`val(word 3:int32) = 3`, CONV_TAC WORD_REDUCE_CONV);;

(* The carry of the comparison of a 32-bit word with 0 to 3 and the         *)
(* condition HI of the comparison with 3, with the constants folded as the   *)
(* simulation states them                                                    *)

let S2N_TSG_NOCARRY k =
  GEN `x:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`x:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
            NOCARRY_WORD_SUB));;

let S2N_TSG_HI3 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA));;

let S2N_TSG_LOOP_TAC a hl =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                               is_cond(rand(concl th))) asl
      then S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                       NOCARRY_WORD_SUB; S2N_TSG_VAL3; S2N_TSG_NOCARRY 0;
                       S2N_TSG_NOCARRY 1; S2N_TSG_NOCARRY 2; S2N_TSG_NOCARRY 3;
                       S2N_TSG_HI3; LE_0] THEN
           S2N_TSG_RUN_TAC a hl THEN loop (n - 1)
      else ALL_TAC) in
  S2N_TSG_RUN_TAC a hl THEN loop 6;;

(* ------------------------------------------------------------------------- *)
(* The end of a path, with the copied bytes as a list.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_BYTES_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand w) in
    let eth = snd(find (fun (_,th) ->
      is_eq(concl th) && rand(concl th) = `sb:byte list` &&
      rand(lhand(concl th)) = s) asl) in
    let lth = CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] eth) in
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES; lth] THEN ASM_REWRITE_TAC[]);;

let S2N_TSG_END3_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TSG_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TSG_BYTES_TAC THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The facts word_zx x = v for the 32-bit registers given by facts read Wn   *)
(* s0 = v with a numeral v, from the facts about the ghost x of read Xn.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_WFACT_TAC r x =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = r then
      let v = rand(concl th) in
      SUBGOAL_THEN (mk_eq(mk_comb(`word_zx:int64->int32`,x),v)) ASSUME_TAC
      THENL
       [MP_TAC th THEN
        REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC]
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep warg =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 176):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TSG_SPNONZERO_TAC 176 [111] THEN
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`;
                    mk_small_numeral k] S2N_TSG_NONZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                      DISCH_TAC]) [232; 280; 328; 376; 424] THEN
    SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(secret:int64) = 0) /\
                  ~(val(sec:int64) = 0) /\ ~(val(cs:int64) = 0) /\
                  ~(val(sdata:int64) = 0)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    (if warg then S2N_TSG_WARG_TAC `read W1 s0` `stype:int32` `x1:int64`
     else S2N_TSG_WFACT_TAC `read W1 s0` `x1:int64`) THEN
    S2N_TSG_WFACT_TAC `read W2 s0` `x2:int64` in
  let bytes_tac =
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `sb:byte list` &&
         rand(lhand(concl th)) = `s0:armstate`
      then ASSUME_TAC(CONJUNCT2(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th))
      else NO_TAC) in
  let red_tac =
    REWRITE_TAC[s2n_tls13_secret_slot_gcc13_O2;
                s2n_hmac_digest_sizes_gcc13_O2] THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV THENC ONCE_DEPTH_CONV EL_CONV THENC
             DEPTH_CONV NUM_LT_CONV) THEN
    REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) in
  let wsub v t = SUBST_ALL_TAC(REWRITE_RULE[t] (ISPEC v (GSYM WORD_VAL))) in
  let path a hl warg =
    prep warg THEN TRY bytes_tac THEN S2N_TSG_LOOP_TAC a hl THEN
    S2N_TSG_END3_TAC in
  let algs tac =
    FIRST_ASSUM(DISJ_CASES_TAC o check (fun th ->
      concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
    FIRST_X_ASSUM(wsub `alg:int32`) THEN red_tac THENL
     [tac 4 32; tac 5 48] in
  let modes tac =
    FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `val(mode:int32) <= 1`))
    THEN REWRITE_TAC[ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`] THEN
    DISCH_THEN(DISJ_CASES_THEN (wsub `mode:int32`)) THEN red_tac THEN
    tac in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `stype:int32`; `mode:int32`; `secret:int64`; `sec:int64`;
    `cs:int64`; `alg:int32`; `est:int32`; `sb:byte list`; `sdata:int64`;
    `osize:int32`; `fl:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `sm12:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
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
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASM_CASES_TAC `val(est:int32) < val(stype:int32)` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `val(est:int32) < val(stype:int32)`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(val(stype:int32) <= val(est:int32))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(stype:int32) = 3` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(wsub `stype:int32`) THEN red_tac THEN
      ASM_CASES_TAC `s2n_handshake_is_complete_gcc13_O2 (sm:int32) (hs12:num)
                       (sm12:num) (val(htype:int32)) (val(mn:int32)) \/
                     bit 20 (fl:int32)` THEN
      ASM_REWRITE_TAC[] THENL
       [modes(algs (fun a hl -> path a hl false));
        path 4 32 false];
      SUBGOAL_THEN `~(stype:int32 = word 3)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      path 4 32 true];
    SUBGOAL_THEN `val(stype:int32) <= val(est:int32)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `val(stype:int32) = 0` THENL
     [FIRST_X_ASSUM(wsub `stype:int32`) THEN red_tac THEN path 4 32 false;
      ALL_TAC] THEN
    ASM_CASES_TAC `3 < val(stype:int32)` THENL
     [SUBGOAL_THEN `3 <= val(stype:int32) /\ ~(stype = word 3) /\
                    ~(stype = word 0)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN path 4 32 true;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(stype:int32) = 1 \/ val stype = 2 \/ val stype = 3`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (wsub `stype:int32`)) THEN
    red_tac THENL
     [modes(W(fun (asl,w) ->
              if can (find_term ((=) `S2N_ERR_NULL`)) w then
                path 4 32 false
              else algs (fun a hl -> path a hl false)));
      modes(algs (fun a hl -> path a hl false));
      modes(algs (fun a hl -> path a hl false))]]);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_key_schedule_get_keying_material_spec.ml, for   *)
(* the slot of the type and the mode: with val ty <= val est the facts about *)
(* the handshake are not needed (any values do), and the outcomes of the     *)
(* theorem are a copy of the secret or -1.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_TSG_PREPOST = prove
 (`!P Q C P' Q'.
      ensures (arm:armstate->armstate->bool) P Q C ==>
      (!x. P' x ==> P x) /\ (!x. Q x ==> Q' x) ==>
      ensures arm P' Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC [`P:armstate->bool`; `Q:armstate->bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_TLS13_SECRETS_GET_GCC13_O2_CONTRACT = prove
 (`!pc conn ty md tga tlsb ea el ev.
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty md
       (word_add conn
          (word(s2n_tls13_secret_slot_gcc13_O2 (val ty) (val md))))
       tga tlsb ea el ev`,
  REWRITE_TAC[s2n_tls13_secrets_get_contract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  GHOST_INTRO_TAC `osize:int32`
   `read (memory :> bytes32(word_add out (word 8)))` THEN
  SUBGOAL_THEN `~(val(est:int32) < val(ty:int32))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`conn:int64`; `ty:int32`; `md:int32`; `out:int64`; `sec:int64`;
    `cs:int64`; `prf:int32`; `est:int32`; `sv:byte list`; `odata:int64`;
    `osize:int32`; `word 0:int32`; `word 0:int32`; `word 0:int32`;
    `word 0:int32`; `0`; `0`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_TSG_PREPOST) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
