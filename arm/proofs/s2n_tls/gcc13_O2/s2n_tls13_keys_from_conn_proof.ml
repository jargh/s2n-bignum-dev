(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_keys_from_conn_spec.ml: the three loads *)
(* and the call of s2n_tls13_keys_init with the theorem of                   *)
(* s2n_tls13_keys_init_spec.ml for the stack pointer of the call (REBASE),   *)
(* split on NULL keys and on whether the PRF is above 8, whose predicates    *)
(* are expanded right after the call (EXPAND) and folded again at the end    *)
(* with the witnesses read from the last state (as in                        *)
(* s2n_tls13_keys_init_proof.ml, whose helpers are copied with the prefix    *)
(* S2N_TKC_).                                                                *)
(*                                                                           *)
(* The lemmas at the end show that the theorem implies the contract          *)
(* hypotheses s2n_tls13_keys_from_conn_contract_gcc13_O2 of                  *)
(* s2n_tls13_generate_unsigned_cert_verify_content_spec.ml and               *)
(* s2n_shrrt_keys_from_conn_contract_gcc13_O2 of                             *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml, for the hash          *)
(* algorithm ha of the PRF of the cipher suite.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_generate_unsigned_cert_verify_content_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_spec.ml";;

let S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_keys_from_conn"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKC_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TKC_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TKC_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TKC_CONTAINED_TAC");;

let S2N_TKC_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TKC_CONTAINED_TAC in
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

let S2N_TKC_SUBSUMED_TAC =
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
      | _ -> S2N_TKC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TKC_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TKC_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TKC_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TKC_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TKC_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TKC_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TKC_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TKC_FLIP (MATCH_MP S2N_TKC_SUBREGION
                         (CONJ (S2N_TKC_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TKC_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TKC_STACK_BOUND = prove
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

let S2N_TKC_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TKC_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TKC_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TKC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TKC_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_TKC_POST_STATE" | s::_ -> s;;

let S2N_TKC_EXISTS_TAC comps =
  W(fun (asl,w) ->
    let s = S2N_TKC_POST_STATE w in
    let value c =
      let l = mk_comb(c,s) in
      let vs = mapfilter (fun (_,th) ->
        if is_eq(concl th) && lhand(concl th) = l then rand(concl th)
        else fail()) asl in
      if vs = [] then failwith "S2N_TKC_EXISTS_TAC: no value" else
      try find (fun v -> not(is_var v)) vs with Failure _ -> hd vs in
    MAP_EVERY (fun c -> EXISTS_TAC(value c)) comps);;

(* The component read (memory :> bytes64(word_add b (word k)))               *)

let S2N_TKC_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* The fact read wr s = v for a 32-bit register wr of the current state s,   *)
(* from the facts about the 64-bit register                                  *)

let S2N_TKC_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* The predicates of the postcondition of a call expanded into their facts   *)
(* (the disjunctions as single facts), so that the next steps keep them      *)

let S2N_TKC_EXPAND_TAC =
  let defs = [s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_tls13_keys_gcc13_O2] in
  let names = map (fun th -> fst(dest_const(fst(strip_comb(lhs(snd
                  (strip_forall(concl th)))))))) defs in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV
            NORMALIZE_RELATIVE_ADDRESS_CONV) (REWRITE_RULE defs th)))
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the witnesses of the postcondition are the             *)
(* implementations and contexts of the four hash states and the contents of  *)
(* AWS-LC's region in the last state.                                        *)
(* ------------------------------------------------------------------------- *)

(* Two facts read c s = v and read c s = v' with v a variable: substitute    *)
(* v' for v                                                                  *)

let S2N_TKC_MERGE_TAC =
  let is_read_fact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),_),Var(_,_)) -> true | _ -> false) in
  let rec tac (asl,w) =
    let eqs = mapfilter (fun (_,th) ->
      if is_read_fact(concl th) then th else fail()) asl in
    let rec find_pair l =
      match l with
        [] -> failwith "S2N_TKC_MERGE_TAC"
      | th::rest ->
          let l1,v1 = dest_eq(concl th) in
          try let th2 = find (fun th2 -> lhand(concl th2) = l1 &&
                                         not(rand(concl th2) = v1)) rest in
              let v2 = rand(concl th2) in
              if is_var v1 then TRANS (SYM th) th2
              else if is_var v2 then TRANS (SYM th2) th
              else failwith "S2N_TKC_MERGE_TAC"
          with Failure _ -> find_pair rest in
    (try let eth = find_pair eqs in SUBST_ALL_TAC eth THEN tac
     with Failure _ -> ALL_TAC) (asl,w) in
  tac;;

let S2N_TKC_POST_TAC =
  W(fun (asl,w) -> if not(is_exists w) then NO_TAC else
    S2N_TKC_MERGE_TAC THEN
    S2N_TKC_EXISTS_TAC
     (map (S2N_TKC_BYTES64_COMP `keys:int64`)
          [176; 232; 288; 344; 208; 264; 320; 376] @
      [`read (memory :> bytes(ka,kl))`]) THEN
    REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
                s2n_tls13_keys_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[]);;

let S2N_TKC_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TKC_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TKC_POST_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TKC_KEYS_INIT_TH =
  S2N_TKC_REBASE 96 S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_tls13_keys_init",
     (fun k -> S2N_TKC_WREG_TAC `read W1` `prf:int32` THEN
               S2N_SUBROUTINE_SIM_TAC
                 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_TKC_KEYS_INIT_TH)
                 [`keys:int64`; `prf:int32`;
                  `read (memory :> bytes(ka,kl)) s`; `pc:num`;
                  `read X30 s`; `stackpointer:int64`; `tga:int64`;
                  `nwf:int64`; `sk:num`; `ka:int64`; `kl:num`;
                  `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
               S2N_TKC_EXPAND_TAC)]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 112):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TKC_STACK_TAC 112 96 THEN S2N_TKC_SUBSTACK_TAC 112 96 THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`keys:int64`; `conn:int64`; `sec:int64`; `cs:int64`; `prf:int32`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* The cases of the postcondition of s2n_tls13_keys_init *)
  ASM_CASES_TAC `keys:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [prep THEN run THEN S2N_TKC_END_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(keys:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `8 < val(prf:int32)` THEN ASM_REWRITE_TAC[] THEN
  prep THEN run THEN S2N_TKC_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contract hypotheses of s2n_tls13_generate_unsigned_cert_verify_       *)
(* content_spec.ml and s2n_server_hello_retry_recreate_transcript_spec.ml    *)
(* for s2n_tls13_keys_from_conn, from the theorem, for a hash algorithm ha   *)
(* that is that of the PRF prf when prf is at most 8 (and anything for a     *)
(* larger prf, for which the result is -1), under the standing assumptions   *)
(* of their callers. The stack region of the contracts (sk + 128 bytes)      *)
(* contains that of the theorem (STACK_SUB).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TKC_STACK_SUB = prove
 (`!(sp:int64) sk j k r.
     j <= k /\ nonoverlapping (word_sub sp (word(sk + k)),sk + k) r
     ==> nonoverlapping (word_sub sp (word(sk + j)),sk + j) r`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word(sk + k)):int64,sk + k)` THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word(sk + j))) (word_sub sp (word(sk + k))):int64 =
    word(k - j)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub a b) (word_sub a c):int64 = word_sub c b`] THEN
    SUBGOAL_THEN `sk + k = (sk + j) + (k - j)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
    MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`k - j:num`; `k - j:num`]
      (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC]);;

let S2N_TKC_STACK_SUB_TAC =
  let tac = MATCH_MP_TAC S2N_TKC_STACK_SUB THEN EXISTS_TAC `128` THEN
            ASM_REWRITE_TAC[ARITH] in
  tac ORELSE (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN tac);;

let S2N_TKC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* The lemma for the contract defined by defth, whose postcondition has the  *)
(* witnesses wits and the definitions pdefs                                  *)

let S2N_TKC_CONTRACT_TAC defth wits pdefs =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[defth] THEN
  MAP_EVERY X_GEN_TAC [`keys:int64`; `m:num`; `returnaddress:int64`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`keys:int64`; `conn:int64`; `sec:int64`; `cs:int64`;
                `prf:int32`; `m:num`; `pc:num`; `returnaddress:int64`;
                `stackpointer:int64`; `tga:int64`; `nwf:int64`; `sk:num`;
                `ka:int64`; `kl:num`;
                `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
     S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_TKC_STACK_SUB_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_TKC_SUBSUMED_TAC;
    REPEAT GEN_TAC THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
                (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN S2N_TKC_COND_TAC THEN
    TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
          lhand(concl th) = `val(prf:int32) <= 8`)) THEN
        ASM_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC wits THEN
    REWRITE_TAC(ALL::pdefs) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_tls13_keys_hstate_gcc13_O2;
      s2n_tls13_keys_new_gcc13_O2; s2n_tls13_keys_gcc13_O2;
      s2n_hmac_ctxs_gcc13_O2; ALL]) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV
      NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[S2N_TLS13_KEYS_HMAC_DIGEST_SIZES; GSYM NOT_LT]];;

let S2N_TLS13_KEYS_FROM_CONN_CV_CONTRACT_GCC13_O2 = prove
 (`!pc conn sec cs prf ha tga nwf sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (val prf <= 8 ==> ha = EL (val prf) s2n_hmac_hash_algs_gcc13_O2)
     ==> s2n_tls13_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha
           tga nwf sk ka kl mdr ko tlsb ea el ev`,
  S2N_TKC_CONTRACT_TAC s2n_tls13_keys_from_conn_contract_gcc13_O2
   [`m':num`; `i0:int64`; `i1:int64`; `i2:int64`; `i3:int64`;
    `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`]
   [s2n_tls13_keys_hash_gcc13_O2; s2n_tls13_keys_state_gcc13_O2;
    s2n_tls13_keys_impls_gcc13_O2; s2n_tls13_keys_ctxs_gcc13_O2;
    s2n_tls13_keys_fresh_gcc13_O2]);;

let S2N_TLS13_KEYS_FROM_CONN_SHRRT_CONTRACT_GCC13_O2 = prove
 (`!pc conn sec cs prf ha tga nwf sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (val prf <= 8 ==> ha = EL (val prf) s2n_hmac_hash_algs_gcc13_O2)
     ==> s2n_shrrt_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha
           tga nwf sk ka kl mdr ko tlsb ea el ev`,
  S2N_TKC_CONTRACT_TAC s2n_shrrt_keys_from_conn_contract_gcc13_O2
   [`m':num`; `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`]
   [s2n_shrrt_keys_hash_gcc13_O2; s2n_shrrt_keys_state_gcc13_O2]);;
