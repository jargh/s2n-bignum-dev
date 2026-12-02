(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_map_slot_spec.ml: the error reports for a     *)
(* NULL map and a capacity 0, and the chain of the five calls of the         *)
(* s2n_hash functions on the hash state in the frame (at stackpointer + 184  *)
(* after the offset of 240 below), each simulated with a corollary of the    *)
(* theorem of the callee for this use (the state not NULL, SHA-256, the      *)
(* fields that the previous calls leave; the outcomes merged into success    *)
(* and -1), whose stack region is rebased to the window of the callee in the *)
(* region of the statement, as in s2n_hmac_digest_proof.ml (whose stack and  *)
(* frame tactics are copied here). The failures of s2n_hash_new, _init,      *)
(* _update and _digest all go to the call of s2n_hash_free. The slot is the  *)
(* remainder that UDIV and MSUB compute from the first word of the digest,   *)
(* read from the 32 bytes that s2n_hash_digest wrote; the relations of the   *)
(* other AWS-LC contexts are carried through the frames of the calls (CHAIN) *)
(* to the frame at NULL (the new context was fresh).                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_slot_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_MAP_SLOT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_map_slot"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), and the leaves of a frame with it; the frame at the end of a  *)
(* path (copies of the tactics of s2n_hmac_digest_proof.ml).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_MAP_SLOT_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_MAP_SLOT_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_MAP_SLOT_CONTAINED_TAC");;

let S2N_MAP_SLOT_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_MAP_SLOT_CONTAINED_TAC in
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

let S2N_MAP_SLOT_SUBSUMED_TAC =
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
      | _ -> S2N_MAP_SLOT_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_MAP_SLOT_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_MAP_SLOT_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_MAP_SLOT_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_MAP_SLOT_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_MAP_SLOT_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_MAP_SLOT_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_MAP_SLOT_FLIP (MATCH_MP S2N_MAP_SLOT_SUBREGION
                         (CONJ (S2N_MAP_SLOT_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

(* The frame of the caller, above the stack region of the callee, and the    *)
(* bound of the stack region from a fact about it                            *)

let S2N_MAP_SLOT_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_MAP_SLOT_STACK_BOUND = prove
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

let S2N_MAP_SLOT_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_MAP_SLOT_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_MAP_SLOT_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;


(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement (the window word_sub (word_add      *)
(* stackpointer (word j)) (word sk)): its theorem for the stack pointer      *)
(* word_add stackpointer (word(j + l)) with that region (REBASE2), and the   *)
(* facts about it (GWINDOW_TAC) and about the frame of the caller above it   *)
(* (ABOVE2_TAC).                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_MAP_SLOT_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_MAP_SLOT_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_MAP_SLOT_GWINDOW = prove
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

let S2N_MAP_SLOT_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_MAP_SLOT_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_MAP_SLOT_FLIP (MATCH_MP th (S2N_MAP_SLOT_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_MAP_SLOT_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_MAP_SLOT_STACK_ABOVE) THEN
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

(* ------------------------------------------------------------------------- *)
(* Addresses that are not NULL: word(pc + k) for a k that is not a multiple  *)
(* of 4096 (as in s2n_hash_init_proof.ml), and word_add sp (word k) for an   *)
(* aligned sp and a k that is not a multiple of 16.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_PC_NZ k =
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

let S2N_MAP_SLOT_SP_NZ k =
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 16 (sp:int64)`,
    mk_neg(mk_eq(mk_comb(mk_comb(`word_add:int64->int64->int64`,`sp:int64`),
                         mk_comb(`word:num->int64`,kt)),`word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`sp:int64`,
      mk_comb(`word_neg:int64->int64`,mk_comb(`word:num->int64`,kt))))
     SUBST_ALL_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)));;

(* ------------------------------------------------------------------------- *)
(* The callees, for the calls here: the hash state st is not NULL, the       *)
(* algorithm is SHA-256 (4) and the fields of the state are those that the   *)
(* previous calls leave; the outcomes are merged into success (with what the *)
(* next call needs) and -1, with the context still a context.                *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_NEW = prove
 (`!st m pc returnaddress stackpointer tga nwf sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 32)),sk + 32;
          tlsb,libs2n_tls_size; ea,el; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
               ?r m'. read (memory :> bytes64(word_add st (word 32))) s = r /\
                      read (memory :> bytes(ka,kl)) s = m' /\
                      evp_md_ctx_frame mdr ko m r m' /\
                      (~(r = word 0) ==> !a bs. ~mdr m r a bs) /\
                      (if r = word 0 then read X0 s = word 0xffffffff
                       else read X0 s = word 0 /\ mdr m' r 0 []))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32);
                      memory :> bytes(st,40);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:int64`; `(\a. word 0):num->int64`; `m:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `nwf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
    S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`r:int64`; `m':num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let S2N_MAP_SLOT_VAL4 = prove
 (`val(word 4:int32) = 4`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_MAP_SLOT_INIT = prove
 (`!st ctx mds m pc returnaddress stackpointer tga dif sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 48)),sk + 48;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ~(ctx = word 0) /\ mdr m ctx 0 []
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read W1 s = word 4 /\
               read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m ctx m' /\ mdr m' ctx 0 [] /\
                    (read X0 s = word 0 /\
                     read (memory :> bytes32(word_add st (word 8))) s =
                     word 4 /\
                     read (memory :> bytes8(word_add st (word 12))) s =
                     word 1 /\
                     read (memory :> bytes64(word_add st (word 16))) s =
                     word 0 /\
                     mdr m' ctx 4 [] /\ ~(mds 4 = word 0) \/
                     read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48);
                      memory :> bytes(word_add st (word 8),16);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:int64`; `word 4:int32`; `ctx:int64`; `mds:num->int64`;
    `m:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `dif:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[S2N_MAP_SLOT_VAL4] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LENGTH] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]);;

let S2N_MAP_SLOT_UPDATE = prove
 (`!st data size d ctx mds m pc returnaddress stackpointer tga mdf duf sk
    ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 80)),sk + 80;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80)
                    (data,val size) /\
     nonoverlapping (data,val size) (ka,kl) /\
     ~(ctx = word 0) /\ mdr m ctx 0 [] /\ mdr m ctx 4 [] /\
     ~(mds 4 = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_update) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
               read (memory :> bytes32(word_add st (word 8))) s = word 4 /\
               read (memory :> bytes8(word_add st (word 12))) s = word 1 /\
               read (memory :> bytes64(word_add st (word 16))) s = word 0 /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytelist(data,val size)) s = d /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m ctx m' /\ mdr m' ctx 0 [] /\
                    (read X0 s = word 0 /\
                     read (memory :> bytes64(word_add st (word 16))) s =
                     word(LENGTH d) /\
                     mdr m' ctx 4 d \/
                     read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80);
                      memory :> bytes(word_add st (word 16),8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:int64`; `data:int64`; `size:int32`; `d:byte list`;
    `ctx:int64`; `4`; `T`; `[]:byte list`; `mds:num->int64`; `m:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mdf:int64`; `duf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[SUBSUMED_REFL];
    MAP_EVERY X_GEN_TAC [`s0:armstate`; `s:armstate`] THEN
    REWRITE_TAC[s2n_hash_state_gcc13_O2; APPEND; LENGTH; ADD_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
      (K ALL_TAC))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]);;

let S2N_MAP_SLOT_VAL32 = prove
 (`val(word 32:int32) = 32`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_MAP_SLOT_EL4 = prove
 (`EL 4 s2n_hash_digest_sizes_gcc13_O2 = 32`,
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REFL_TAC);;

let S2N_MAP_SLOT_DIGEST = prove
 (`!st out bs ctx mds (H:num->byte list->byte list) HL m pc returnaddress
    stackpointer tga mdf szf fnf xff sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     HL 4 = 32 /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 96)),sk + 96;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ~(out = word 0) /\
     nonoverlapping (word_sub stackpointer (word(sk + 96)),sk + 96)
                    (out,32) /\
     ALL (nonoverlapping (out,32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; st,56] /\
     LENGTH bs < 2 EXP 64 /\
     ~(ctx = word 0) /\ mdr m ctx 0 [] /\ mdr m ctx 4 bs /\
     ~(mds 4 = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_digest) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\ read X1 s = out /\ read W2 s = word 32 /\
               read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
               read (memory :> bytes32(word_add st (word 8))) s = word 4 /\
               read (memory :> bytes8(word_add st (word 12))) s = word 1 /\
               read (memory :> bytes64(word_add st (word 16))) s =
               word(LENGTH bs) /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    evp_md_ctx_frame mdr ko m ctx m' /\ mdr m' ctx 0 [] /\
                    (read X0 s = word 0 /\
                     read (memory :> bytelist(out,32)) s = H 4 bs \/
                     read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 96)),
                                      sk + 96);
                      memory :> bytes(word_add st (word 12),12);
                      memory :> bytes(out,32);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:int64`; `out:int64`; `word 32:int32`; `ctx:int64`; `4`;
    `T`; `bs:byte list`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
    S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[S2N_MAP_SLOT_VAL32; S2N_MAP_SLOT_EL4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[SUBSUMED_REFL];
    MAP_EVERY X_GEN_TAC [`s0:armstate`; `s:armstate`] THEN
    REWRITE_TAC[s2n_hash_state_gcc13_O2; LENGTH] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
      (K ALL_TAC))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]);;

let S2N_MAP_SLOT_FREE = prove
 (`!st ctx m pc returnaddress stackpointer tga fcf sk ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 64)),sk + 64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 64)),sk + 64;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     (ctx = word 0 \/ mdr m ctx 0 [])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_hash_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
               read (memory :> bytes64(word_add st (word 32))) s = ctx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                    (~(ctx = word 0) ==> !a bs. ~mdr m' ctx a bs) /\
                    evp_md_ctx_frame mdr ko m ctx m')
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 64)),
                                      sk + 64);
                      memory :> bytes(word_add st (word 8),32);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:int64`; `word(pc + data_s2n_evp_hash):int64`;
    `ctx:int64`; `m:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `fcf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
    S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(S2N_MAP_SLOT_PC_NZ 1017680) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame at NULL from the frames of the calls on a fresh context, the    *)
(* length of a byte list in memory, the first word of the digest, and the    *)
(* remainder that UDIV and MSUB compute (as in s2n_hmac_reset_proof.ml).     *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_FRAME_NULL = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m r m'.
     evp_md_ctx_frame mdr ko m r m' /\
     (~(r = word 0) ==> !a bs. ~mdr m r a bs)
     ==> evp_md_ctx_frame mdr ko m (word 0) m'`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_MAP_SLOT_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_MAP_SLOT_BYTES32 = prove
 (`!(a:int64) l s.
     read (memory :> bytelist(a,32)) s = l
     ==> read (memory :> bytes32 a) s = word(num_of_bytelist l MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes32; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_MAP_SLOT_REM = prove
 (`!x y:N word. iword(ival x - ival(word_udiv x y) * ival y):N word =
                word(val x MOD val y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ] THEN
  MP_TAC(ISPEC `x:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `y:N word` IVAL_VAL_CONG) THEN
  MP_TAC(ISPEC `word_udiv x y:N word` IVAL_VAL_CONG) THEN
  REWRITE_TAC[VAL_WORD_UDIV] THEN
  MP_TAC(SPECL [`val(x:N word)`; `val(y:N word)`]
    (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The frames of AWS-LC's region at the end: evp_md_ctx_frame mdr ko m0 p mn *)
(* from the frames of the calls at p that end in mn (CHAIN), and the frame   *)
(* at NULL from that at the context (KA).                                    *)
(* ------------------------------------------------------------------------- *)

let rec S2N_MAP_SLOT_CHAIN_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let m0 = el 2 args and p = el 3 args and mn = el 4 args in
  if mn = m0 then MATCH_ACCEPT_TAC EVP_MD_CTX_FRAME_REFL g else
  let fth = snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("evp_md_ctx_frame",_),[_;_;_;q;b]) -> b = mn && q = p
    | _ -> false) asl) in
  let mk = el 2 (snd(strip_comb(concl fth))) in
  (MATCH_MP_TAC EVP_MD_CTX_FRAME_TRANS THEN EXISTS_TAC mk THEN
   CONJ_TAC THENL [S2N_MAP_SLOT_CHAIN_TAC; ACCEPT_TAC fth]) g;;

let S2N_MAP_SLOT_KA_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let mn = el 4 args in
  let fth = snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("evp_md_ctx_frame",_),[_;_;_;_;b]) -> b = mn
    | _ -> false) asl) in
  let p = el 3 (snd(strip_comb(concl fth))) in
  if p = `word 0:int64` then S2N_MAP_SLOT_CHAIN_TAC g else
  (MATCH_MP_TAC S2N_MAP_SLOT_FRAME_NULL THEN EXISTS_TAC p THEN
   CONJ_TAC THENL [S2N_MAP_SLOT_CHAIN_TAC; FIRST_ASSUM ACCEPT_TAC]) g;;

(* The 32-bit register wr of the state before step k is t (from the 64-bit  *)
(* register), for the 32-bit arguments of the callees                       *)

let S2N_MAP_SLOT_WREG_TAC wr k t =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let rd = `read:((armstate,int32)component)->armstate->int32` in
  SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(rd,wr),s),t)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The ends of the paths: the error reports (END), and the paths with the    *)
(* hash calls (MAIN_END), with the slot computed and the frames composed.    *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_MAP_SLOT_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; WORD_ZX_ZX_32_64; COND_ID] THEN
         CONV_TAC NUM_REDUCE_CONV THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_MAP_SLOT_MAIN_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_MAP_SLOT_REM; s2n_map_slot_gcc13_O2;
                  VAL_WORD; DIMINDEX_32; ARITH_RULE `2 EXP 32 = 4294967296`;
                  MOD_MOD_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_MAP_SLOT_FRAME_TAC;
         REWRITE_TAC[UNWIND_THM1] THEN S2N_MAP_SLOT_KA_TAC;
         CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MAP_SLOT_GCC13_O2_EXEC in
  let len = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let new_sim = S2N_SUBROUTINE_SIM_TAC (len, ex,
        S2N_MAP_SLOT_REBASE2 64 32 S2N_MAP_SLOT_NEW)
  and init_sim = S2N_SUBROUTINE_SIM_TAC (len, ex,
        S2N_MAP_SLOT_REBASE2 48 48 S2N_MAP_SLOT_INIT)
  and upd_sim = S2N_SUBROUTINE_SIM_TAC (len, ex,
        S2N_MAP_SLOT_REBASE2 16 80 S2N_MAP_SLOT_UPDATE)
  and dig_sim = S2N_SUBROUTINE_SIM_TAC (len, ex,
        CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (S2N_MAP_SLOT_REBASE 96 S2N_MAP_SLOT_DIGEST))
  and free_sim = S2N_SUBROUTINE_SIM_TAC (len, ex,
        S2N_MAP_SLOT_REBASE2 32 64 S2N_MAP_SLOT_FREE) in
  (* The hash state, its context and AWS-LC's region at the call state *)
  let st_t = `word_add stackpointer (word 184):int64`
  and ctx_t = `read (memory :> bytes64(word_add stackpointer (word 216))) s`
  and ka_t = `read (memory :> bytes(ka,kl)) s`
  and mdr_t = `mdr:num->int64->num->byte list->bool` in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hash_init",
     (fun k -> S2N_MAP_SLOT_WREG_TAC `W1` k `word 4:int32` THEN
        init_sim [st_t; ctx_t; `mds:num->int64`; ka_t; `pc:num`;
          `read X30 s`; `stackpointer:int64`; `tga:int64`; `dif:int64`;
          `sk:num`; `ka:int64`; `kl:num`; mdr_t; `ko:num->K`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k);
     layout "s2n_hash_update",
     (fun k -> S2N_MAP_SLOT_WREG_TAC `W2` k `ks:int32` THEN
        upd_sim [st_t; `kd:int64`; `ks:int32`; `kb:byte list`; ctx_t;
          `mds:num->int64`; ka_t; `pc:num`; `read X30 s`;
          `stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`;
          `sk:num`; `ka:int64`; `kl:num`; mdr_t; `ko:num->K`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k);
     layout "s2n_hash_digest",
     (fun k -> S2N_MAP_SLOT_WREG_TAC `W2` k `word 32:int32` THEN
        dig_sim [st_t; `word_add stackpointer (word 152):int64`;
          `kb:byte list`; ctx_t; `mds:num->int64`;
          `H:num->byte list->byte list`; `HL:num->num`; ka_t; `pc:num`;
          `read X30 s`; `stackpointer:int64`; `tga:int64`; `mdf:int64`;
          `szf:int64`; `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`;
          `kl:num`; mdr_t; `ko:num->K`; `tlsb:int64`; `ea:int64`;
          `el:num`; `ev:num`] k THEN
        TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_MAP_SLOT_BYTES32 o
          check (fun th -> is_eq(concl th) &&
            rand(concl th) = `(H:num->byte list->byte list) 4 kb`))));
     layout "s2n_hash_free",
     (fun k -> free_sim [st_t; ctx_t; ka_t; `pc:num`; `read X30 s`;
          `stackpointer:int64`; `tga:int64`; `fcf:int64`; `sk:num`;
          `ka:int64`; `kl:num`; mdr_t; `ko:num->K`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k)]) in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 240):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`map:int64`; `key:int64`; `slot:int64`; `cap:int32`;
    `kd:int64`; `ks:int32`; `kb:byte list`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 240 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `nwf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `fcf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL map *)
  ASM_CASES_TAC `map:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN ARM_STEPS_TAC ex (1--4) THEN
    S2N_PC_TAC[VAL_EQ_0] THEN run THEN S2N_MAP_SLOT_END_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(map:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  (* A capacity 0 *)
  ASM_CASES_TAC `cap:int32 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN run THEN S2N_PC_TAC[VAL_EQ_0] THEN
    run THEN S2N_PC_TAC[VAL_EQ_0] THEN run THEN S2N_MAP_SLOT_END_TAC;
    ALL_TAC] THEN
  (* The windows of the callees in the stack region; the hash state at     *)
  (* stackpointer + 184 and the digest at stackpointer + 152 not NULL       *)
  ASM_REWRITE_TAC[] THEN
  S2N_MAP_SLOT_STACK_TAC 240 96 THEN S2N_MAP_SLOT_SUBSTACK_TAC 240 96 THEN
  MAP_EVERY (fun (j,l) ->
    S2N_MAP_SLOT_GWINDOW_TAC j l 240 THEN S2N_MAP_SLOT_ABOVE2_TAC j l 240)
   [64,32; 48,48; 16,80; 32,64] THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 240):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST [`stackpointer:int64`,`sp:int64`] (S2N_MAP_SLOT_SP_NZ 184)) THEN
  MP_TAC(INST [`stackpointer:int64`,`sp:int64`] (S2N_MAP_SLOT_SP_NZ 152)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  prep THEN RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  SUBGOAL_THEN `LENGTH(kb:byte list) < 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_MAP_SLOT_BYTELIST_LENGTH o
      check (fun th -> is_eq(concl th) && rand(concl th) = `kb:byte list`))
    THEN MP_TAC(ISPEC `ks:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* The zeroing of the state and the digest, and s2n_hash_new *)
  ARM_STEPS_TAC ex (1--4) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (5--8) THEN S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC ex (9--19) THEN
  new_sim [st_t; `m:num`; `pc:num`; `read X30 s`; `stackpointer:int64`;
    `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`; `kl:num`; mdr_t;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 20 THEN
  (* A NULL context (the error of s2n_hash_new), or the other calls *)
  ASM_CASES_TAC `r:int64 = word 0` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `r:int64 = word 0`)) THEN
    run THEN S2N_MAP_SLOT_MAIN_END_TAC;
    run THEN S2N_MAP_SLOT_MAIN_END_TAC]);;
