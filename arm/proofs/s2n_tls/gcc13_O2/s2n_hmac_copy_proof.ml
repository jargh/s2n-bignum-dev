(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_copy_spec.ml: the paths for a NULL to    *)
(* and a NULL from (the errors of s2n_hmac_state_validate), and with the     *)
(* representations of the two states expanded (the relations of the hash     *)
(* states as implications, HASH_STATE_ALT) the path of the copy: the fields  *)
(* copied, the four calls of s2n_hash_copy (REBASE: their stack region is at *)
(* the bottom of the region of the statement), each with an exit for its     *)
(* failure, and the two calls of s2n_ensure_memmove_trace for the pads. The  *)
(* relations of the other contexts are carried over the frames of the calls  *)
(* (TRANSFER_TAC) and the frames are chained at the end (HFRAME_TAC). The    *)
(* helpers are copies of those of s2n_hmac_init_proof.ml.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HMAC_COPY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_copy"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions: the difference word_sub a b is word  *)
(* c or word(sk + c) for a numeral c (as ALLOC_CONTAINED_TAC of              *)
(* utils/alloc_call.ml, for more forms of the addresses), and the leaves of  *)
(* a frame with it (as ALLOC_SUBSUMED_LEAF_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_HMAC_COPY_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_HMAC_COPY_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_HMAC_COPY_CONTAINED_TAC");;

let S2N_HMAC_COPY_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_HMAC_COPY_CONTAINED_TAC in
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

let S2N_HMAC_COPY_SUBSUMED_TAC =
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
      | _ -> S2N_HMAC_COPY_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_HMAC_COPY_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_HMAC_COPY_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size: the theorem of a  *)
(* callee for the stack pointer word_add stackpointer (word k), with its     *)
(* stack region (word_sub stackpointer (word sk),sk + k') (REBASE), and the  *)
(* facts about that region from those about the caller's larger one          *)
(* (SUBSTACK), with SUBREGION and FLIP; the frame of the caller above it,    *)
(* and the bound of the stack region (STACK_TAC).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_COPY_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_HMAC_COPY_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_HMAC_COPY_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_HMAC_COPY_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_HMAC_COPY_FLIP (MATCH_MP S2N_HMAC_COPY_SUBREGION
                         (CONJ (S2N_HMAC_COPY_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_HMAC_COPY_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_HMAC_COPY_STACK_BOUND = prove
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

let S2N_HMAC_COPY_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_HMAC_COPY_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_HMAC_COPY_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL, and a fixed region of l bytes j bytes above the bottom of the stack *)
(* region of sk + k bytes, with the facts about it from those about the      *)
(* region (FIXED_TAC); the facts about the stack region of a callee at the   *)
(* bottom removed after the call (UNWINDOW_TAC).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_HMAC_COPY_FIXED = prove
 (`!(sp:int64) sk j l k b n.
     j + l <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,n)
     ==> nonoverlapping (word_add sp (word j),l) (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[prove
     (`word_sub (word_add sp (word j)) (word_sub sp (word sk)):int64 =
       word(sk + j)`,
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE)] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`sk + j:num`; `sk + j:num`]
        (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HMAC_COPY_FIXED_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_HMAC_COPY_FIXED) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_HMAC_COPY_FLIP (MATCH_MP th (S2N_HMAC_COPY_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_HMAC_COPY_UNWINDOW_TAC j l =
  let w = if j = 0 then
            mk_pair(`word_sub stackpointer (word sk):int64`,
                    mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l))
          else
            mk_pair(mk_binop `word_sub:int64->int64->int64`
                      (mk_binop `word_add:int64->int64->int64`
                         `stackpointer:int64`
                         (mk_comb(`word:num->int64`,mk_small_numeral j)))
                      `word sk:int64`,
                    mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral l))
  in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),a),b) -> a = w || b = w
    | _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* The representation of a hash state with its relations as implications     *)
(* instead of a conditional, which the rewriting of the simulation keeps     *)
(* intact for a symbolic algorithm; a callee's theorem with it (ALT); the    *)
(* double zero extensions of the copied fields (ZX).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_HASH_STATE_ALT = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
     read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash) /\
     read (memory :> bytes32(word_add st (word 8))) s = word alg /\
     read (memory :> bytes8(word_add st (word 12))) s =
     (if ready then word 1 else word 0) /\
     read (memory :> bytes64(word_add st (word 16))) s = word(LENGTH bs) /\
     read (memory :> bytes64(word_add st (word 32))) s = ctx /\
     alg <= 8 /\ LENGTH bs < 2 EXP 64 /\ ~(ctx = word 0) /\
     mdr m ctx 0 [] /\
     (ready /\ ~(alg = 0) ==> mdr m ctx alg bs /\ ~(mds alg = word 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let S2N_HMAC_COPY_ALT th =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_HMAC_COPY_HASH_STATE_ALT] th);;

let S2N_HMAC_COPY_ZX = prove
 (`(!x:int16. word_zx(word_zx x:int32):int16 = x) /\
   (!x:byte. word_zx(word_zx x:int32):byte = x)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Relations of contexts carried over the frames of calls on other contexts  *)
(* (for each evp_md_ctx_frame mdr ko m p m', from mdr m q a bs, or an        *)
(* implication with it, for a q different from p, the same in m'), and       *)
(* s2n_hmac_frame mdr ko m ps m' from the chain of the frames of the calls   *)
(* (HFRAME_TAC).                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_IMP_TRANSFER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q a bs
    (P:bool) R.
     evp_md_ctx_frame mdr ko m p m' /\ ~(q = p) /\
     (P ==> mdr m q a bs /\ R)
     ==> (P ==> mdr m' q a bs /\ R)`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

let S2N_HMAC_COPY_TRANSFER_TAC =
  let flip th = GEN_REWRITE_RULE RAND_CONV [EQ_SYM_EQ] th in
  let mdr_atom t = match strip_comb t with
      (Var("mdr",_),[m;q;_;_]) -> Some(m,q) | _ -> None in
  let pass (asl,w) =
    let ths = map snd asl in
    let frames = filter (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let find_neq q p =
      try find (fun th -> dest_eq(dest_neg(concl th)) = (q,p)) neqs
      with Failure _ ->
        flip(find (fun th -> dest_eq(dest_neg(concl th)) = (p,q)) neqs) in
    let news = List.concat (map (fun fr ->
      let _,args = strip_comb(concl fr) in
      let m0 = el 2 args and p = el 3 args in
      mapfilter (fun th ->
        let c = concl th in
        match mdr_atom c with
          Some(m,q) when m = m0 ->
            let nth = find_neq q p in
            let th' =
              MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ nth th)) in
            if exists (fun t -> concl t = concl th') ths then fail()
            else th'
        | _ ->
          if is_imp c && is_conj(rand c) then
            (match mdr_atom(lhand(rand c)) with
               Some(m,q) when m = m0 ->
                 let nth = find_neq q p in
                 let th' = MATCH_MP S2N_HMAC_COPY_IMP_TRANSFER
                             (CONJ fr (CONJ nth th)) in
                 if exists (fun t -> concl t = concl th') ths then fail()
                 else th'
             | _ -> fail())
          else fail()) ths) frames) in
    if news = [] then failwith "no change"
    else MAP_EVERY ASSUME_TAC news (asl,w) in
  REPEAT pass;;

let S2N_HMAC_COPY_HFRAME_TAC =
  W(fun (asl,w) ->
    let _,args = strip_comb w in
    let m0 = el 2 args and m1 = el 4 args in
    let frs = mapfilter (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) -> (a,(b,(true,p)))
      | (Const("s2n_hmac_frame",_),[_;_;a;p;b]) -> (a,(b,(false,p)))
      | _ -> fail()) asl in
    let rec chain m =
      if m = m1 then [] else let (b,q) = assoc m frs in (b,q)::chain b in
    let one (b,(e,p)) =
      if e then
        MATCH_MP_TAC S2N_HMAC_FRAME_EVP THEN EXISTS_TAC p THEN
        ASM_REWRITE_TAC[MEM]
      else
        MATCH_MP_TAC S2N_HMAC_FRAME_MONO THEN EXISTS_TAC p THEN
        ASM_REWRITE_TAC[MEM] THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] in
    let rec tac l = match l with
        [] -> MATCH_ACCEPT_TAC S2N_HMAC_FRAME_REFL
      | [q] -> one q
      | ((b,_) as q)::rest ->
          MATCH_MP_TAC S2N_HMAC_FRAME_TRANS THEN EXISTS_TAC b THEN
          CONJ_TAC THENL [one q; tac rest] in
    tac (chain m0));;

(* ------------------------------------------------------------------------- *)
(* The simulation: S2N_RUN_TAC of s2n_stuffer_read_bytes_proof.ml with a     *)
(* list of offsets to stop at (RUN_TAC), through branches that the lemmas    *)
(* ths resolve (DRIVE_TAC); the value of a register; the final state with    *)
(* the frame apart from the rest of the postcondition (FINAL_TAC), and an    *)
(* existential readiness of outer equal to the one in the state (READY_TAC). *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_HMAC_COPY_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_HMAC_COPY_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_HMAC_COPY_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_HMAC_COPY_RUN_TAC: TLS variable")
              | None -> failwith "S2N_HMAC_COPY_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_HMAC_COPY_DRIVE_TAC run ths =
  let pc_cond asl w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),(Var(_,_) as s)) ->
        let l = mk_comb(`read PC:armstate->int64`,s) in
        (try is_cond(rhs(concl(snd(find (fun (_,th) ->
               is_eq(concl th) && lhand(concl th) = l) asl))))
         with Failure _ -> false)
    | _ -> false in
  let rec drive n (asl,w as g) =
    if pc_cond asl w then
      if n = 0 then failwith "S2N_HMAC_COPY_DRIVE_TAC: unresolved branch"
      else (S2N_PC_TAC ths THEN run THEN drive (n - 1)) g
    else ALL_TAC g in
  run THEN drive 10;;

let S2N_HMAC_COPY_VALUE asl r s =
  let l = mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,
                          r),s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_HMAC_COPY_FINAL_TAC tac =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then tac
    else if ocjs = [] then S2N_HMAC_COPY_FRAME_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [tac; S2N_HMAC_COPY_FRAME_TAC]);;

let S2N_HMAC_COPY_READY_TAC =
  W(fun (asl,w) ->
    let v,bod = dest_exists w in
    let c = find_term (fun t -> is_cond t &&
              let b = rand(rator(rator t)) in is_var b && not(b = v)) bod in
    EXISTS_TAC (rand(rator(rator c))) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The stack: the region of the statement has sk + 96 bytes, the frame of    *)
(* the function the 48 bytes at the top (stackpointer + 48);                 *)
(* s2n_hmac_state_validate uses the 48 bytes below it,                       *)
(* s2n_ensure_memmove_trace 16, and s2n_hash_copy the sk + 48 bytes at the   *)
(* bottom.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_SUB th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_HMAC_COPY_GCC13_O2_EXEC, th);;

let S2N_HMAC_COPY_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_HMAC_COPY_GCC13_O2_EXEC;;

let S2N_HMAC_COPY_PREP_TAC =
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 96):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_HMAC_COPY_STACK_TAC 96 48 THEN
  S2N_HMAC_COPY_FIXED_TAC 48 48 96 THEN
  S2N_HMAC_COPY_FIXED_TAC 0 48 96 THEN
  S2N_HMAC_COPY_FIXED_TAC 32 16 96 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_ADD] o
    check (fun th -> is_eq(concl th) && rand(concl th) = `tga:int64`));;

let S2N_HMAC_COPY_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`to:int64`; `from:int64`; `tictx:int64`; `tikctx:int64`; `toctx:int64`;
    `tokctx:int64`; `fictx:int64`; `fikctx:int64`; `foctx:int64`;
    `fokctx:int64`; `alg:num`; `key:byte list`; `msg:byte list`; `xp:num`;
    `dp:num`; `mds:num->int64`; `H:num->byte list->byte list`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `mmf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; MEM; DE_MORGAN_THM;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* ------------------------------------------------------------------------- *)
(* The calls: s2n_hmac_state_validate, s2n_hash_copy of the four hash states *)
(* (with the context, readiness and bytes of each), s2n_ensure_memmove_trace *)
(* of the pads; the end of a path, an error or the copy with the             *)
(* representations expanded.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_SVC = S2N_HMAC_COPY_SUB
  S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_COPY_HCC = S2N_HMAC_COPY_SUB
  (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    (S2N_HMAC_COPY_REBASE 48
      (S2N_HMAC_COPY_ALT S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_HMAC_COPY_MMC = S2N_HMAC_COPY_SUB
  S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_HMAC_COPY_SV_TAC k =
  S2N_HMAC_COPY_SVC [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                     `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                     `ev:num`] k;;

let S2N_HMAC_COPY_HC_TAC k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let x0 = S2N_HMAC_COPY_VALUE asl `X0` s in
    let ipad = `s2n_hmac_ipad_gcc13_O2 H alg key`
    and opad = `s2n_hmac_opad_gcc13_O2 H alg key` in
    let tctx,fctx,rdy,bs = assoc x0
     [`word_add to (word 16):int64`,
        (`tictx:int64`,`fictx:int64`,`T`,
         mk_binop `APPEND:byte list->byte list->byte list` ipad
           `msg:byte list`);
      `word_add to (word 72):int64`,
        (`tikctx:int64`,`fikctx:int64`,`T`,ipad);
      `word_add to (word 128):int64`,
        (`toctx:int64`,`foctx:int64`,`r:bool`,`[]:byte list`);
      `word_add to (word 184):int64`,
        (`tokctx:int64`,`fokctx:int64`,`T`,opad)] in
    S2N_HMAC_COPY_TRANSFER_TAC THEN
    S2N_HMAC_COPY_SUBSTACK_TAC 96 48 THEN
    S2N_HMAC_COPY_HCC
     [`read X0 s`; `read X1 s`; tctx; fctx; `alg:num`; rdy; bs;
      `mds:num->int64`; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
      `read X30 s`; `stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`;
      `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
      `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_HMAC_COPY_UNWINDOW_TAC 0 48);;

let S2N_HMAC_COPY_MM_TAC k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let x0 = S2N_HMAC_COPY_VALUE asl `X0` s in
    let lt,xt = assoc x0
     [`word_add to (word 240):int64`,(`word 128:int64`,`xp:num`);
      `word_add to (word 368):int64`,(`word 64:int64`,`dp:num`)] in
    ASSUME_TAC(CONV_RULE(RAND_CONV(DEPTH_CONV WORD_NUM_RED_CONV))
                 (REFL(mk_comb(`val:int64->num`,lt)))) THEN
    S2N_HMAC_COPY_MMC
     [`read X0 s`; `read X1 s`; lt; xt; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k);;

let S2N_HMAC_COPY_END_TAC =
  S2N_HMAC_COPY_TRANSFER_TAC THEN
  S2N_HMAC_COPY_FINAL_TAC
   (CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST
     [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      DISJ1_TAC THEN
      REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                  UNWIND_THM2] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_HMAC_COPY_ZX] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_HMAC_COPY_READY_TAC THEN NO_TAC;
             S2N_HMAC_COPY_HFRAME_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_HMAC_COPY_RUN_TAC (S2N_HMAC_COPY_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_HMAC_COPY_CS [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_state_validate", S2N_HMAC_COPY_SV_TAC;
    layout "s2n_hash_copy", S2N_HMAC_COPY_HC_TAC;
    layout "s2n_ensure_memmove_trace", S2N_HMAC_COPY_MM_TAC], []) in
  let null_end = S2N_HMAC_COPY_FINAL_TAC (ASM_REWRITE_TAC[] THEN NO_TAC) in
  let nonzero p =
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [p; `432`; mk_small_numeral k] S2N_HMAC_COPY_NONZERO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
     [16; 72; 128; 184; 240; 368] THEN
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`)))
     ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] in
  S2N_HMAC_COPY_INTRO_TAC THEN
  (* A NULL to *)
  ASM_CASES_TAC `to:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN S2N_HMAC_COPY_PREP_TAC THEN run THEN null_end;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(to:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN nonzero `to:int64` THEN
  (* A NULL from *)
  ASM_CASES_TAC `from:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN S2N_HMAC_COPY_PREP_TAC THEN run THEN null_end;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(from:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(to:int64 = word 0) /\ ~(from:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN nonzero `from:int64` THEN
  (* The copy, with the representations expanded *)
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; s2n_hmac_state_gcc13_O2;
              s2n_hmac_keyed_gcc13_O2; S2N_HMAC_COPY_HASH_STATE_ALT] THEN
  S2N_HMAC_COPY_PREP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RULE_ASSUM_TAC
   (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_HMAC_COPY_DRIVE_TAC run
   [ISPEC `word_add to (word 240):int64` VAL_EQ_0;
    ISPEC `word_add to (word 368):int64` VAL_EQ_0] THEN
  S2N_HMAC_COPY_END_TAC);;
