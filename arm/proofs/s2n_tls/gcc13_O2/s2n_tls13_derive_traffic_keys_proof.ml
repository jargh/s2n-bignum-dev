(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_derive_traffic_keys_spec.ml: the four   *)
(* NULL tests (error reports), then the two calls of s2n_hkdf_expand_label   *)
(* with a corollary of its theorem (S2N_DTK_HKDF) whose outcomes are merged  *)
(* for non-NULL pointers into success (the bytes of the output) or -1, with  *)
(* the hash states of the HMAC state kept on both, specialized to the label  *)
(* and the empty context of each call (HKDF_TH: the data of the label, its   *)
(* size and bytes; the context's NULL data and size 0, read from the image,  *)
(* ZERO_BLOB). The label blobs and the context are not NULL and the label    *)
(* data do not contain the address 0 since the image is at a multiple of     *)
(* 4096 and their offsets are not (PC_NONZERO, PC_NONOVERLAPPING). The       *)
(* helpers for the stack windows and frames are copied from                  *)
(* s2n_tls13_keys_from_conn_proof.ml with the prefix S2N_DTK_.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_traffic_keys_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_derive_traffic_keys"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_DTK_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_DTK_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_DTK_CONTAINED_TAC");;

let S2N_DTK_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_DTK_CONTAINED_TAC in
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

let S2N_DTK_SUBSUMED_TAC =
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
      | _ -> S2N_DTK_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_DTK_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_DTK_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_DTK_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_DTK_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_DTK_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_DTK_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_DTK_FLIP (MATCH_MP S2N_DTK_SUBREGION
                         (CONJ (S2N_DTK_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_DTK_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_DTK_STACK_BOUND = prove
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

let S2N_DTK_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_DTK_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_DTK_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_DTK_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c || concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two facts read c s = v and read c s = v' with v a variable: substitute    *)
(* v' for v (MERGE); the fact read wr s = v for a 32-bit register (WREG);    *)
(* the predicates of the HMAC state expanded into their facts (EXPAND).      *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_MERGE_TAC =
  let is_read_fact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),_),Var(_,_)) -> true | _ -> false) in
  let rec tac (asl,w) =
    let eqs = mapfilter (fun (_,th) ->
      if is_read_fact(concl th) then th else fail()) asl in
    let rec find_pair l =
      match l with
        [] -> failwith "S2N_DTK_MERGE_TAC"
      | th::rest ->
          let l1,v1 = dest_eq(concl th) in
          try let th2 = find (fun th2 -> lhand(concl th2) = l1 &&
                                         not(rand(concl th2) = v1)) rest in
              let v2 = rand(concl th2) in
              if is_var v1 then TRANS (SYM th) th2
              else if is_var v2 then TRANS (SYM th2) th
              else failwith "S2N_DTK_MERGE_TAC"
          with Failure _ -> find_pair rest in
    (try let eth = find_pair eqs in SUBST_ALL_TAC eth THEN tac
     with Failure _ -> ALL_TAC) (asl,w) in
  tac;;

let S2N_DTK_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_DTK_EXPAND_TAC =
  let defs = [s2n_hmac_ctxs_gcc13_O2] in
  let names = ["s2n_hmac_ctxs_gcc13_O2"] in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV
            NORMALIZE_RELATIVE_ADDRESS_CONV) (REWRITE_RULE defs th)))
    | _ -> NO_TAC));;

let S2N_DTK_VAL_TAC p =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses in the image or its data at an offset that is not a multiple of *)
(* 4096 are not NULL, for an image at a multiple of 4096.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_PC_MOD = prove
 (`!pc k. aligned 4096 (word pc:int64)
          ==> (pc + k) MOD 2 EXP 64 MOD 4096 = k MOD 4096`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[DIVIDES_MOD] THEN
  SUBGOAL_THEN `!x. x MOD 2 EXP 64 MOD 4096 = x MOD 4096`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `2 EXP 64 = 4096 * 2 EXP 52` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[MOD_MOD];
    ALL_TAC] THEN
  STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL]);;

let S2N_DTK_PC_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0) /\
              ~(word_add (word pc) (word k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP S2N_DTK_PC_MOD) THEN
  ASM_REWRITE_TAC[MOD_0]);;

let S2N_DTK_PC_NONOVERLAPPING = prove
 (`!pc k n. aligned 4096 (word pc:int64) /\ 0 < k MOD 4096 /\
            k MOD 4096 + n <= 4096
            ==> nonoverlapping (word(pc + k):int64,n) (word 0,1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[WORD_ADD_0; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  MP_TAC(SPECL [`pc:num`; `k + i:num`] S2N_DTK_PC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  SUBGOAL_THEN `i MOD 4096 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(k MOD 4096 + i) MOD 4096 = k MOD 4096 + i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The blob zero_length_blob of the image: NULL data and size 0.             *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_BYTES_ZERO = prove
 (`!(a:int64) n k m s.
     read (memory :> bytes(a,n)) s = 0 /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m = MIN (n - k) m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM READ_BYTES_MOD; GSYM READ_BYTES_DIV] THEN
  ASM_REWRITE_TAC[DIV_0; MOD_0]);;

let S2N_DTK_ZERO_WORDS = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,16)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32 (word_add a (word 8))) s = word 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`0`; `8`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_DTK_BYTES_ZERO)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`8`; `4`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_DTK_BYTES_ZERO)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

let S2N_DTK_ZERO_BLOB =
  let chunk = "rodata_zero_length_blob" in
  let th0 = REWRITE_RULE[s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let ant = lhand(concl th0) in
  let th1 = DISCH ant (SPECL [`0`; `16`]
             (MATCH_MP BYTES_LOADED_SUB_LIST (UNDISCH th0))) in
  let th2 = CONV_RULE(RAND_CONV(RAND_CONV SUB_LIST_CONV)) th1 in
  let th3 = REWRITE_RULE[bytes_loaded; READ_BYTELIST_EQ_BYTES; WORD_ADD_0]
             th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV) th3 in
  let th5 = CONV_RULE(RAND_CONV(RAND_CONV
              (REWRITE_CONV[num_of_bytelist; VAL_WORD_0] THENC
               NUM_REDUCE_CONV))) th4 in
  let th6 = MATCH_MP S2N_DTK_ZERO_WORDS (UNDISCH th5) in
  GEN_ALL(DISCH ant (CONV_RULE(ONCE_DEPTH_CONV
    (REWR_CONV(GSYM WORD_ADD) THENC RAND_CONV(REWRITE_CONV[GSYM ADD_ASSOC]
     THENC NUM_REDUCE_CONV))) th6));;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_hkdf_expand_label for non-NULL pointers, with its      *)
(* outcomes merged: success with the bytes of the output, or -1; on both the *)
(* hash states of the HMAC state are kept (from the representation of the    *)
(* state on success, STATE_CTXS) with only their contexts changed. Then its  *)
(* instances for a label with the data ldata, the size lsize and the bytes   *)
(* lb and the empty context (NULL data, size 0), with the HMAC state         *)
(* expanded, for the stack pointer of the calls.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_STATE_CTXS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`,
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_DTK_HKDF_STMT =
  let vs,body = strip_forall
    S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let a,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let p = el 1 args and c = el 3 args in
  let nn = `~(label:int64 = word 0) /\ ~(context:int64 = word 0) /\
            ~(out:int64 = word 0) /\ ~(st:int64 = word 0) /\
            ~(secret:int64 = word 0)` in
  let simp t = rhs(concl(REWRITE_CONV (CONJUNCTS(ASSUME nn)) t)) in
  let q' =
   `\s. read PC s = returnaddress /\
        (?m'. read (memory :> bytes(ka,kl)) s = m' /\
              s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s /\
              s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
                (ko:num->K) m [ictx; ikctx; octx; okctx] m') /\
        (read X0 s = word 0 /\
         read (memory :> bytelist(odata,val(osize:int32))) s =
         tls_hkdf_expand_label
           (s2n_hmac_hash_gcc13_O2 (H:num->byte list->byte list)
              (val(alg:int32)))
           (s2n_hmac_block_gcc13_O2 (val alg))
           (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb lb cb
           (val osize) \/
         read X0 s = word 0xffffffff)` in
  list_mk_forall(vs,mk_imp(mk_conj(nn,simp a),
    list_mk_comb(ensc,[el 0 args; simp p; q'; c])));;

let S2N_DTK_HKDF = prove
 (S2N_DTK_HKDF_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_DTK_STATE_CTXS]);;

let S2N_DTK_NONOVERLAPPING_0 = prove
 (`!(a:int64) b n. nonoverlapping (a,0) (b,n) <=> T`,
  SIMP_TAC[NONOVERLAPPING_TRIVIAL]);;

let S2N_DTK_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_DTK_HKDF_TH ldata lsize lb =
  let vars = fst(strip_forall(concl S2N_DTK_HKDF)) in
  let inst = [ldata,`ldata:int64`; lsize,`lsize:int32`; lb,`lb:byte list`;
              `word 0:int64`,`cdata:int64`; `word 0:int32`,`csize:int32`;
              `[]:byte list`,`cb:byte list`] in
  let vs = filter (fun v -> not(mem v (map snd inst))) vars in
  let th1 = INST inst (SPEC_ALL S2N_DTK_HKDF) in
  let th2 = CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th1 in
  let th3 = REWRITE_RULE[S2N_DTK_BYTELIST_0; S2N_DTK_NONOVERLAPPING_0; ALL;
                         s2n_hmac_ctxs_gcc13_O2] th2 in
  S2N_DTK_REBASE 1072 (GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th3));;

let S2N_DTK_KEY_TH =
  S2N_DTK_HKDF_TH
   `word(pc + data_s2n_tls13_label_traffic_secret_key_data):int64`
   `word 3:int32` `tls_ascii "key"`;;

let S2N_DTK_IV_TH =
  S2N_DTK_HKDF_TH
   `word(pc + data_s2n_tls13_label_traffic_secret_iv_data):int64`
   `word 2:int32` `tls_ascii "iv"`;;

(* ------------------------------------------------------------------------- *)
(* The calls, told apart by the label in X3, and the run of a path.          *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_CALL_TAC th label out odata osize k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let ex = S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_EXEC in
  S2N_DTK_WREG_TAC `read W1` `alg:int32` THEN
  S2N_SUBROUTINE_SIM_TAC (lth,ex,th)
   [`word_add keys (word 160):int64`; `alg:int32`; `secret:int64`; label;
    `word_add (word pc) (word rodata_zero_length_blob):int64`; out;
    `sdata:int64`; `ssize:int32`; `sb:byte list`; odata; osize; `fips:byte`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
    `stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
    `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_DTK_HKDF_HANDLER k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let l = mk_comb(`read X3:armstate->int64`,s) in
    let x3 = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                   lhand(concl th) = l) asl))) in
    if x3 = `word_add (word pc)
               (word data_s2n_tls13_label_traffic_secret_key):int64`
    then S2N_DTK_CALL_TAC S2N_DTK_KEY_TH x3 `key:int64` `kdata:int64`
           `ksize:int32` k
    else S2N_DTK_CALL_TAC S2N_DTK_IV_TH x3 `iv:int64` `idata:int64`
           `isize:int32` k);;

let S2N_DTK_RUN_TAC =
  let ex = S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hkdf_expand_label",
     (fun k -> S2N_DTK_HKDF_HANDLER k THEN S2N_DTK_EXPAND_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frames of the two calls composed, and the contents *)
(* of AWS-LC's region in the last state as the witness.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_DTK_POST_STATE" | s::_ -> s;;

let S2N_DTK_HMAC_FRAME_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_hmac_frame",_),[_;_;m0;_;_]) ->
        FIRST_ASSUM ACCEPT_TAC ORELSE
        (MATCH_MP_TAC S2N_HMAC_FRAME_TRANS THEN
         FIRST_ASSUM(fun th -> match strip_comb(concl th) with
             (Const("s2n_hmac_frame",_),[_;_;a;_;b]) when a = m0 ->
               EXISTS_TAC b THEN ASM_REWRITE_TAC[]
           | _ -> NO_TAC))
    | _ -> NO_TAC);;

let S2N_DTK_POST_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let s = S2N_DTK_POST_STATE w in
    let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
    let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                 lhand(concl th) = ka) asl))) in
    EXISTS_TAC v THEN
    REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ASM_REWRITE_TAC[] THEN S2N_DTK_HMAC_FRAME_TAC);;

let S2N_DTK_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_DTK_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_DTK_POST_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The setup, the paths of the NULL pointers, and the facts for the calls.   *)
(* ------------------------------------------------------------------------- *)

let S2N_DTK_PREP_TAC zfacts =
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1136):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  S2N_DTK_STACK_TAC 1136 1072 THEN S2N_DTK_SUBSTACK_TAC 1136 1072 THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_INIT_TAC "s0" THEN
  (if zfacts then
     FIRST_ASSUM(fun th -> match concl th with
         Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) ->
           STRIP_ASSUME_TAC(MATCH_MP S2N_DTK_ZERO_BLOB th)
       | _ -> NO_TAC) THEN
     S2N_DTK_EXPAND_TAC
   else ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC;;

let S2N_DTK_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`keys:int64`; `secret:int64`; `key:int64`; `iv:int64`; `alg:int32`;
    `sdata:int64`; `ssize:int32`; `sb:byte list`; `kdata:int64`;
    `ksize:int32`; `idata:int64`; `isize:int32`; `fips:byte`;
    `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1136 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
    `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
    `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_DTK_NULL_TAC =
  S2N_DTK_PREP_TAC false THEN S2N_DTK_RUN_TAC THEN S2N_DTK_END_TAC;;

let S2N_DTK_NULLS_TAC =
  ASM_CASES_TAC `keys:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_DTK_NULL_TAC; S2N_DTK_VAL_TAC `keys:int64`] THEN
  ASM_CASES_TAC `secret:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_DTK_NULL_TAC; S2N_DTK_VAL_TAC `secret:int64`] THEN
  ASM_CASES_TAC `key:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_DTK_NULL_TAC; S2N_DTK_VAL_TAC `key:int64`] THEN
  ASM_CASES_TAC `iv:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_DTK_NULL_TAC; S2N_DTK_VAL_TAC `iv:int64`];;

let S2N_DTK_MAIN_FACTS_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term (fun t -> match t with
            Const("nonoverlapping",_) -> true | _ -> false)) (concl th) &&
     can (find_term ((=) `keys:int64`)) (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`pc:num`; mk_small_numeral k] S2N_DTK_PC_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    STRIP_TAC])
   [layout "data_s2n_tls13_label_traffic_secret_key";
    layout "data_s2n_tls13_label_traffic_secret_iv";
    layout "rodata_zero_length_blob"] THEN
  MAP_EVERY (fun (k,n) ->
    MP_TAC(SPECL [`pc:num`; mk_small_numeral k; mk_small_numeral n]
                 S2N_DTK_PC_NONOVERLAPPING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC])
   [layout "data_s2n_tls13_label_traffic_secret_key_data",3;
    layout "data_s2n_tls13_label_traffic_secret_iv_data",2] THEN
  MP_TAC(SPECL [`keys:int64`; `592`; `160`] S2N_DTK_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_DTK_SETUP_TAC THEN S2N_DTK_NULLS_TAC THEN S2N_DTK_MAIN_FACTS_TAC THEN
  S2N_DTK_PREP_TAC true THEN S2N_DTK_RUN_TAC THEN S2N_DTK_END_TAC);;
