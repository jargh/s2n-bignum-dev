(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_derive_secret_spec.ml, as that of             *)
(* s2n_extract_secret_proof.ml (whose helpers are copied with the prefix     *)
(* S2N_DS_): memset of the HMAC state of the frame, the calls of             *)
(* s2n_hmac_new, s2n_hmac_digest_size, s2n_hkdf_expand_label and             *)
(* s2n_hmac_free, the frames of the calls composed at the end, and the       *)
(* callees' stack windows added only around their calls. The cases of the    *)
(* label and the context are split after the call of s2n_hkdf_expand_label   *)
(* (COND), so that the steps before it are shared; the length hl of the      *)
(* digests is abbreviated, and the size of out written before the call is    *)
(* put into the form word hl (ZXEQ8).                                        *)
(*                                                                           *)
(* S2N_DERIVE_SECRET_HKDF_GCC13_O2, the statement of s2n_hkdf_expand_label   *)
(* with the facts about the HMAC state in its failure cases gathered into    *)
(* one conjunct for the non-NULL pointers (DROP_KEPT), is a lemma from the   *)
(* theorem of s2n_hkdf_expand_label.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_DERIVE_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_derive_secret"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_DS_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_DS_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_DS_CONTAINED_TAC");;

let S2N_DS_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_DS_CONTAINED_TAC in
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

let S2N_DS_SUBSUMED_TAC =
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
      | _ -> S2N_DS_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_DS_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_DS_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_DS_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_DS_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_DS_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_DS_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_DS_FLIP (MATCH_MP S2N_DS_SUBREGION
                         (CONJ (S2N_DS_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_DS_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_DS_STACK_BOUND = prove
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

let S2N_DS_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_DS_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_DS_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption (a callee's postcondition).   *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_DS_COND_TAC =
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
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement: its theorem for the stack pointer  *)
(* word_add stackpointer (word(j + l)) with the window                       *)
(* (word_sub (word_add stackpointer (word j)) (word sk),sk + l) (REBASE2),   *)
(* and the facts about the window (GWINDOW_TAC) and about the frame of the   *)
(* caller above it (ABOVE2_TAC), as in s2n_custom_hkdf_extract_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_DS_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_DS_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_DS_GWINDOW = prove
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

let S2N_DS_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_DS_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_DS_FLIP (MATCH_MP th (S2N_DS_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_DS_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_DS_STACK_ABOVE) THEN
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
(* memset with 0 for a numeral length, its result as the bytes 0 (as in      *)
(* s2n_tls13_generate_unsigned_cert_verify_content_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_DS_MEMSET_ZERO = prove
 (`!f ea el ev.
     memset_contract f ea el ev
     ==> !dst n returnaddress.
           n < 2 EXP 64 /\ nonoverlapping (dst,n) (ea,el)
           ==> ensures arm
                (\s. read PC s = f /\
                     read X30 s = returnaddress /\
                     C_ARGUMENTS [dst; word 0; word n] s /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = returnaddress /\
                     read X0 s = dst /\
                     read (memory :> bytes(dst,n)) s = 0)
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X30] ,,
                 MAYCHANGE [memory :> bytes(dst,n)])`,
  REWRITE_TAC[memset_contract] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`dst:int64`; `word 0:int64`; `word n:int64`; `returnaddress:int64`]) THEN
  SUBGOAL_THEN `val(word n:int64) = n` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_DS_ZERO_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_0]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The predicates of the postconditions of the calls expanded into their     *)
(* facts (the disjunctions as single facts), so that the next steps keep     *)
(* them (EXPAND_TAC); the frames of the calls composed.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_EXPAND_TAC =
  let defs = [s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL] in
  let names = ["s2n_tls13_keys_hstate_gcc13_O2"; "s2n_hmac_ctxs_gcc13_O2";
               "s2n_tls13_keys_distinct_gcc13_O2"] in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(ONCE_DEPTH_CONV
            NORMALIZE_RELATIVE_ADDRESS_CONV) (REWRITE_RULE defs th)))
    | _ -> NO_TAC));;

let S2N_DS_FRAME3 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 m3
    c0 c1 c2 c3.
     evp_md_ctx_frame mdr ko m (word 0) m1 /\
     s2n_tls13_keys_new_gcc13_O2 mdr m [c0; c1; c2; c3] /\
     s2n_hmac_frame mdr ko m1 [c0; c1; c2; c3] m2 /\
     s2n_hmac_frame mdr ko m2 [c0; c1; c2; c3] m3
     ==> evp_md_ctx_frame mdr ko m (word 0) m3`,
  REWRITE_TAC[evp_md_ctx_frame; s2n_hmac_frame; s2n_tls13_keys_new_gcc13_O2;
              ALL; MEM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `a:num`; `bs:byte list`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(q:int64 = c0) /\ ~(q = c1) /\ ~(q = c2) /\ ~(q = c3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two facts read c s = v and read c s = v' with v a variable: substitute    *)
(* v' for v (MERGE); the fact read wr s = v for a 32-bit register (WREG).    *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_MERGE_TAC =
  let is_read_fact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),_),Var(_,_)) -> true | _ -> false) in
  let rec tac (asl,w) =
    let eqs = mapfilter (fun (_,th) ->
      if is_read_fact(concl th) then th else fail()) asl in
    let rec find_pair l =
      match l with
        [] -> failwith "S2N_DS_MERGE_TAC"
      | th::rest ->
          let l1,v1 = dest_eq(concl th) in
          try let th2 = find (fun th2 -> lhand(concl th2) = l1 &&
                                         not(rand(concl th2) = v1)) rest in
              let v2 = rand(concl th2) in
              if is_var v1 then TRANS (SYM th) th2
              else if is_var v2 then TRANS (SYM th2) th
              else failwith "S2N_DS_MERGE_TAC"
          with Failure _ -> find_pair rest in
    (try let eth = find_pair eqs in SUBST_ALL_TAC eth THEN tac
     with Failure _ -> ALL_TAC) (asl,w) in
  tac;;

let S2N_DS_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The digest lengths of the algorithms from 0 to 6, the facts about the hl  *)
(* bytes of the buffer of out from those about its olen bytes (ODATA), and   *)
(* the zero extensions of the byte hl (ZXEQ8, as in                          *)
(* s2n_custom_hkdf_extract_proof.ml).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_SIZES = prove
 (`!a. a <= 6
       ==> EL a s2n_hash_digest_sizes_gcc13_O2 =
           EL a s2n_hmac_digest_sizes_gcc13_O2 /\
           EL a s2n_hmac_digest_sizes_gcc13_O2 <= 64 /\
           (EL a s2n_hmac_digest_sizes_gcc13_O2 = 0 <=> a = 0)`,
  REWRITE_TAC[ARITH_RULE `a <= 6 <=> a < 7`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_DS_ODATA_TAC =
  ASSUM_LIST(fun ths ->
    let le = ASSUME `hl <= olen` in
    let one th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_)
          when a = `odata:int64,olen:num` ->
          MATCH_MP S2N_DS_SUBREGION (CONJ th le)
      | Comb(Comb(Const("nonoverlapping",_),_),b)
          when b = `odata:int64,olen:num` ->
          S2N_DS_FLIP(MATCH_MP S2N_DS_SUBREGION
                         (CONJ (S2N_DS_FLIP th) le))
      | _ -> failwith "S2N_DS_ODATA_TAC" in
    MAP_EVERY (fun th -> try ASSUME_TAC(one th) with Failure _ -> ALL_TAC)
              ths);;

let S2N_DS_ZXV8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 256 ==> x < 4294967296 /\ x < 18446744073709551616`]);;

let S2N_DS_ZXEQ8 = prove
 (`!n. n < 256 ==> word_zx(word_zx(word_zx(word n:byte):int32):int64):int32 =
                   word n /\
                   val(word n:byte) = n /\ val(word n:int32) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word n:byte) = n /\ val(word n:int32) = n`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM VAL_EQ; S2N_DS_ZXV8]]);;

(* The facts about hl from the assumption hl <= 64 (none if it is absent)    *)

let S2N_DS_HLTHS (asl,w) =
  try CONJUNCTS(MATCH_MP S2N_DS_ZXEQ8
        (MP (ARITH_RULE `hl <= 64 ==> hl < 256`) (ASSUME `hl <= 64`)))
  with Failure _ -> [];;

(* ------------------------------------------------------------------------- *)
(* The calls. The HMAC state of the frame is at word_add stackpointer (word  *)
(* 1152), the byte of the digest length at word_add stackpointer (word       *)
(* 1151).                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_DS_POST_STATE" | s::_ -> s;;

let S2N_DS_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* Remove the facts about a callee's stack window after its call (stores     *)
(* check each memory fact against every fact of disjointness)                *)

let S2N_DS_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

let S2N_DS_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let ths = map snd asl in
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let m3 =
      if is_eq c1 && rand c1 = x then lhand c1 else
      let s = S2N_DS_POST_STATE w in
      let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
      rand(concl(find (fun th -> is_eq(concl th) &&
                                 lhand(concl th) = ka) ths)) in
    let evp = find (fun th -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;a;_;_]) -> a = `m:num`
      | _ -> false) ths in
    let m1 = rand(concl evp) in
    let nw = find (fun th -> match strip_comb(concl th) with
        (Const("s2n_tls13_keys_new_gcc13_O2",_),_) -> true
      | _ -> false) ths in
    let cs = dest_list(rand(concl nw)) in
    let hf a = try Some(find (fun th -> match strip_comb(concl th) with
        (Const("s2n_hmac_frame",_),[_;_;x;_;_]) -> x = a
      | _ -> false) ths) with Failure _ -> None in
    let m2 = match hf m1 with
        Some th when rand(concl th) <> m3 -> rand(concl th)
      | _ -> m1 in
    EXISTS_TAC m3 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_DS_FRAME3 THEN
    MAP_EVERY EXISTS_TAC ([m1; m2] @ cs) THEN
    ASM_REWRITE_TAC[S2N_HMAC_FRAME_REFL]);;

let S2N_DS_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_DS_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_DS_KA_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

let S2N_DS_VAL0 = INST_TYPE [`:32`,`:N`] VAL_WORD_0;;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_hkdf_expand_label in the form that the call below uses *)
(* (S2N_DERIVE_SECRET_HKDF_GCC13_O2): the facts about the HMAC state in the  *)
(* failure cases of its postcondition (that the hash states still have their *)
(* implementation and contexts, s2n_hmac_ctxs_gcc13_O2, with only those      *)
(* contexts changed, s2n_hmac_frame) gathered into one conjunct for all the  *)
(* cases of non-NULL pointers, where the success case gives them from the    *)
(* representation of the state (STATE_CTXS).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_DS_IS_KEPT =
  let rec kept t =
    if is_imp t then kept(rand t) else
    is_exists t &&
    (let _,b = dest_exists t in
     is_conj b &&
     (match strip_comb(lhand(rand b)) with
        Const("s2n_hmac_ctxs_gcc13_O2",_),_ -> true | _ -> false)) in
  kept;;

let rec S2N_DS_DROP_KEPT t =
  if is_conj t then
    let l,r = dest_conj t in
    if S2N_DS_IS_KEPT r then S2N_DS_DROP_KEPT l
    else mk_conj(S2N_DS_DROP_KEPT l,S2N_DS_DROP_KEPT r)
  else if is_disj t then
    let l,r = dest_disj t in mk_disj(S2N_DS_DROP_KEPT l,S2N_DS_DROP_KEPT r)
  else if is_cond t then
    let c,(x,y) = dest_cond t in
    mk_cond(c,S2N_DS_DROP_KEPT x,S2N_DS_DROP_KEPT y)
  else t;;

let S2N_DERIVE_SECRET_HKDF_GCC13_O2_STMT =
  let vs,body = strip_forall
    S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let a,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let p = el 1 args and q = el 2 args and c = el 3 args in
  let sv,qb = dest_abs q in
  let extra =
   `~(label:int64 = word 0) /\ ~(context:int64 = word 0) /\
    ~(out:int64 = word 0) /\ ~(st:int64 = word 0) /\
    ~(secret:int64 = word 0)
    ==> ?m'. read (memory :> bytes(ka,kl)) s = m' /\
             s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
               (ko:num->K) m [ictx; ikctx; octx; okctx] m' /\
             s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s` in
  list_mk_forall(vs,mk_imp(a,
    list_mk_comb(ensc,[el 0 args; p;
                       mk_abs(sv,mk_conj(S2N_DS_DROP_KEPT qb,extra)); c])));;

let S2N_DS_STATE_CTXS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s`,
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_DERIVE_SECRET_HKDF_GCC13_O2 = prove
 (S2N_DERIVE_SECRET_HKDF_GCC13_O2_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ath ->
    let eth = MATCH_MP
      (SPEC_ALL S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) ath in
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (rand(rator(concl eth))) THEN REWRITE_TAC[eth]) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  MAP_EVERY ASM_CASES_TAC
   [`label:int64 = word 0`; `context:int64 = word 0`; `out:int64 = word 0`;
    `st:int64 = word 0`; `secret:int64 = word 0`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_DS_STATE_CTXS]);;

let S2N_DS_HMAC_NEW_TH =
  S2N_DS_REBASE2 1008 64
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
       S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2));;

let S2N_DS_HKDF_TH =
  S2N_DS_REBASE 1072
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2] S2N_DERIVE_SECRET_HKDF_GCC13_O2));;

let S2N_DS_HMAC_FREE_TH =
  S2N_DS_REBASE2 976 96
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]
       (REWRITE_RULE[s2n_tls13_keys_hstate_gcc13_O2;
                     s2n_tls13_keys_distinct_gcc13_O2; PAIRWISE; ALL]
         S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2)));;

let S2N_DS_RUN_TAC =
  let ex = S2N_DERIVE_SECRET_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let st = `word_add stackpointer (word 1152):int64` in
  let rd k = mk_comb(S2N_DS_BYTES64_COMP `stackpointer:int64` k,
                     `s:armstate`) in
  let aws = [`sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let memset_tac k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    S2N_CALL_TAC "memset" ex [`read X0 s`; `432`; `read X30 s`] (k + 4)
  and hn_tac k =
    S2N_DS_GWINDOW_TAC 1008 64 1584 THEN S2N_DS_ABOVE2_TAC 1008 64 1584 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_DS_HMAC_NEW_TH)
     ([st; `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `nwf:int64`] @ aws) k THEN
    S2N_DS_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 1008)) (word sk)`
    THEN S2N_DS_EXPAND_TAC THEN S2N_DS_MERGE_TAC
  and ds_tac k =
    S2N_DS_WREG_TAC `read W0` `word_zx(x0:int64):int32` THEN
    S2N_SUBROUTINE_SIM_TAC
     (lth,ex,S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`word_zx(x0:int64):int32`; `word_add stackpointer (word 1151):int64`;
      `pc:num`; `read X30 s`; `word_add stackpointer (word 1072):int64`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
  and hkdf_tac k =
    W(fun g -> RULE_ASSUM_TAC
                 (REWRITE_RULE(WORD_ZX_ZX_32_64::S2N_DS_HLTHS g))) THEN
    W(fun g -> MAP_EVERY ASSUME_TAC
                 (S2N_DS_VAL0::(try [last(S2N_DS_HLTHS g)]
                                with Failure _ -> []))) THEN
    S2N_DS_SUBSTACK_TAC 1584 1072 THEN
    S2N_DS_WREG_TAC `read W1` `word_zx(x0:int64):int32` THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_DS_HKDF_TH)
     ([st; `word_zx(x0:int64):int32`; `secret:int64`; `label:int64`;
       `context:int64`; `out:int64`; `sdata:int64`; `ssize:int32`;
       `sb:byte list`; `ldata:int64`; `lsize:int32`; `lb:byte list`;
       `cdata:int64`; `csize:int32`; `cb:byte list`; `odata:int64`;
       `read (memory :> bytes32(word_add out (word 8))) s`; `fips:byte`;
       `c0:int64`; `c1:int64`; `c2:int64`; `c3:int64`; `mds:num->int64`;
       `H:num->byte list->byte list`; `HL:num->num`;
       `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `dif:int64`; `mdf:int64`;
       `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
       `mmf:int64`; `msf:int64`] @ aws) k THEN
    S2N_DS_DROP_TAC `word_sub (stackpointer:int64) (word sk),sk + 1072` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = concl S2N_DS_VAL0 ||
      concl th = `val(word hl:int32) = hl`)))
    THEN REPEAT S2N_DS_COND_TAC THEN S2N_DS_EXPAND_TAC THEN S2N_DS_MERGE_TAC
  and hf_tac k =
    S2N_DS_GWINDOW_TAC 976 96 1584 THEN S2N_DS_ABOVE2_TAC 976 96 1584 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_DS_HMAC_FREE_TH)
     ([st] @ map rd [1168; 1224; 1280; 1336] @
      map rd [1200; 1256; 1312; 1368] @
      [`read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `fcf:int64`] @ aws) k THEN
    S2N_DS_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 976)) (word sk)`
  in
  S2N_RUN_TAC (ex,
   [layout "plt_memset", memset_tac;
    layout "s2n_hmac_new", hn_tac;
    layout "s2n_hmac_digest_size_fn", ds_tac;
    layout "s2n_hkdf_expand_label", hkdf_tac;
    layout "s2n_hmac_free", hf_tac]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1584):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_DS_STACK_TAC 1584 1072 THEN
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [`stackpointer:int64`; `1584`; mk_small_numeral k]
        S2N_DS_NONZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                      DISCH_TAC]) [1151; 1152] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
    GHOST_INTRO_TAC `x0:int64` `read X0` THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `alg:int32` `x0:int64` in
  MAP_EVERY X_GEN_TAC
   [`alg:int32`; `secret:int64`; `label:int64`; `context:int64`;
    `out:int64`; `sdata:int64`; `ssize:int32`; `sb:byte list`;
    `ldata:int64`; `lsize:int32`; `lb:byte list`; `cdata:int64`;
    `csize:int32`; `cb:byte list`; `odata:int64`; `osize:int32`;
    `olen:num`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1584 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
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
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      (Const("memset_contract",_),_) ->
        LABEL_TAC "memset" (MATCH_MP S2N_DS_MEMSET_ZERO th)
    | _ -> NO_TAC) THEN
  (* An algorithm above 8: the error of s2n_hkdf_expand_label *)
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THENL
   [prep THEN S2N_DS_RUN_TAC THEN S2N_DS_END_TAC; ALL_TAC] THEN
  (* The length hl of the digests *)
  SUBGOAL_THEN `val(alg:int32) <= 6` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(8 < val(alg:int32))`; `~(val(alg:int32) = 7)`;
                           `~(val(alg:int32) = 8)`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_DS_SIZES) THEN
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && can (find_term ((=) `HL:num->num`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && can (find_term ((=) `olen:num`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  prep THEN S2N_DS_ODATA_TAC THEN S2N_DS_RUN_TAC THEN S2N_DS_END_TAC);;
