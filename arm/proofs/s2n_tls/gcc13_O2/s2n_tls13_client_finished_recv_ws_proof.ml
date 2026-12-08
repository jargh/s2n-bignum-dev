(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_client_finished_recv_ws_spec.ml, that   *)
(* of s2n_tls13_client_finished_recv_proof.ml with the two new facts of the  *)
(* postcondition carried (as in s2n_tls13_server_finished_send_ws_proof.ml): *)
(* split on the protocol version, on the received length n being 0, on the   *)
(* data of the stuffer being NULL and on the PRF (4 or 5, substituted); the  *)
(* comparison of s2n_tls13_mac_verify is split on n being the digest length, *)
(* and then the received bytes are named before the call. The call of        *)
(* s2n_tls13_calculate_finished_mac uses a corollary (TFM) of the theorem of *)
(* s2n_tls13_calculate_finished_mac_ws_spec.ml whose success disjunct has    *)
(* the state of the hash workspace as memory facts after the expansion; the  *)
(* flags byte of the stuffer, set by s2n_stuffer_raw_read, is carried too.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_client_finished_recv_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_calculate_finished_mac_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_client_finished_recv"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (as in s2n_hmac_new_proof.ml).          *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_TCFRW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TCFRW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_TCFRW_CONTAINED_TAC");;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TCFRW_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TCFRW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TCFRW_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_TCFRW_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TCFRW_FLIP (MATCH_MP S2N_TCFRW_SUBREGION
                         (CONJ (S2N_TCFRW_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TCFRW_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TCFRW_STACK_BOUND = prove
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

let S2N_TCFRW_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TCFRW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TCFRW_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL; the cases of a conditional assumption (a callee's postcondition).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_TCFRW_COND_TAC =
  let has_state t =
    can (find_term (fun u -> is_var u && type_of u = `:armstate`)) t in
  let subst_case c =
    let eqs = filter (fun t -> is_eq t && is_var(lhand t) &&
                               not(free_in (lhand t) (rand t)))
                     (conjuncts c) in
    if eqs = [] then ALL_TAC else
    FIRST_X_ASSUM(fun cth ->
      if concl cth = c then STRIP_ASSUME_TAC cth else NO_TAC) THEN
    MAP_EVERY (fun e ->
      TRY(FIRST_X_ASSUM(fun eth ->
        if concl eth = e then SUBST_ALL_TAC eth else NO_TAC))) eqs in
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Comb(Const("COND",_),c),_),_) when has_state(concl th) ->
        ASM_CASES_TAC c THEN
        FIRST_ASSUM(fun cth ->
          if concl cth = c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th) THEN subst_case c
          else if concl cth = mk_neg c then
            STRIP_ASSUME_TAC(REWRITE_RULE[cth] th)
          else NO_TAC)
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement (the callback): its window          *)
(* (word_sub (word_add stackpointer (word j)) (word sk),sk + l) (NORM), and  *)
(* the facts about the window (GWINDOW_TAC) and about the frame of the       *)
(* caller above it (ABOVE2_TAC), as in s2n_custom_hkdf_extract_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TCFRW_GWINDOW = prove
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

let S2N_TCFRW_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TCFRW_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TCFRW_FLIP (MATCH_MP th (S2N_TCFRW_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TCFRW_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TCFRW_STACK_ABOVE) THEN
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
(* The fact read wr s = v for a 32-bit register (WREG); the state of a       *)
(* postcondition; a 64-bit read of the frame; the removal of the facts       *)
(* about a callee's window after its call (DROP).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TCFRW_POST_STATE w =
  match find_terms (fun t -> match t with
            Var(n,ty) -> ty = `:armstate` | _ -> false) w with
    [] -> failwith "S2N_TCFRW_POST_STATE" | s::_ -> s;;

let S2N_TCFRW_BYTES64_COMP b k =
  mk_comb(`read:(armstate,int64)component->armstate->int64`,
    mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int64)component->
                         (armstate,int64)component`,`memory`),
            mk_comb(`bytes64:int64->(int64->byte,int64)component`,
              mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
                      mk_comb(`word:num->int64`,mk_small_numeral k)))));;

(* Remove the facts about a callee's stack window after its call (stores     *)
(* check each memory fact against every fact of disjointness)                *)

let S2N_TCFRW_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

(* ------------------------------------------------------------------------- *)
(* Frame subsumption for frames whose leaves have a length bounded by an     *)
(* assumption (as in s2n_tls13_key_schedule_get_keying_material_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_LEAF2_TAC =
  let cont_tac =
    S2N_TCFRW_CONTAINED_TAC ORELSE
    W(fun (asl,w) ->
      match w with
        Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
             Comb(Comb(Const(",",_),b),n)) when a = b ->
          MATCH_MP_TAC CONTAINED_VAL_SUB THEN
          REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
          (FIRST_ASSUM ACCEPT_TAC ORELSE
           FIRST_ASSUM(fun th ->
             if concl th = mk_neg(mk_binop `(<):num->num->bool` n m)
             then MP_TAC th THEN ARITH_TAC else NO_TAC))
      | _ -> NO_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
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

let S2N_TCFRW_SUBSUMED2_TAC =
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
      | _ -> S2N_TCFRW_LEAF2_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* ------------------------------------------------------------------------- *)
(* Calls below the frame (REBASE2), memset with 0 (as in                     *)
(* s2n_tls13_compute_finished_key_proof.ml), two facts about the same        *)
(* memory merged (MERGE).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_TCFRW_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_TCFRW_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_TCFRW_MEMSET_ZERO = prove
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
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_TCFRW_ZERO_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_0]) THEN ASM_REWRITE_TAC[]);;

let S2N_TCFRW_MERGE_TAC =
  let is_read_fact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),_),Var(_,_)) -> true | _ -> false) in
  let rec tac (asl,w) =
    let eqs = mapfilter (fun (_,th) ->
      if is_read_fact(concl th) then th else fail()) asl in
    let rec find_pair l =
      match l with
        [] -> failwith "S2N_TCFRW_MERGE_TAC"
      | th::rest ->
          let l1,v1 = dest_eq(concl th) in
          try let th2 = find (fun th2 -> lhand(concl th2) = l1 &&
                                         not(rand(concl th2) = v1)) rest in
              let v2 = rand(concl th2) in
              if is_var v1 then TRANS (SYM th) th2
              else if is_var v2 then TRANS (SYM th2) th
              else failwith "S2N_TCFRW_MERGE_TAC"
          with Failure _ -> find_pair rest in
    (try let eth = find_pair eqs in SUBST_ALL_TAC eth THEN tac
     with Failure _ -> ALL_TAC) (asl,w) in
  tac;;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, the stack facts flipped, values of components, the       *)
(* frame at the end (as in s2n_tls13_key_schedule_set_key_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_TCFRW_ZX_CONV =
  SIMP_CONV[S2N_TCFRW_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_TCFRW_ZX_NORM_TAC =
  let is_zz t = match t with
      Comb(Const("word_zx",_),Comb(Const("word_zx",_),_)) -> true
    | _ -> false in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && can (find_term is_zz) (rand(concl th))
    then CONV_RULE(RAND_CONV S2N_TCFRW_ZX_CONV) th else th);;

let S2N_TCFRW_ZX8V = prove
 (`!k:byte. val(word_zx k:int32) = val k`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_TCFRW_FLIP_STACK_TAC =
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b)
          when is_stack b && not(is_stack a) ->
          ASSUME_TAC(S2N_TCFRW_FLIP th)
      | _ -> ALL_TAC) ths);;

let S2N_TCFRW_VAL_TAC p =
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_TCFRW_VALUE asl c s =
  let l = mk_comb(c,s) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                      asl)));;

let S2N_TCFRW_FRAME2_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TCFRW_SUBSUMED2_TAC;;

(* ------------------------------------------------------------------------- *)
(* The specialisation of a theorem to values of some of its variables, with  *)
(* the arithmetic on numerals and the tables of digest lengths and hash      *)
(* algorithms reduced (for the PRF 4 or 5 and its digest length 32 or 48).   *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_RED_CONV =
  DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
  REWRITE_CONV[s2n_hmac_digest_sizes_gcc13_O2; s2n_hash_digest_sizes_gcc13_O2;
               s2n_hmac_hash_algs_gcc13_O2] THENC
  DEPTH_CONV EL_CONV THENC
  DEPTH_CONV(NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC NUM_ADD_CONV ORELSEC
             NUM_EQ_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_LT_CONV) THENC
  DEPTH_CONV WORD_RED_CONV THENC
  REWRITE_CONV[];;

let S2N_TCFRW_SPEC_TH subs th =
  let vs = fst(strip_forall(concl th)) in
  let find_var n = find (fun v -> fst(dest_var v) = n) vs in
  let ilist = map (fun (t,n) -> (t,find_var n)) subs in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) ilist)) vs in
  GENL rest (REWRITE_RULE[WORD_ADD_0]
              (CONV_RULE S2N_TCFRW_RED_CONV (INST ilist (SPEC_ALL th))));;

let S2N_TCFRW_AT496 th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = `word_add stackpointer (word 496):int64` in
  GENL vs (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_ADD_SUBTRACT_WORD_CONV)
            (INST [sp',spv] (SPEC_ALL th)));;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_tls13_calculate_finished_mac_ws_spec.ml with the state *)
(* of its hash state in the disjunct of the success (TFM): the implication   *)
(* of the statement (the result 0 gives the state) inside the memory of AWS- *)
(* LC would be dropped by the next step, so the outcomes are merged: the     *)
(* success with the state, or the failure with the contexts.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_TFM_STMT =
  let vs,body =
    strip_forall
     S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let ante,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let q = el 2 args in
  let sv,qb = dest_abs q in
  let pcf,rest = dest_conj qb in
  let ex,cnd = dest_conj rest in
  let mv,eb = dest_exists ex in
  let es = conjuncts eb in
  let imp = find is_imp es in
  let es' = filter (fun e -> not(e = imp)) es in
  let sfact = rand imp in
  let cc,(err,succ) = dest_cond cnd in
  let d1,d2 = dest_disj succ in
  let mk_ex l = mk_exists(mv,list_mk_conj l) in
  let okc = mk_disj(mk_conj(d1,mk_ex(es' @ [sfact])),mk_conj(d2,mk_ex es')) in
  let q' = mk_abs(sv,mk_conj(pcf,
             mk_cond(cc,mk_conj(err,mk_ex es'),okc))) in
  list_mk_forall(vs,mk_imp(ante,
    list_mk_comb(ensc,[el 0 args; el 1 args; q'; el 3 args])));;

let S2N_TCFRW_TFM = prove
 (S2N_TCFRW_TFM_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL
   S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* The callees for the PRF pv (4 or 5) with the digest length hl             *)

let S2N_TCFRW_KFC_TH pv =
  S2N_TCFRW_SPEC_TH [mk_comb(`word:num->int32`,mk_small_numeral pv),"prf"]
   (S2N_TCFRW_REBASE2 384 112
      S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TCFRW_CHS_TH pv =
  S2N_TCFRW_SPEC_TH [mk_comb(`word:num->int32`,mk_small_numeral pv),"alg"]
   (S2N_TCFRW_REBASE2 400 96
      S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TCFRW_BI_TH =
  S2N_TCFRW_AT496 S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TCFRW_TFM_TH pv hl =
  S2N_TCFRW_SPEC_TH
   [mk_comb(`word:num->int32`,mk_small_numeral pv),"alg";
    mk_small_numeral pv,"halg";
    mk_comb(`word:num->byte`,mk_small_numeral hl),"kz";
    mk_comb(`word:num->int32`,mk_small_numeral hl),"fsize";
    mk_comb(`word:num->int32`,mk_small_numeral hl),"vsize"]
   (S2N_TCFRW_REBASE 496 S2N_TCFRW_TFM);;

let S2N_TCFRW_MV_TH hl =
  S2N_TCFRW_SPEC_TH [mk_comb(`word:num->byte`,mk_small_numeral hl),"kz"]
   (S2N_TCFRW_AT496 S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TCFRW_RR_TH =
  S2N_TCFRW_AT496 S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TCFRW_KF_TH =
  REWRITE_RULE[WORD_ADD_0] (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (S2N_TCFRW_REBASE2 384 112
      S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC: the contexts of the keys are new, so they are not  *)
(* tctx, and the frames of the calls compose (CHAIN); the predicates of the  *)
(* hash states and of the HMAC state for another state of AWS-LC.            *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_NEW_NEQ = prove
 (`!(mdr:num->int64->num->byte list->bool) m c0 c1 c2 c3 t.
     s2n_tls13_keys_new_gcc13_O2 mdr m [c0;c1;c2;c3] /\ mdr m t 0 [] /\
     ~(t = word 0)
     ==> ~(t = c0) /\ ~(t = c1) /\ ~(t = c2) /\ ~(t = c3)`,
  REWRITE_TAC[s2n_tls13_keys_new_gcc13_O2; ALL] THEN MESON_TAC[]);;

let S2N_TCFRW_CHAIN = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 m2 m3 m4
    c0 c1 c2 c3 t.
     evp_md_ctx_frame mdr ko m (word 0) m1 /\
     s2n_tls13_keys_new_gcc13_O2 mdr m [c0;c1;c2;c3] /\
     evp_md_ctx_frame mdr ko m1 t m2 /\
     s2n_hmac_frame mdr ko m2 [t;c0;c1;c2;c3] m3 /\
     s2n_hmac_frame mdr ko m3 [c0;c1;c2;c3] m4
     ==> (!q a bs. ~(q = word 0) /\ ~(q = t) /\ mdr m q a bs
                   ==> mdr m4 q a bs) /\
         ko m4 = ko m`,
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

let S2N_TCFRW_TCTX = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m3 m4
    c0 c1 c2 c3 t.
     s2n_tls13_keys_new_gcc13_O2 mdr m [c0;c1;c2;c3] /\ mdr m t 0 [] /\
     ~(t = word 0) /\ mdr m3 t 0 [] /\
     s2n_hmac_frame mdr ko m3 [c0;c1;c2;c3] m4
     ==> mdr m4 t 0 []`,
  REWRITE_TAC[s2n_tls13_keys_new_gcc13_O2; s2n_hmac_frame; ALL; MEM] THEN
  MESON_TAC[]);;

let S2N_TCFRW_HCOND_MONO = prove
 (`!(mdr:num->int64->num->byte list->bool) (mds:num->int64) m m' ctx alg
    ready bs.
     (if ready
      then mdr m ctx alg bs /\ ~(mds alg = word 0) /\ mdr m ctx 0 []
      else mdr m ctx 0 []) /\
     (!a b. mdr m ctx a b ==> mdr m' ctx a b)
     ==> (if ready
          then mdr m' ctx alg bs /\ ~(mds alg = word 0) /\ mdr m' ctx 0 []
          else mdr m' ctx 0 [])`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN MESON_TAC[]);;

let S2N_TCFRW_EVP_OTHER = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m p m' q.
     evp_md_ctx_frame mdr ko m p m' /\ ~(q = p)
     ==> !a b. mdr m q a b ==> mdr m' q a b`,
  REWRITE_TAC[evp_md_ctx_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* State predicates (of the precondition and of the postconditions of the    *)
(* calls) expanded into their facts, which the steps keep (EXPAND).          *)
(* ------------------------------------------------------------------------- *)

(* Addresses normalised (three passes for the nested offsets of the keys)    *)

let S2N_TCFRW_ADDR_CONV =
  let c = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV in
  c THENC c THENC c;;

let S2N_TCFRW_EXPAND_TAC =
  let defs = [s2n_tls13_keys_hstate_gcc13_O2; s2n_tls13_keys_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] in
  let names = ["s2n_tls13_keys_hstate_gcc13_O2"; "s2n_tls13_keys_gcc13_O2";
               "s2n_hmac_ctxs_gcc13_O2"; "s2n_hash_state_gcc13_O2"] in
  REPEAT(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const(n,_),_) when mem n names ->
        MAP_EVERY ASSUME_TAC
         (CONJUNCTS(CONV_RULE(S2N_TCFRW_ADDR_CONV THENC S2N_TCFRW_RED_CONV)
                     (REWRITE_RULE (LENGTH :: defs) th)))
    | _ -> NO_TAC));;

(* A state predicate at the current state, from the facts                    *)

let S2N_TCFRW_ASSEMBLE_TAC t =
  W(fun (asl,w) ->
    let s = rand w in
    let t' = mk_comb(t,s) in
    SUBGOAL_THEN t' ASSUME_TAC THENL
     [REWRITE_TAC[s2n_tls13_keys_hstate_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
                  s2n_hash_state_gcc13_O2] THEN
      CONV_TAC S2N_TCFRW_ADDR_CONV THEN
      CONV_TAC S2N_TCFRW_RED_CONV THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN NO_TAC;
      ALL_TAC]);;

(* The value of the memory of AWS-LC at the current state                    *)

let S2N_TCFRW_KA asl s =
  S2N_TCFRW_VALUE asl `read (memory :> bytes(ka:int64,kl))` s;;

(* The frames of the calls among the assumptions: the evp_md_ctx_frame with  *)
(* the excepted pointer p, the s2n_hmac_frame with n pointers                *)

let S2N_TCFRW_EVP_FRAME asl p =
  snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("evp_md_ctx_frame",_),[_;_;_;q;_]) -> q = p
    | _ -> false) asl);;

let S2N_TCFRW_HMAC_FRAME asl n =
  snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("s2n_hmac_frame",_),[_;_;_;l;_]) -> length(dest_list l) = n
    | _ -> false) asl);;

(* After s2n_tls13_keys_from_conn: its new contexts are not tctx             *)

let S2N_TCFRW_NEQ_TAC =
  W(fun (asl,w) ->
    try let kn = snd(find (fun (_,th) -> match strip_comb(concl th) with
            (Const("s2n_tls13_keys_new_gcc13_O2",_),_) -> true
          | _ -> false) asl) in
        let tm = snd(find (fun (_,th) -> concl th =
          `(mdr:num->int64->num->byte list->bool) m tctx 0 []`) asl)
        and tz = snd(find (fun (_,th) ->
          concl th = `~(tctx:int64 = word 0)`) asl) in
        STRIP_ASSUME_TAC(MATCH_MP S2N_TCFRW_NEW_NEQ (CONJ kn (CONJ tm tz)))
    with Failure _ -> ALL_TAC);;

(* Before s2n_handshake_copy_hash_state: the relations of fctx and tctx in   *)
(* the memory of AWS-LC after the keys (from the frame of                    *)
(* s2n_tls13_keys_from_conn), and the hash state of the PRF pv               *)

let S2N_TCFRW_CHS_PRE_TAC pv =
  W(fun (asl,w) ->
    let s = rand w in
    let m1 = S2N_TCFRW_KA asl s in
    let e1 = S2N_TCFRW_EVP_FRAME asl `word 0:int64` in
    let tr q = MATCH_MP S2N_TCFRW_EVP_OTHER
                (CONJ e1 (snd(find (fun (_,th) ->
                   concl th = mk_neg(mk_eq(q,`word 0:int64`))) asl))) in
    let trf = tr `fctx:int64` and trt = tr `tctx:int64` in
    let hc = snd(find (fun (_,th) -> is_cond(concl th) &&
                   free_in `fctx:int64` (concl th)) asl) in
    let hc' = MATCH_MP S2N_TCFRW_HCOND_MONO (CONJ hc trf) in
    let tm = snd(find (fun (_,th) -> concl th =
               `(mdr:num->int64->num->byte list->bool) m tctx 0 []`) asl) in
    ASSUME_TAC hc' THEN ASSUME_TAC(MATCH_MP trt tm) THEN
    S2N_TCFRW_ASSEMBLE_TAC
     (list_mk_comb(`s2n_hash_state_gcc13_O2`,
       [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
        m1; mk_comb(mk_comb(`word_add:int64->int64->int64`,`hs:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(56*(pv-1))));
        `fctx:int64`; mk_small_numeral pv; `ready:bool`; `bs:byte list`])));;

(* After it: the relations of the contexts of the keys in the new memory of  *)
(* AWS-LC (they are not tctx)                                                *)

let S2N_TCFRW_CHS_POST_TAC =
  W(fun (asl,w) ->
    try let e2 = S2N_TCFRW_EVP_FRAME asl `tctx:int64` in
        let _,args = strip_comb(concl e2) in
        let m1 = el 2 args in
        let facts = mapfilter (fun (_,th) ->
          match strip_comb(concl th) with
            (Var("mdr",_),[m;q;_;_]) when m = m1 && not(q = `tctx:int64`) ->
              let ne = snd(find (fun (_,t) ->
                concl t = mk_neg(mk_eq(`tctx:int64`,q))) asl) in
              MATCH_MP (MATCH_MP S2N_TCFRW_EVP_OTHER
                         (CONJ e2 (GSYM ne))) th
          | _ -> fail()) asl in
        MAP_EVERY ASSUME_TAC facts
    with Failure _ -> ALL_TAC);;

(* Before s2n_tls13_calculate_finished_mac: the HMAC state of the keys and   *)
(* the hash state of the hash_workspace at the current state                 *)

let S2N_TCFRW_TFM_PRE_TAC pv =
  W(fun (asl,w) ->
    let s = rand w in
    let m2 = S2N_TCFRW_KA asl s in
    let rd n = S2N_TCFRW_VALUE asl
                 (S2N_TCFRW_BYTES64_COMP `stackpointer:int64` n) s in
    S2N_TCFRW_ASSEMBLE_TAC
     (list_mk_comb(`s2n_hmac_ctxs_gcc13_O2`,
       [`pc:num`; `mdr:num->int64->num->byte list->bool`; m2;
        `word_add stackpointer (word 848):int64`] @
       map rd [896; 952; 1008; 1064])) THEN
    S2N_TCFRW_ASSEMBLE_TAC
     (list_mk_comb(`s2n_hash_state_gcc13_O2`,
       [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
        m2; `word_add hs (word 440):int64`; `tctx:int64`;
        mk_small_numeral pv; `ready:bool`; `bs:byte list`])));;

(* Before s2n_tls13_keys_free: the hash states of the keys                   *)

let S2N_TCFRW_KF_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let mcur = S2N_TCFRW_KA asl s in
    let rd n = S2N_TCFRW_VALUE asl
                 (S2N_TCFRW_BYTES64_COMP `stackpointer:int64` n) s in
    MAP_EVERY (fun (n,c) ->
      S2N_TCFRW_ASSEMBLE_TAC
       (list_mk_comb(`s2n_tls13_keys_hstate_gcc13_O2`,
         [`pc:num`; `mdr:num->int64->num->byte list->bool`; mcur;
          mk_comb(mk_comb(`word_add:int64->int64->int64`,
                          `stackpointer:int64`),
                  mk_comb(`word:num->int64`,mk_small_numeral n));
          rd n; rd c])))
     [864,896; 920,952; 976,1008; 1032,1064]);;

(* ------------------------------------------------------------------------- *)
(* The run of a path for the PRF pv with the digest length hl, with the      *)
(* calls. The frame of the function is at stackpointer + 496: the blob of    *)
(* the received verify_data at 568, the blob of the finished key at 592, the *)
(* blob of the expected verify_data at 616 over the buffer at 640, the keys  *)
(* at 688. n is the length of the received verify_data.                      *)
(* ------------------------------------------------------------------------- *)

(* The length n of the received verify_data: the bytes left modulo 256       *)

let S2N_TCFRW_N_MOD = prove
 (`!wc rc:int32.
     val rc <= val wc
     ==> val(word_and (word_sub wc rc) (word 255)) =
         (val wc - val rc) MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word 255:int32 = word(2 EXP 8 - 1)` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_TCFRW_N_ARITH = prove
 (`!nv w r. nv = (w - r) MOD 256 /\ r <= w /\ ~(nv = 0)
            ==> nv < 256 /\ nv <= w - r /\ 0 < w - r /\ ~(w < r + nv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nv <= w - r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_CASES_TAC `w - r = 0` THENL
     [UNDISCH_TAC `~(nv = 0)` THEN ASM_REWRITE_TAC[MOD_0]; ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

(* The facts about n on the paths with n not 0, and the received bytes not   *)
(* at NULL: the regions of n bytes and (for n = hl) of hl bytes at the read  *)
(* cursor apart from the rest; the facts with the subtraction removed        *)

let S2N_TCFRW_NFACTS_TAC hl =
  let r = `word_add bdata (word(val(rc:int32))):int64`
  and len = `val(wc:int32) - val(rc:int32)` in
  let c = mk_eq(`val(n:int32)`,mk_small_numeral hl) in
  MP_TAC(SPECL [`wc:int32`; `rc:int32`] S2N_TCFRW_N_MOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`val(n:int32)`; `val(wc:int32)`; `val(rc:int32)`]
           S2N_TCFRW_N_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; STRIP_TAC] THEN
  ASSUM_LIST(fun ths ->
    let le = find (fun t -> concl t =
               mk_binop `(<=):num->num->bool` `val(n:int32)` len) ths in
    let le_hl = REWRITE_RULE[ASSUME c] le in
    let ns = filter (fun th -> match concl th with
        Comb(Comb(Const("nonoverlapping",_),Comb(Comb(Const(",",_),a),l)),_)
          -> a = r && l = len
      | _ -> false) ths in
    MAP_EVERY (fun th ->
      let t1 = MATCH_MP S2N_TCFRW_SUBREGION (CONJ th le) in
      let t2 = DISCH c (MATCH_MP S2N_TCFRW_SUBREGION (CONJ th le_hl)) in
      ASSUME_TAC t1 THEN ASSUME_TAC(S2N_TCFRW_FLIP t1) THEN ASSUME_TAC t2)
     ns) THEN
  MP_TAC(SPECL [r; len; `0`] S2N_TCFRW_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC]
  THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) len)) (concl th))));;

(* At s2n_tls13_mac_verify for n = hl: the facts about the hl received bytes *)

let S2N_TCFRW_HL_FACTS_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),c),_) when
        (match c with
           Comb(Comb(Const("=",_),Comb(Const("val",_),Var("n",_))),_) -> true
         | _ -> false) ->
        FIRST_ASSUM(fun cth -> if concl cth = c then
          (let t = MP th cth in ASSUME_TAC t THEN ASSUME_TAC(S2N_TCFRW_FLIP t))
          else NO_TAC)
    | _ -> NO_TAC));;

let S2N_TCFRW_THS =
  map (fun (pv,hl) ->
         pv,(S2N_TCFRW_KFC_TH pv,S2N_TCFRW_CHS_TH pv,S2N_TCFRW_TFM_TH pv hl,
             S2N_TCFRW_MV_TH hl))
      [4,32; 5,48];;

(* The received bytes named lw, for the comparison of s2n_tls13_mac_verify   *)
(* when n is hl                                                              *)

let S2N_TCFRW_MV_ARGS_TAC hl k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let hlt = mk_small_numeral hl in
    let rb = list_mk_comb(`read:(armstate,byte list)component->armstate->
                                byte list`,
               [mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,byte list)component->
                         (armstate,byte list)component`,`memory`),
                  mk_comb(`bytelist:int64#num->(int64->byte,byte list)
                                    component`,
                     mk_pair(`word_add bdata (word(val(rc:int32))):int64`,
                             hlt))); s]) in
    ABBREV_TAC(mk_eq(`lw:byte list`,rb)));;

let S2N_TCFRW_RUN_TAC pv hl =
  let ex = S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let pvt = mk_comb(`word:num->int32`,mk_small_numeral pv)
  and hlt = mk_comb(`word:num->int32`,mk_small_numeral hl) in
  let keys = `word_add stackpointer (word 688):int64`
  and wire = `word_add stackpointer (word 568):int64`
  and fkb = `word_add stackpointer (word 592):int64`
  and fvb = `word_add stackpointer (word 616):int64`
  and buf = `word_add stackpointer (word 640):int64`
  and copy = `word_add hs (word 440):int64`
  and rdata = `word_add bdata (word(val(rc:int32))):int64` in
  let aws = [`sk:num`; `ka:int64`; `kl:num`;
             `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
             `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let kfc_th,chs_th,tfm_th,mv_th = assoc pv S2N_TCFRW_THS in
  let memset_tac k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    S2N_CALL_TAC "memset" ex [`read X0 s`; `592`; `read X30 s`] (k + 4)
  and rr_tac k =
    S2N_TCFRW_WREG_TAC `read W1` `n:int32` THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TCFRW_RR_TH)
     [`word_add conn (word s2n_connection__handshake__io):int64`;
      `n:int32`; `bdata:int64`; `rc:int32`; `wc:int32`; `fl:byte`;
      `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    REPEAT S2N_TCFRW_COND_TAC
  and kfc_tac k =
    S2N_TCFRW_GWINDOW_TAC 384 112 1280 THEN
    S2N_TCFRW_ABOVE2_TAC 384 112 1280 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,kfc_th)
     ([keys; `conn:int64`; `sec:int64`; `cs:int64`;
       `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `nwf:int64`] @ aws) k THEN
    S2N_TCFRW_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 384)) (word sk)` THEN
    REPEAT S2N_TCFRW_COND_TAC THEN S2N_TCFRW_EXPAND_TAC THEN
    S2N_TCFRW_MERGE_TAC THEN S2N_TCFRW_NEQ_TAC
  and chs_tac k =
    S2N_TCFRW_WREG_TAC `read W1` pvt THEN
    S2N_TCFRW_CHS_PRE_TAC pv THEN
    S2N_TCFRW_GWINDOW_TAC 400 96 1280 THEN
    S2N_TCFRW_ABOVE2_TAC 400 96 1280 THEN
    S2N_SUBROUTINE_SIM_TAC (lth,ex,chs_th)
     ([`conn:int64`; copy; `hs:int64`; `fctx:int64`; `ready:bool`;
       `bs:byte list`; `tctx:int64`; `mds:num->int64`;
       `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
       `stackpointer:int64`; `tga:int64`; `cpf:int64`] @ aws) k THEN
    S2N_TCFRW_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 400)) (word sk)` THEN
    REPEAT S2N_TCFRW_COND_TAC THEN S2N_TCFRW_EXPAND_TAC THEN
    S2N_TCFRW_CHS_POST_TAC
  and bi_tac k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let x0 = S2N_TCFRW_VALUE asl `read X0:armstate->int64` s in
      let sz = if x0 = wire then `n:int32` else hlt in
      S2N_TCFRW_WREG_TAC `read W2` sz THEN
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TCFRW_BI_TH)
       [x0; `read X1 s`; sz; `pc:num`; `read X30 s`;
        `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k THEN
      REPEAT S2N_TCFRW_COND_TAC)
  and tfm_tac k =
    S2N_TCFRW_TFM_PRE_TAC pv THEN
    S2N_TCFRW_STACK_TAC 1280 496 THEN S2N_TCFRW_SUBSTACK_TAC 1280 496 THEN
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let rd n = S2N_TCFRW_VALUE asl
                   (S2N_TCFRW_BYTES64_COMP `stackpointer:int64` n) s in
      S2N_SUBROUTINE_SIM_TAC (lth,ex,tfm_th)
       ([keys; fkb; copy; fvb] @ map rd [896; 952; 1008; 1064] @
        [`word_add conn (word s2n_connection__handshake__client_finished)
          :int64`;
         `fb:byte list`; `tctx:int64`; `ready:bool`; `bs:byte list`; buf;
         `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
         `HL:num->num`; `read (memory :> bytes(ka,kl)) s`; `pc:num`;
         `read X30 s`; `stackpointer:int64`; `tga:int64`; `dif:int64`;
         `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
         `cpf:int64`; `mmf:int64`] @ aws) k) THEN
    S2N_TCFRW_DROP_TAC `word_sub (stackpointer:int64) (word sk),sk + 496`
    THEN REPEAT S2N_TCFRW_COND_TAC THEN S2N_TCFRW_EXPAND_TAC
  and mv_tac k =
    let hlt' = mk_small_numeral hl in
    let c = mk_eq(`val(n:int32)`,hlt') in
    ASM_CASES_TAC c THENL
     [W(fun (asl,w) ->
        let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
        let mac = S2N_TCFRW_VALUE asl
          (mk_comb(`read:(armstate,byte list)component->armstate->
                         byte list`,
             mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                       (int64->byte,byte list)component->
                       (armstate,byte list)component`,`memory`),
               mk_comb(`bytelist:int64#num->(int64->byte,byte list)
                                  component`,mk_pair(buf,hlt'))))) s in
        S2N_TCFRW_HL_FACTS_TAC THEN S2N_TCFRW_MV_ARGS_TAC hl k THEN
        S2N_SUBROUTINE_SIM_TAC (lth,ex,mv_th)
         [keys; fvb; wire; buf; rdata; `n:int32`; mac; `lw:byte list`;
          `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
      S2N_SUBROUTINE_SIM_TAC (lth,ex,mv_th)
       [keys; fvb; wire; buf; rdata; `n:int32`;
        `read (memory :> bytelist(word_add stackpointer (word 640),
                                  val(n:int32))) s`;
        `read (memory :> bytelist(word_add bdata (word(val(rc:int32))),
                                  val(n:int32))) s`;
        `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k] THEN
    REPEAT S2N_TCFRW_COND_TAC
  and kf_tac k =
    S2N_TCFRW_KF_PRE_TAC THEN
    S2N_TCFRW_GWINDOW_TAC 384 112 1280 THEN
    S2N_TCFRW_ABOVE2_TAC 384 112 1280 THEN
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let rd n = S2N_TCFRW_VALUE asl
                   (S2N_TCFRW_BYTES64_COMP `stackpointer:int64` n) s in
      S2N_SUBROUTINE_SIM_TAC (lth,ex,S2N_TCFRW_KF_TH)
       ([keys] @ map rd [864; 920; 976; 1032] @
        map rd [896; 952; 1008; 1064] @
        [`read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
         `stackpointer:int64`; `tga:int64`; `fcf:int64`] @ aws) k) THEN
    S2N_TCFRW_DROP_TAC
      `word_sub (word_add (stackpointer:int64) (word 384)) (word sk)` THEN
    REPEAT S2N_TCFRW_COND_TAC in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_memset", memset_tac;
    layout "s2n_stuffer_raw_read", rr_tac;
    layout "s2n_tls13_keys_from_conn", kfc_tac;
    layout "s2n_handshake_copy_hash_state", chs_tac;
    layout "s2n_blob_init", bi_tac;
    layout "s2n_tls13_calculate_finished_mac", tfm_tac;
    layout "s2n_tls13_mac_verify", mv_tac;
    layout "s2n_tls13_keys_free", kf_tac]);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frames of the calls composed (CHAIN, with the      *)
(* missing ones reflexive), tctx in its initial state on success (TCTX),     *)
(* the verify_data written.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_ZERO_LT_2EXP64 = ARITH_RULE `0 < 2 EXP 64`;;

let S2N_TCFRW_KA_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let v =
      if is_eq c1 && rand c1 = x then lhand c1 else
      S2N_TCFRW_KA asl (S2N_TCFRW_POST_STATE w) in
    try
    let e1 = S2N_TCFRW_EVP_FRAME asl `word 0:int64` in
    let m1 = rand(concl e1) in
    let kn = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_tls13_keys_new_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    let cs = dest_list(rand(concl kn)) in
    let mdrv = `mdr:num->int64->num->byte list->bool` and kov = `ko:num->K`
    and t = `tctx:int64` in
    let e2,m2 =
      try let e = S2N_TCFRW_EVP_FRAME asl t in e,rand(concl e)
      with Failure _ -> ISPECL [mdrv; kov; m1; t] EVP_MD_CTX_FRAME_REFL,m1 in
    let h3,m3 =
      try let h = S2N_TCFRW_HMAC_FRAME asl 5 in h,rand(concl h)
      with Failure _ ->
        ISPECL [mdrv; kov; m2; mk_list(t::cs,`:int64`)] S2N_HMAC_FRAME_REFL,
        m2 in
    let h4 =
      try S2N_TCFRW_HMAC_FRAME asl 4
      with Failure _ ->
        ISPECL [mdrv; kov; m3; mk_list(cs,`:int64`)] S2N_HMAC_FRAME_REFL in
    let chain = MATCH_MP S2N_TCFRW_CHAIN
                  (end_itlist CONJ [e1; kn; e2; h3; h4]) in
    let tc = try
        let t3 = snd(find (fun (_,th) -> concl th =
                   list_mk_comb(mdrv,[m3; t; `0`; `[]:byte list`])) asl) in
        let tm = snd(find (fun (_,th) -> concl th =
                   `(mdr:num->int64->num->byte list->bool) m tctx 0 []`) asl)
        and tz = snd(find (fun (_,th) ->
                   concl th = `~(tctx:int64 = word 0)`) asl) in
        [MATCH_MP S2N_TCFRW_TCTX (end_itlist CONJ [kn; tm; tz; t3; h4])]
      with Failure _ -> [] in
    EXISTS_TAC v THEN
    REWRITE_TAC[s2n_hash_state_gcc13_O2; LENGTH] THEN
    CONV_TAC(S2N_TCFRW_ADDR_CONV THENC S2N_TCFRW_RED_CONV) THEN
    MAP_EVERY MP_TAC (chain::tc) THEN SIMP_TAC[] THEN
    ASM_REWRITE_TAC[tls_finished; S2N_TCFRW_ZERO_LT_2EXP64] THEN
    TRY(MESON_TAC[])
    with Failure _ ->
      EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_TCFRW_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TCFRW_FRAME2_TAC;
         CONV_TAC WORD_RULE;
         S2N_TCFRW_KA_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The setup and the preparation of a path.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_PCREL_TAC =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  let gs = map (fun n -> mk_small_numeral(layout n))
               ["got_tls_get_addr"; "got_memset"] in
  let conv t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k))
        when mem k gs -> REWR_CONV wth t
    | _ -> failwith "S2N_TCFRW_PCREL_TAC" in
  let is_memfact tm =
    is_eq tm &&
    (match lhand tm with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
     | _ -> false) &&
    can (find_term (fun t -> can conv t)) (lhand tm) in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      if is_memfact (concl th)
      then ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV conv)) th)
      else ALL_TAC) ths);;

let S2N_TCFRW_PC_MOD = prove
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

let S2N_TCFRW_PC_NONZERO = prove
 (`!pc k. aligned 4096 (word pc:int64) /\ ~(k MOD 4096 = 0)
          ==> ~(word(pc + k):int64 = word 0) /\
              ~(word_add (word pc) (word k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP S2N_TCFRW_PC_MOD) THEN
  ASM_REWRITE_TAC[MOD_0]);;

let S2N_TCFRW_PREP_TAC =
  S2N_TCFRW_FLIP_STACK_TAC THEN
  ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1280):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `1280`; `word pc:int64`;
                `libs2n_size:num`] S2N_TCFRW_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MAP_EVERY (fun (a,n,k) ->
    MP_TAC(SPECL [a; n; mk_small_numeral k] S2N_TCFRW_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC])
   [`stackpointer:int64`,`1280`,568; `stackpointer:int64`,`1280`,592;
    `stackpointer:int64`,`1280`,616; `stackpointer:int64`,`1280`,640;
    `stackpointer:int64`,`1280`,688;
    `conn:int64`,`s2n_connection_size:num`,1977;
    `conn:int64`,`s2n_connection_size:num`,1872;
    `hs:int64`,`s2n_handshake_hashes_size:num`,168;
    `hs:int64`,`s2n_handshake_hashes_size:num`,224;
    `hs:int64`,`s2n_handshake_hashes_size:num`,440] THEN
  S2N_TCFRW_VAL_TAC `hs:int64` THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `0`]
          S2N_TCFRW_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  REWRITE_TAC[WORD_ADD_0] THEN DISCH_TAC] THEN
  S2N_TCFRW_VAL_TAC `conn:int64` THEN
  MP_TAC(SPECL [`pc:num`; `data_s2n_evp_hash:num`] S2N_TCFRW_PC_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  STRIP_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_TCFRW_EXPAND_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_TCFRW_PCREL_TAC;;

let S2N_TCFRW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `actual:byte`; `sec:int64`; `cs:int64`; `prf:int32`;
    `hs:int64`; `fctx:int64`; `ready:bool`; `bs:byte list`; `tctx:int64`;
    `fb:byte list`; `bdata:int64`; `rc:int32`; `wc:int32`; `fl:byte`;
    `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1280 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `nwf:int64`;
    `fcf:int64`; `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `cpf:int64`; `mmf:int64`; `sk:num`;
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
        LABEL_TAC "memset" (MATCH_MP S2N_TCFRW_MEMSET_ZERO th)
    | _ -> NO_TAC) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

(* A branch on data (the protocol version): the condition of the PC decided  *)
(* by the assumptions                                                        *)

let S2N_TCFRW_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let s = rand w in
    let pct = mk_comb(`read PC:armstate->int64`,s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let asms = map snd (filter (fun (_,t) -> not(concl t = concl th)) asl) in
    let cc = REWRITE_CONV (ths @ asms) THENC
             DEPTH_CONV WORD_RED_CONV THENC REWRITE_CONV[] in
    let th' = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV cc)) THENC
                                  REWRITE_CONV[COND_CLAUSES])) th in
    if is_cond(rand(concl th')) then
      failwith "S2N_TCFRW_BRANCH_TAC: branch not decided"
    else
      UNDISCH_THEN (concl th) (K ALL_TAC) THEN ASSUME_TAC th');;

let S2N_TCFRW_DRIVE_TAC pv hl ths =
  let rec drive n g =
    if n = 0 then failwith "S2N_TCFRW_DRIVE_TAC: too many stops" else
    (S2N_TCFRW_RUN_TAC pv hl THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pc = S2N_TCFRW_VALUE asl `read PC:armstate->int64` s in
       if is_cond pc then S2N_TCFRW_BRANCH_TAC ths THEN drive (n - 1)
       else ALL_TAC)) g in
  drive 4;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TCFRW_PATH_TAC pv hl ths =
  S2N_TCFRW_PREP_TAC THEN S2N_TCFRW_DRIVE_TAC pv hl ths THEN
  S2N_TCFRW_END_TAC;;

(* The branch on the protocol version (TLS 1.3 is 34)                        *)

let S2N_TCFRW_VERSION = prove
 (`!a:byte. val(word_sub (word_zx (word_zx (word_zx a:int32):int64):int32)
                         (word 34)) = 0 <=> a = word 34`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] THEN
  REWRITE_TAC[GSYM VAL_EQ; S2N_TCFRW_ZX8V] THEN
  CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN REWRITE_TAC[]);;

let S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let nths = [WORD_ZX_ZX_32_64; VAL_EQ_0] in
  S2N_TCFRW_SETUP_TAC THEN
  ASM_CASES_TAC `actual:byte = word 34` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `n = word_and (word_sub (wc:int32) (rc:int32)) (word 255)` THEN
    ASM_CASES_TAC `n:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [S2N_TCFRW_PATH_TAC 4 32 nths; ALL_TAC] THEN
    ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [S2N_TCFRW_NFACTS_TAC 32 THEN S2N_TCFRW_PATH_TAC 4 32 nths; ALL_TAC] THEN
    SUBGOAL_THEN `prf:int32 = word 4 \/ prf = word 5` MP_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ] THEN
      CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE S2N_TCFRW_RED_CONV) THEN
    CONV_TAC S2N_TCFRW_RED_CONV THENL
     [S2N_TCFRW_NFACTS_TAC 32 THEN S2N_TCFRW_PATH_TAC 4 32 nths;
      S2N_TCFRW_NFACTS_TAC 48 THEN S2N_TCFRW_PATH_TAC 5 48 nths];
    ASM_REWRITE_TAC[] THEN
    S2N_TCFRW_PATH_TAC 4 32 [S2N_TCFRW_VERSION]]);;
