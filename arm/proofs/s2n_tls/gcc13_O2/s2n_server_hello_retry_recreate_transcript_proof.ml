(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_server_hello_retry_recreate_transcript_spec.ml. The tests of conn and *)
(* hs for NULL are error reports. Otherwise the hash algorithm ha of the PRF *)
(* stays symbolic, with no case split on its values. For ha from 1 to 7 the  *)
(* state of ha is taken from the representation of the hashes                *)
(* (S2N_SHRRT_STATE_OF_ALG) for the copy into the workspace, its digest      *)
(* length is abbreviated to dl (nonzero, at most 64) for the digest into the *)
(* buffer of the frame and the header of the message_hash message, the reset *)
(* is the contract on the representation, and                                *)
(* s2n_conn_update_handshake_hashes gets the representation that the reset   *)
(* leaves. For other ha the copy fails.                                      *)
(*                                                                           *)
(* The representation is carried frozen as a whole: one memory fact of the   *)
(* 496 bytes of the block and its predicate as a pure fact, moved through    *)
(* the frames of the calls on the contexts of the keys. The four hash states *)
(* of the keys are carried frozen in the same way; their contexts are NULL   *)
(* or new at the start (folded into s2n_shrrt_fresh_gcc13_O2 through the     *)
(* call of s2n_tls13_keys_from_conn, whose postcondition the rewriting would *)
(* otherwise split into 32 cases). The change of AWS-LC's region since the   *)
(* start is accumulated after each call into one frame from m on NULL and    *)
(* the contexts of the hashes. The memset of the keys uses the contract of   *)
(* memset for the value 0 (S2N_SHRRT_MEMSET_ZERO), and the zero word of the  *)
(* header is split into its bytes before the stores of its bytes.            *)
(*                                                                           *)
(* The version on the theorems of the callees (CALLEES, at the end) follows  *)
(* from the theorem with the lemmas of the proof files of                    *)
(* s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                         *)
(* s2n_handshake_reset_hash_state for the three contracts.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_hello_retry_recreate_transcript"; "plt_tls_get_addr";
    "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Generic helpers (as in s2n_handshake_hashes_new_proof.ml, with the        *)
(* prefix S2N_SHRRT_).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_SHRRT_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_SHRRT_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_SHRRT_CONTAINED_TAC");;

let S2N_SHRRT_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_SHRRT_CONTAINED_TAC in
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

let S2N_SHRRT_SUBSUMED_TAC =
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
      | _ -> S2N_SHRRT_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_SHRRT_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_SHRRT_SUBSUMED_TAC;;

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_SHRRT_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_SHRRT_STACK_NORM_CONV =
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

let S2N_SHRRT_STACK_BOUND = prove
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

let S2N_SHRRT_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_SHRRT_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_SHRRT_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_SHRRT_PC_COND g then
          (S2N_SHRRT_PC_TAC ths THEN
           (fun g' -> if S2N_SHRRT_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

let S2N_SHRRT_REDUCE_CONV =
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

let S2N_SHRRT_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_SHRRT_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_SHRRT_WFACT_TAC n =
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

let S2N_SHRRT_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_SHRRT_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_SHRRT_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_SHRRT_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_SHRRT_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_SHRRT_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_SHRRT_SIM_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_SHRRT_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* Sub-reads of a range of memory, and hash states carried frozen: the 40    *)
(* bytes of the fields of the state at st as one memory fact, and the        *)
(* state's predicate as the pure fact !s. read (memory :> bytes(st,40)) s =  *)
(* v ==> s2n_hash_state_gcc13_O2 ... s (as in                                *)
(* s2n_conn_update_handshake_hashes_proof.ml).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_SUBREAD = prove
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

let S2N_SHRRT_SUBREADS = prove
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
  MATCH_MP_TAC S2N_SHRRT_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHRRT_STATE_FRAME = prove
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
             `s':armstate`] S2N_SHRRT_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

let S2N_SHRRT_STATE_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p st
    ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     evp_md_ctx_frame mdr ko m p m' /\ ~(ctx = p)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_MESON_TAC[EVP_MD_CTX_FRAME_OTHER]);;

let S2N_SHRRT_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s0.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s`,
  MESON_TAC[S2N_SHRRT_STATE_FRAME]);;

let S2N_SHRRT_STATE_LIVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s
     ==> ~(ctx = word 0) /\ mdr m ctx 0 []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

let s2n_shrrt_state_args tm =
  match strip_comb tm with
    (Const("s2n_hash_state_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_shrrt_state_args";;

let s2n_shrrt_frozen_state tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_shrrt_state_args c); c;;

let s2n_shrrt_region st =
  mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
                      (int64->byte,num)component->(armstate,num)component`,
                    `memory`),
           mk_icomb(`bytes:int64#num->(int64->byte,num)component`,
                    mk_pair(st,`40`)));;

let s2n_shrrt_freeze_count = ref 0;;

(* Freeze the predicates about the current state of the states at the        *)
(* addresses sts (with the initial relations of their contexts as separate   *)
(* facts), dropping any frozen predicate there, and drop the other           *)
(* predicates about the current state.                                       *)

let S2N_SHRRT_FREEZE_TAC sts =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_shrrt_state_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let tofreeze = filter (fun th ->
      mem (el 4 (s2n_shrrt_state_args(concl th))) sts) cur in
    let one th =
      let st = el 4 (s2n_shrrt_state_args(concl th)) in
      let () = s2n_shrrt_freeze_count := !s2n_shrrt_freeze_count + 1 in
      let v = mk_var("fz"^string_of_int(!s2n_shrrt_freeze_count),`:num`) in
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th' ->
        can s2n_shrrt_frozen_state (concl th') &&
        el 4 (s2n_shrrt_state_args
               (s2n_shrrt_frozen_state(concl th'))) = st))) THEN
      ASSUME_TAC(MATCH_MP S2N_SHRRT_FROZEN th) THEN
      STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_STATE_LIVE th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_shrrt_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_shrrt_state_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one tofreeze);;

(* The predicate of the frozen state at st at the current state              *)

let S2N_SHRRT_THAW_TAC st =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) ->
      can s2n_shrrt_frozen_state (concl th) &&
      el 4 (s2n_shrrt_state_args(s2n_shrrt_frozen_state(concl th))) = st)
      asl) in
    let lhs0 = list_mk_icomb "read" [s2n_shrrt_region st; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* Move the frozen predicates through the frames evp_md_ctx_frame mdr ko m p *)
(* m' of the assumptions, for the states whose contexts are not p.           *)

let s2n_shrrt_ne neqs q p =
  try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
  with Failure _ ->
    CONV_RULE(RAND_CONV SYM_CONV)
     (find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs);;

let S2N_SHRRT_MOVE_TAC =
  let rule fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP S2N_SHRRT_STATE_MOVE
      (CONJ (MP (SPEC s fz) (ASSUME a)) (CONJ fr ne)))) in
  let rec tac g =
    let asl,_ = g in
    let ths = map snd asl in
    let frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false) ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let try_one fz =
      let args = s2n_shrrt_state_args(s2n_shrrt_frozen_state(concl fz)) in
      let m = el 3 args and c = el 5 args in
      tryfind (fun fr ->
        let [_;_;m0;p;m1] = snd(strip_comb(concl fr)) in
        if m0 <> m || m1 = m0 then failwith "m"
        else (fz, rule fr (s2n_shrrt_ne neqs c p) fz)) frames in
    match mapfilter (fun th -> if can s2n_shrrt_frozen_state (concl th)
                               then try_one th else failwith "x") ths with
      [] -> ALL_TAC g
    | (old,nw)::_ ->
        (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl old)) THEN
         ASSUME_TAC nw THEN tac) g in
  tac;;

(* Addresses inside a region that does not contain 0 are not NULL            *)

let S2N_SHRRT_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_SHRRT_COND_TAC =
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

(* The frames of the calls on single contexts as frames of the eight         *)
(* contexts of the hashes ps, composed from m0 on.                           *)

let S2N_SHRRT_HHFRAME_TAC m0 ps =
  let memth p = EQT_ELIM(REWRITE_CONV[MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
                  (mk_icomb(mk_icomb(`MEM:int64->int64 list->bool`,p),ps))) in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let evps = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;p;m']) -> m <> m' | _ -> false)
      ths in
    let hhs = mapfilter (fun th ->
      let [_;_;_;p;_] = snd(strip_comb(concl th)) in
      MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_EVP (CONJ th (memth p))) evps in
    let refl = ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                       m0; ps] S2N_HANDSHAKE_HASHES_FRAME_REFL in
    let ends th = let l = snd(strip_comb(concl th)) in (el 2 l, el 4 l) in
    let rec close acc =
      let news = List.concat (map (fun a -> mapfilter (fun b ->
        let (x,y) = ends a and (y',z) = ends b in
        if y = y' && x = m0 &&
           not(exists (fun c -> ends c = (x,z)) acc)
        then MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_TRANS (CONJ a b)
        else failwith "close") acc) acc) in
      if news = [] then acc else close (acc @ news) in
    MAP_EVERY ASSUME_TAC (close (refl::hhs)));;

(* S2N_RUN_TAC of common.ml, stopping (rather than failing) when the goal is *)
(* no longer an eventually goal (after the handler of the last step).        *)

let S2N_SHRRT_STEP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SHRRT_STEP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_SHRRT_STEP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SHRRT_STEP_TAC: no decoding" in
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
                           failwith "S2N_SHRRT_STEP_TAC: unknown TLS variable")
              | None -> failwith "S2N_SHRRT_STEP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The hash state of an algorithm a from 1 to 7 in the handshake hashes, and *)
(* that the representation depends only on the 496 bytes of the block (with  *)
(* the contents of AWS-LC's region) and keeps its relations through a frame  *)
(* that is not on its contexts.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_STATE_OF_ALG = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s a.
     1 <= a /\ a <= 7 /\
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m
           (word_add hs (word(56 * (a - 1)))) (ctx a) a T (bss a) s /\
         ~(ctx a = ctx 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`
   MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match strip_comb(concl th) with
      (Const("s2n_handshake_hashes_gcc13_O2",_),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_SHRRT_CTX_MEM = prove
 (`!(ctx:num->int64) a.
     1 <= a /\ a <= 7
     ==> MEM (ctx a) (CONS (word 0) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= a /\ a <= 7 <=>
    a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; MEM]);;

let S2N_SHRRT_REPR_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s s'.
     read (memory :> bytes(hs,496)) s = read (memory :> bytes(hs,496)) s'
     ==> (s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s <=>
          s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  FIRST_X_ASSUM(fun eq ->
    MAP_EVERY (fun k ->
      let th = MATCH_MP S2N_SHRRT_SUBREAD
        (CONJ eq (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                    `k + 40 <= 496`))) in
      REWRITE_TAC[MATCH_MP
        (ISPECL [`pc:num`; `mds:num->int64`;
                 `mdr:num->int64->num->byte list->bool`; `m:num`]
                S2N_SHRRT_STATE_FRAME) th])
     [0; 56; 112; 168; 224; 280; 336; 440]));;

let S2N_SHRRT_REPR_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss wa wr s0.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s0
     ==> !s. read (memory :> bytes(hs,496)) s =
             read (memory :> bytes(hs,496)) s0
             ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                   s`,
  MESON_TAC[S2N_SHRRT_REPR_FRAME]);;

let S2N_SHRRT_REPR_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' L hs
    ctx bss wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m L m' /\
     ALL (\c. ~MEM c L) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2; ALL;
              s2n_handshake_hashes_frame_gcc13_O2;
              s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th)))) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hash states of the keys, carried frozen as the states of the hashes,  *)
(* and moved through the frames of calls on other contexts.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_KEYS_FRAME = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m st c s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s <=>
          s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_shrrt_keys_hash_gcc13_O2] THEN
  MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV (REWRITE_RULE[WORD_ADD_0]
     (SPECL [`st:int64`; `40`; mk_small_numeral k; `s:armstate`;
             `s':armstate`] S2N_SHRRT_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 32]);;

let S2N_SHRRT_KEYS_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m st c s0.
     s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s0
     ==> !s. read (memory :> bytes(st,40)) s =
             read (memory :> bytes(st,40)) s0
             ==> s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s`,
  MESON_TAC[S2N_SHRRT_KEYS_FRAME]);;

let S2N_SHRRT_KEYS_MOVE = prove
 (`(!pc (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' p st c s.
      s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s /\
      evp_md_ctx_frame mdr ko m p m' /\ (c = word 0 \/ ~(c = p))
      ==> s2n_shrrt_keys_hash_gcc13_O2 pc mdr m' st c s) /\
   (!pc (mdr:num->int64->num->byte list->bool) (ko:num->K) m m' L st c s.
      s2n_shrrt_keys_hash_gcc13_O2 pc mdr m st c s /\
      s2n_handshake_hashes_frame_gcc13_O2 mdr ko m L m' /\
      (c = word 0 \/ ~MEM c L)
      ==> s2n_shrrt_keys_hash_gcc13_O2 pc mdr m' st c s)`,
  REWRITE_TAC[s2n_shrrt_keys_hash_gcc13_O2; evp_md_ctx_frame;
              s2n_handshake_hashes_frame_gcc13_O2] THEN
  MESON_TAC[]);;

(* A context that is NULL or new at m is not one with a relation at m        *)

let S2N_SHRRT_FRESH_NE = prove
 (`(!(mdr:num->int64->num->byte list->bool) m c q.
      (c = word 0 \/ !a bs. ~mdr m c a bs) /\ mdr m q 0 []
      ==> c = word 0 \/ ~(c = q)) /\
   (!(mdr:num->int64->num->byte list->bool) m c ctx.
      (c = word 0 \/ !a bs. ~mdr m c a bs) /\
      ALL (\q. mdr m q 0 []) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)
      ==> c = word 0 \/ ~MEM c (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))`,
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; ALL; MEM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The change of AWS-LC's region from the start, accumulated over the calls: *)
(* a call on a context in L, a call on contexts in L, and the free of the    *)
(* contexts of the keys, which were NULL or new at the start.                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_FRAME_EVP = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m0 L m1 p m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m1 /\
     evp_md_ctx_frame mdr ko m1 p m2 /\ MEM p L
     ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let S2N_SHRRT_FRAME_HH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m0 L m1 L' m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m1 /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 L' m2 /\
     ALL (\q. MEM q L) L'
     ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

let S2N_SHRRT_FRAME_FRESH = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m0 L m1 c0 c1 c2 c3
    m2.
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m1 /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1 [c0; c1; c2; c3] m2 /\
     ALL (\c. c = word 0 \/ !a bs. ~mdr m0 c a bs) [c0; c1; c2; c3] /\
     MEM (word 0) L
     ==> s2n_handshake_hashes_frame_gcc13_O2 mdr ko m0 L m2`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2; ALL; MEM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* memset with 0 for a numeral length n (as in                               *)
(* s2n_tls13_generate_unsigned_cert_verify_content_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_SHRRT_MEMSET_ZERO = prove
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
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_SHRRT_ZERO_BYTES THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_0]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The 4 bytes of the header of the message_hash message, from the bytes     *)
(* that the stores leave, and the byte of the length through the 32-bit      *)
(* register.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_BYTELIST4 = prove
 (`!(a:int64) s b0 b1 b2 b3.
     read (memory :> bytes8 a) s = b0 /\
     read (memory :> bytes8(word_add a (word 1))) s = b1 /\
     read (memory :> bytes8(word_add a (word 2))) s = b2 /\
     read (memory :> bytes8(word_add a (word 3))) s = b3
     ==> read (memory :> bytelist(a,4)) s = [b0; b1; b2; b3]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`;
              bytelist_clauses; READ_ELEMENT; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_SHRRT_ZX_BYTE = prove
 (`!b:byte. word_zx(word_zx b:int32):byte = b`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_SHRRT_ZERO_SUB = prove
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

let S2N_SHRRT_ZERO_WORDS = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_SHRRT_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_SHRRT_WORD32_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s = word 0 <=>
                 read (memory :> bytes(a,4)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
           READ_BYTES_BOUND]);;

let S2N_SHRRT_ZERO32_BYTES = prove
 (`!(a:int64) s.
     read (memory :> bytes32 a) s = word 0
     ==> read (memory :> bytes8 a) s = word 0 /\
         read (memory :> bytes8(word_add a (word 1))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 2))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 3))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SHRRT_WORD32_ZERO] THEN DISCH_TAC THEN
  let w8 = CONJUNCT2(CONJUNCT2 S2N_SHRRT_ZERO_WORDS) in
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`a:int64`; `4`; mk_small_numeral k; `s:armstate`] w8))
   [3; 2; 1; 0] THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_SHRRT_ZX64_BYTE = prove
 (`!b:byte. word_zx(word_zx b:int64):byte = b`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_SHRRT_ZX_WORD = prove
 (`!n. n < 256 ==> word_zx(word n:byte):int32 = word n /\
                   word_zx(word n:byte):int64 = word n /\
                   val(word n:int32) = n /\ val(word n:byte) = n`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[WORD_ZX_WORD; VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
               MOD_LT;
               ARITH_RULE `n < 256 ==> n < 2 EXP 8 /\ n < 2 EXP 32`] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The representation for bytes that agree on the algorithms 0 to 7          *)

let S2N_SHRRT_REPR_BSS = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m hs ctx bss bss' wa wr s.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     (!a. a <= 7 ==> bss a = bss' a)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss' wa wr s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(MP_TAC o SPEC (mk_small_numeral k) o check (is_forall o
      concl)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])
      THEN ASSUME_TAC th))
   (0--7) THEN
  ASM_REWRITE_TAC[]);;

(* The fact that the contexts of the keys are NULL or new, kept folded       *)
(* through the call (the rewriting of the callee's theorem with ALL would    *)
(* split its disjunctions)                                                   *)

let s2n_shrrt_fresh_gcc13_O2 = new_definition
 `s2n_shrrt_fresh_gcc13_O2 (mdr:num->int64->num->byte list->bool) m
    (cs:int64 list) <=>
    ALL (\c. c = word 0 \/ !a bs. ~mdr m c a bs) cs`;;

(* ------------------------------------------------------------------------- *)
(* Addresses in the handshake hashes and in the frame.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_NZ = prove
 (`!(hs:int64) n k. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SHRRT_STATE_ADDR = prove
 (`!(hs:int64) a.
     1 <= a /\ a <= 7 /\ ~(hs = word 0) /\ val hs + 496 <= 2 EXP 64
     ==> contained (word_add hs (word(56 * (a - 1))),56) (hs,496) /\
         nonoverlapping (word_add hs (word 440),56)
                        (word_add hs (word(56 * (a - 1))),56) /\
         ~(word_add hs (word(56 * (a - 1))) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add hs (word k)) hs:int64 = word k`];
    REWRITE_TAC[NONOVERLAPPING_CLAUSES];
    MATCH_MP_TAC S2N_SHRRT_NZ THEN EXISTS_TAC `496` THEN
    ASM_REWRITE_TAC[]] THEN
  TRY(MP_TAC(REWRITE_RULE[LE_REFL]
    (ISPECL [`56 * (a - 1)`; `56 * (a - 1)`]
            (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN ASM_ARITH_TAC) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(56 * (a - 1)) MOD 2 EXP 64 = 56 * (a - 1) /\
                440 MOD 2 EXP 64 = 440`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + 56 * (a - 1)) MOD 2 EXP 64 =
                val hs + 56 * (a - 1) /\
                (val(hs:int64) + 440) MOD 2 EXP 64 = val hs + 440`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN ASM_ARITH_TAC);;

(* For a fact contained (a,n) (b,m), the facts nonoverlapping (a,n) x from   *)
(* those nonoverlapping (b,m) x (in either order) of the assumptions         *)

let S2N_SHRRT_SUBREGION_TAC cth =
  W(fun (asl,w) ->
    let big = rand(concl cth) in
    let news = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) ->
          if a = big then MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth
                           (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))
          else if b = big then MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth th)
          else failwith "sub"
      | _ -> failwith "sub") asl in
    MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]) news);;

(* ------------------------------------------------------------------------- *)
(* The frozen hash states of the keys (as the states of the hashes).         *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_keys_args tm =
  match strip_comb tm with
    (Const("s2n_shrrt_keys_hash_gcc13_O2",_),l) when length l = 6 -> l
  | _ -> failwith "s2n_shrrt_keys_args";;

let s2n_shrrt_frozen_keys tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_shrrt_keys_args c); c;;

let S2N_SHRRT_KEYS_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let cur = filter (fun th -> can s2n_shrrt_keys_args (concl th) &&
                                rand(concl th) = sv) (map snd asl) in
    let one th =
      let st = el 3 (s2n_shrrt_keys_args(concl th)) in
      let () = s2n_shrrt_freeze_count := !s2n_shrrt_freeze_count + 1 in
      let v = mk_var("kz"^string_of_int(!s2n_shrrt_freeze_count),`:num`) in
      ASSUME_TAC(MATCH_MP S2N_SHRRT_KEYS_FROZEN th) THEN
      ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_shrrt_region st; sv])) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_shrrt_keys_args (concl th) && rand(concl th) = sv))) THEN
    MAP_EVERY one cur);;

let S2N_SHRRT_KEYS_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let fzs = filter (fun th -> can s2n_shrrt_frozen_keys (concl th))
                     (map snd asl) in
    let one fz =
      let st = el 3 (s2n_shrrt_keys_args(s2n_shrrt_frozen_keys(concl fz))) in
      let lhs0 = list_mk_icomb "read" [s2n_shrrt_region st; sv] in
      let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = lhs0) asl) in
      MP (SPEC sv fz) mth in
    MAP_EVERY (ASSUME_TAC o one) fzs);;

(* Move the frozen predicates of the keys through the frames of calls on     *)
(* other contexts, with the facts c = word 0 \/ ~(c = p) and c = word 0 \/   *)
(* ~MEM c L of the assumptions.                                              *)

let S2N_SHRRT_KEYS_MOVE_TAC =
  let mev,mhh = CONJ_PAIR S2N_SHRRT_KEYS_MOVE in
  let rule mth fr ne fz =
    let s,bod = dest_forall(concl fz) in
    let a,_ = dest_imp bod in
    GEN s (DISCH a (MATCH_MP mth
      (CONJ (MP (SPEC s fz) (ASSUME a)) (CONJ fr ne)))) in
  let rec tac g =
    let asl,_ = g in
    let ths = map snd asl in
    let frames = filter (fun th ->
      match strip_comb(concl th) with
        (Const(("evp_md_ctx_frame" | "s2n_handshake_hashes_frame_gcc13_O2"),
               _),[_;_;m;_;m']) -> not(m = m')
      | _ -> false) ths in
    let try_one fz =
      let args = s2n_shrrt_keys_args(s2n_shrrt_frozen_keys(concl fz)) in
      let m = el 2 args and c = el 4 args in
      tryfind (fun fr ->
        let f,[_;_;m0;p;m1] = strip_comb(concl fr) in
        if m0 <> m then failwith "m" else
        let evp = (fst(dest_const f) = "evp_md_ctx_frame") in
        let want = if evp then mk_disj(mk_eq(c,`word 0:int64`),
                                      mk_neg(mk_eq(c,p)))
                   else mk_disj(mk_eq(c,`word 0:int64`),
                                mk_neg(mk_icomb(mk_icomb(
                                  `MEM:int64->int64 list->bool`,c),p))) in
        let ne = find (fun th -> concl th = want) ths in
        (fz, rule (if evp then mev else mhh) fr ne fz)) frames in
    match mapfilter (fun th -> if can s2n_shrrt_frozen_keys (concl th)
                               then try_one th else failwith "x") ths with
      [] -> ALL_TAC g
    | (old,nw)::_ ->
        (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl old)) THEN
         ASSUME_TAC nw THEN tac) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The representation of the hashes frozen as a whole (on its 496 bytes),    *)
(* and moved through the frame of the free of the keys.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_repr_args tm =
  match strip_comb tm with
    (Const("s2n_handshake_hashes_gcc13_O2",_),l) when length l = 10 -> l
  | _ -> failwith "s2n_shrrt_repr_args";;

let s2n_shrrt_frozen_repr tm =
  let _,bod = dest_forall tm in
  let _,c = dest_imp bod in
  ignore(s2n_shrrt_repr_args c); c;;

let s2n_shrrt_hs_region =
  `memory :> bytes(hs:int64,496)`;;

let S2N_SHRRT_REPR_FREEZE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) -> can s2n_shrrt_repr_args (concl th) &&
                                     rand(concl th) = sv) asl) in
    let () = s2n_shrrt_freeze_count := !s2n_shrrt_freeze_count + 1 in
    let v = mk_var("rz"^string_of_int(!s2n_shrrt_freeze_count),`:num`) in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_shrrt_frozen_repr (concl th) ||
      can s2n_shrrt_frozen_state (concl th) ||
      (can s2n_shrrt_repr_args (concl th) && rand(concl th) = sv)))) THEN
    ASSUME_TAC(MATCH_MP S2N_SHRRT_REPR_FROZEN th) THEN
    ABBREV_TAC(mk_eq(v,list_mk_icomb "read" [s2n_shrrt_hs_region; sv])));;

let S2N_SHRRT_REPR_THAW_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let fz = snd(find (fun (_,th) -> can s2n_shrrt_frozen_repr (concl th))
                      asl) in
    let lhs0 = list_mk_icomb "read" [s2n_shrrt_hs_region; sv] in
    let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = lhs0) asl) in
    ASSUME_TAC(MP (SPEC sv fz) mth));;

(* ------------------------------------------------------------------------- *)
(* The change of AWS-LC's region since the start, accumulated after a call   *)
(* (the frame of the call being an assumption), with the membership of its   *)
(* context or contexts in the list L0 of the statement.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_L0 =
  `CONS (word 0) (s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64))`;;

let S2N_SHRRT_ACC_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let acc = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m0;l;_]) ->
          m0 = `m:num` && l = s2n_shrrt_L0
      | _ -> false) ths in
    let m1 = rand(concl acc) in
    let fr = find (fun th ->
      match strip_comb(concl th) with
        (Const(("evp_md_ctx_frame" | "s2n_handshake_hashes_frame_gcc13_O2"),
               _),[_;_;m;_;m']) -> m = m1 && not(m' = m1)
      | _ -> false) ths in
    let f,[_;_;_;p;_] = strip_comb(concl fr) in
    let memth =
      if fst(dest_const f) = "evp_md_ctx_frame" then
        if p = `(ctx:num->int64) ha` then
          let h1 = find (fun th -> concl th = `1 <= ha`) ths
          and h2 = find (fun th -> concl th = `ha <= 7`) ths in
          MP (SPECL [`ctx:num->int64`; `ha:num`] S2N_SHRRT_CTX_MEM)
             (CONJ h1 h2)
        else EQT_ELIM(REWRITE_CONV[MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
               (mk_icomb(mk_icomb(`MEM:int64->int64 list->bool`,p),
                         s2n_shrrt_L0)))
      else EQT_ELIM(REWRITE_CONV[ALL; MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
               (mk_icomb(mk_icomb(`ALL:(int64->bool)->int64 list->bool`,
                  mk_abs(`q:int64`,mk_icomb(mk_icomb(
                    `MEM:int64->int64 list->bool`,`q:int64`),s2n_shrrt_L0))),
                  p))) in
    let nth =
      if fst(dest_const f) = "evp_md_ctx_frame"
      then MATCH_MP S2N_SHRRT_FRAME_EVP (CONJ acc (CONJ fr memth))
      else MATCH_MP S2N_SHRRT_FRAME_HH (CONJ acc (CONJ fr memth)) in
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl acc)) THEN
    ASSUME_TAC nth);;

(* ------------------------------------------------------------------------- *)
(* The facts c = word 0 \/ ~(c = p) for the contexts c of the keys, new at m *)
(* (or NULL), and the contexts p of the hashes that the later calls work on. *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_FRESH_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_fresh th =
      match concl th with
        Comb(Comb(Const("\\/",_),Comb(Comb(Const("=",_),_),z)),
             Comb(Const("!",_),_)) -> z = `word 0:int64`
      | _ -> false in
    let allfresh = mapfilter (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_shrrt_fresh_gcc13_O2",_),_) ->
          CONJUNCTS(CONV_RULE(DEPTH_CONV BETA_CONV)
            (REWRITE_RULE[s2n_shrrt_fresh_gcc13_O2; ALL] th))
      | _ -> failwith "allfresh") ths in
    let freshs = filter is_fresh (ths @ List.concat allfresh) in
    let rel p = find (fun th -> concl th =
      list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                   [`m:num`; p; `0`; `[]:byte list`])) ths in
    let allrel () =
      let tm = `ALL (\q. (mdr:num->int64->num->byte list->bool) m q 0 [])
                    (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)` in
      let eth = (REWRITE_CONV[s2n_handshake_hashes_ctxs_gcc13_O2; ALL] THENC
                 DEPTH_CONV BETA_CONV) tm in
      EQ_MP (SYM eth) (end_itlist CONJ (map (fun k ->
        rel(mk_comb(`ctx:num->int64`,mk_small_numeral k))) (0--7))) in
    let news = List.concat (map (fun f ->
      mapfilter (fun g -> g())
      [(fun () -> MATCH_MP (CONJUNCT1 S2N_SHRRT_FRESH_NE)
                    (CONJ f (rel `(ctx:num->int64) 0`)));
       (fun () -> MATCH_MP (CONJUNCT1 S2N_SHRRT_FRESH_NE)
                    (CONJ f (rel `(ctx:num->int64) ha`)));
       (fun () -> MATCH_MP (CONJUNCT2 S2N_SHRRT_FRESH_NE)
                    (CONJ f (allrel())))]) freshs) in
    MAP_EVERY ASSUME_TAC news);;

(* ------------------------------------------------------------------------- *)
(* The calls: memset of the keys (592 bytes at stackpointer + 288), and      *)
(* s2n_tls13_keys_from_conn with its outcomes; the states of the keys        *)
(* frozen, those of the hashes moved, and the change of AWS-LC's region      *)
(* accumulated.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_MEMSET_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC "memset" ex [`read X0 s`; `592`; `read X30 s`] (k + 4);;

let S2N_SHRRT_CALLEE_RULE th =
  S2N_SHRRT_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_SHRRT_STACK_NORM_CONV)
     (S2N_SHRRT_REBASE 128 (CONV_RULE S2N_SHRRT_REDUCE_CONV th)));;

let S2N_SHRRT_OUTCOMES_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let about th = vfree_in sv (concl th) in
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
             check (fun th -> is_exists(concl th) && about th))) THEN
    TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
          check (fun th -> is_disj(concl th) && about th))) THEN
    REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC o
             check (fun th -> is_exists(concl th) && about th))));;

let S2N_SHRRT_KEYS_NEW_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  FIRST_ASSUM(fun cth ->
    match strip_comb(concl cth) with
      (Const("s2n_shrrt_keys_from_conn_contract_gcc13_O2",_),_) ->
        let th = S2N_SHRRT_CALLEE_RULE
          (REWRITE_RULE[GSYM s2n_shrrt_fresh_gcc13_O2]
            (REWRITE_RULE[s2n_shrrt_keys_from_conn_contract_gcc13_O2;
                          s2n_shrrt_keys_state_gcc13_O2] cth)) in
        S2N_SHRRT_SIM_TAC (lth, ex, th)
         ["keys", `word_add stackpointer (word 288):int64`;
          "m", `read (memory :> bytes(ka:int64,kl:num)) s`;
          "returnaddress", `read X30 s`;
          "stackpointer", `stackpointer:int64`] k
    | _ -> NO_TAC) THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  S2N_SHRRT_KEYS_FREEZE_TAC THEN S2N_SHRRT_FRESH_TAC THEN
  S2N_SHRRT_MOVE_TAC THEN S2N_SHRRT_ACC_TAC;;

let S2N_SHRRT_SP_NZ = prove
 (`!(sp:int64) sk n k.
     nonoverlapping (word_sub sp (word sk),sk + n) (word 0,1) /\ k < n
     ==> ~(word_add sp (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_sub sp (word sk):int64`; `sk + n:num`; `sk + k:num`]
               S2N_SHRRT_NONZERO) THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word sk)) (word(sk + k)) =
                         word_add sp (word k):int64`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SHRRT_SP_NZ_TAC ks =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),
        Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),
          Var("stackpointer",_)),_)),_)),z) when z = `word 0:int64,1` ->
        MAP_EVERY (fun k ->
          MP_TAC(MATCH_MP S2N_SHRRT_SP_NZ
            (CONJ th (ARITH_RULE(subst [mk_small_numeral k,`k:num`]
                       `k < 880`)))) THEN DISCH_TAC) ks
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Zero extensions of the digest length dl (a byte) and of ha.               *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_SHRRT_SMALL = prove
 (`!n. n < 256
       ==> n MOD 2 EXP 8 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* Normalize the zero extensions of word dl and word ha in the facts about   *)
(* the current state                                                         *)

let S2N_SHRRT_ZX_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = map snd asl in
    let small n = MATCH_MP S2N_SHRRT_SMALL
      (find (fun th -> concl th = mk_binop `(<):num->num->bool` n `256`)
            ths) in
    let rw = [small `dl:num`; small `ha:num`; WORD_ZX_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64] in
    RULE_ASSUM_TAC(fun th ->
      if vfree_in sv (concl th) &&
         can (find_term (fun t ->
           try fst(dest_const(fst(strip_comb t))) = "word_zx"
           with Failure _ -> false)) (concl th)
      then CONV_RULE(SIMP_CONV[S2N_SHRRT_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
                                 DIMINDEX_32; DIMINDEX_64; ARITH] THENC
                     REWRITE_CONV rw) th
      else th));;

(* ------------------------------------------------------------------------- *)
(* The representation of the hashes at the current state from the frozen     *)
(* states, for the bytes bssv and the workspace's algorithm and flag.        *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_states =
  `hs:int64`::map (fun k -> mk_comb(mk_comb(`word_add:int64->int64->int64`,
    `hs:int64`),mk_comb(`word:num->int64`,mk_small_numeral k)))
   [56; 112; 168; 224; 280; 336; 440];;

let s2n_shrrt_value c s (asl,w) =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                     asl)));;

let S2N_SHRRT_ASSEMBLE_TAC bssv wav wrv =
  W(fun (asl,w) ->
    let sv = rand w in
    let mc = s2n_shrrt_value `read (memory :> bytes(ka:int64,kl:num))` sv
               (asl,w) in
    let repr = list_mk_comb(`s2n_handshake_hashes_gcc13_O2`,
      [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
       mc; `hs:int64`; `ctx:num->int64`; bssv; wav; wrv; sv]) in
    MAP_EVERY S2N_SHRRT_THAW_TAC s2n_shrrt_states THEN
    SUBGOAL_THEN repr ASSUME_TAC THENL
     [REWRITE_TAC[s2n_handshake_hashes_gcc13_O2;
                  s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                  WORD_ADD_0] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* Drop the predicates of hash states about the current state                *)

let S2N_SHRRT_DROP_STATES_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can s2n_shrrt_state_args (concl th) && rand(concl th) = sv))));;

(* ------------------------------------------------------------------------- *)
(* s2n_handshake_copy_hash_state(conn, ha, workspace): the state of ha from  *)
(* the representation, then for success the workspace frozen and the other   *)
(* states moved.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_HA_FACTS = prove
 (`!ha. 1 <= ha /\ ha <= 7
        ==> val(word ha:int32) = ha /\ ~(ha = 0) /\ ~(7 < ha) /\ ha < 256`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN ASM_ARITH_TAC);;

let S2N_SHRRT_COPY_TH =
  S2N_SHRRT_CALLEE_RULE
   (S2N_SHRRT_SPEC_RULE
     ["alg", `word ha:int32`; "ready", `T`; "conn", `conn:int64`;
      "copy", `word_add hs (word 440):int64`; "hs", `hs:int64`;
      "fctx", `(ctx:num->int64) ha`; "bs", `(bss:num->byte list) ha`;
      "tctx", `(ctx:num->int64) 0`]
     S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let s2n_shrrt_aws =
  ["mds",`mds:num->int64`; "m",`read (memory :> bytes(ka:int64,kl:num)) s`;
   "pc",`pc:num`; "returnaddress",`read X30 s`;
   "stackpointer",`stackpointer:int64`; "tga",`tga:int64`; "sk",`sk:num`;
   "ka",`ka:int64`; "kl",`kl:num`;
   "mdr",`mdr:num->int64->num->byte list->bool`; "ko",`ko:num->K`;
   "tlsb",`tlsb:int64`; "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`;
   "cpf",`cpf:int64`; "mdf",`mdf:int64`; "szf",`szf:int64`;
   "fnf",`fnf:int64`; "xff",`xff:int64`; "duf",`duf:int64`;
   "rsf",`rsf:int64`; "dif",`dif:int64`; "fcf",`fcf:int64`;
   "H",`H:num->byte list->byte list`; "HL",`HL:num->num`];;

let S2N_SHRRT_COPY_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let ws = `word_add hs (word 440):int64` in
  S2N_SHRRT_ASSEMBLE_TAC `bss:num->byte list` `wa:num` `wr:bool` THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = map snd asl in
    let rth = find (fun th -> can s2n_shrrt_repr_args (concl th) &&
                              rand(concl th) = sv) ths in
    let h1 = find (fun th -> concl th = `1 <= ha`) ths
    and h2 = find (fun th -> concl th = `ha <= 7`) ths in
    let wth = find (fun th -> can s2n_shrrt_state_args (concl th) &&
                     el 4 (s2n_shrrt_state_args(concl th)) = ws &&
                     rand(concl th) = sv) ths in
    let c = CONJUNCTS(REWRITE_RULE[s2n_hash_state_gcc13_O2] wth) in
    ASSUME_TAC(CONJUNCT1(MATCH_MP S2N_SHRRT_STATE_OF_ALG
                 (CONJ h1 (CONJ h2 rth)))) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_STATE_LIVE wth) THEN
    ASSUME_TAC(S2N_SHRRT_ADDR_RULE (el 4 c))) THEN
  W(fun (asl,w) ->
    let sv = rand w in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      (can s2n_shrrt_repr_args (concl th) ||
       (can s2n_shrrt_state_args (concl th) &&
        not(el 4 (s2n_shrrt_state_args(concl th)) =
            `word_add hs (word(56 * (ha - 1))):int64`))) &&
      rand(concl th) = sv)))) THEN
  S2N_SHRRT_WFACT_TAC 1 THEN
  S2N_SHRRT_SIM_TAC (lth, ex, S2N_SHRRT_COPY_TH) s2n_shrrt_aws k THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  S2N_SHRRT_FREEZE_TAC [ws] THEN S2N_SHRRT_MOVE_TAC THEN
  S2N_SHRRT_KEYS_MOVE_TAC THEN S2N_SHRRT_ACC_TAC;;

(* The pc-relative forms of the GOT entries that the PLT stubs load          *)

let S2N_SHRRT_PCREL_TAC =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  let gots = [layout "got_tls_get_addr"; layout "got_memset"] in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes64",_),(Comb(Const("word",_),
                 Comb(Comb(Const("+",_),Var("pc",_)),k)) as a)))),_)),_)
          when is_numeral k && mem (dest_small_numeral k) gots ->
          ASSUME_TAC(CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV(fun t ->
            if t = a then REWR_CONV wth t else failwith "pcrel"))) th)
      | _ -> ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The digest length dl of ha and the facts about it.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_DL_FACTS = prove
 (`!ha. 1 <= ha /\ ha <= 7
        ==> EL ha s2n_hash_digest_sizes_gcc13_O2 < 256 /\
            EL ha s2n_hash_digest_sizes_gcc13_O2 <= 64 /\
            ~(EL ha s2n_hash_digest_sizes_gcc13_O2 = 0) /\ ~(ha = 8)`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= ha /\ ha <= 7 <=>
    ha = 1 \/ ha = 2 \/ ha = 3 \/ ha = 4 \/ ha = 5 \/ ha = 6 \/ ha = 7`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_hash_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SHRRT_DL_WORDS = prove
 (`!dl. dl < 256 /\ ~(dl = 0)
        ==> val(word dl:int32) = dl /\ ~(word dl:int32 = word 0) /\
            val(word dl:byte) = dl`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32; DIMINDEX_8] THEN
  SUBGOAL_THEN `dl MOD 2 EXP 32 = dl /\ dl MOD 2 EXP 8 = dl`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_hash_digest(workspace, buffer, dl): the workspace thawed, then for    *)
(* success its new predicate frozen.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_DIGEST_TH =
  S2N_SHRRT_CALLEE_RULE
   (S2N_SHRRT_SPEC_RULE
     ["size", `word dl:int32`; "alg", `ha:num`; "ready", `T`;
      "st", `word_add hs (word 440):int64`;
      "ctx", `(ctx:num->int64) 0`; "bs", `(bss:num->byte list) ha`]
     S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_SHRRT_DIGEST_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SHRRT_ZX_TAC THEN
  S2N_SHRRT_THAW_TAC `word_add hs (word 440):int64` THEN
  S2N_SHRRT_WFACT_TAC 2 THEN S2N_SHRRT_ZX_TAC THEN
  S2N_SHRRT_SIM_TAC (lth, ex, S2N_SHRRT_DIGEST_TH)
   (("out", `word_add stackpointer (word 224):int64`)::s2n_shrrt_aws) k THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  S2N_SHRRT_FREEZE_TAC [`word_add hs (word 440):int64`] THEN
  S2N_SHRRT_MOVE_TAC THEN S2N_SHRRT_KEYS_MOVE_TAC THEN S2N_SHRRT_ACC_TAC;;

(* ------------------------------------------------------------------------- *)
(* s2n_handshake_reset_hash_state(conn, ha): the representation assembled    *)
(* (the workspace with no bytes), then for success the new one frozen.       *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_RESET_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SHRRT_ASSEMBLE_TAC `\a. if a = 0 then [] else (bss:num->byte list) a`
    `ha:num` `F` THEN
  S2N_SHRRT_DROP_STATES_TAC THEN
  S2N_SHRRT_ZX_TAC THEN S2N_SHRRT_WFACT_TAC 1 THEN S2N_SHRRT_ZX_TAC THEN
  FIRST_ASSUM(fun cth ->
    match strip_comb(concl cth) with
      (Const("s2n_shrrt_reset_hash_state_contract_gcc13_O2",_),_) ->
        let th = S2N_SHRRT_CALLEE_RULE
          (REWRITE_RULE[s2n_shrrt_reset_hash_state_contract_gcc13_O2] cth) in
        S2N_SHRRT_SIM_TAC (lth, ex, th)
         (["conn", `conn:int64`; "hs", `hs:int64`; "alg", `ha:num`;
           "ctx", `ctx:num->int64`;
           "bss", `\a. if a = 0 then [] else (bss:num->byte list) a`;
           "wa", `ha:num`; "wr", `F`] @ s2n_shrrt_aws) k
    | _ -> NO_TAC) THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    if exists (fun (_,th) -> can s2n_shrrt_repr_args (concl th) &&
                             rand(concl th) = sv) asl
    then S2N_SHRRT_REPR_FREEZE_TAC else ALL_TAC) THEN
  S2N_SHRRT_KEYS_MOVE_TAC THEN S2N_SHRRT_ACC_TAC;;

(* ------------------------------------------------------------------------- *)
(* The header of the message_hash message: the zero word split into its      *)
(* bytes before the stores of the type and the length; s2n_blob_init.        *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_HDR_SPLIT_TAC ex k =
  W(fun (asl,w) ->
    let sv = rand w in
    let th = snd(find (fun (_,th) -> concl th =
      vsubst [sv,`s:armstate`]
       `read (memory :> bytes32(word_add stackpointer (word 192))) s =
        word 0`) asl) in
    STRIP_ASSUME_TAC(S2N_SHRRT_ADDR_RULE(MATCH_MP S2N_SHRRT_ZERO32_BYTES th)))
  THEN ARM_STEPS_TAC ex [k];;

let S2N_SHRRT_BLOB_INIT_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SHRRT_ZX_TAC THEN S2N_SHRRT_WFACT_TAC 2 THEN S2N_SHRRT_ZX_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let size = s2n_shrrt_value `read W2` sv (asl,w)
    and data = s2n_shrrt_value `read X1` sv (asl,w) in
    let th = S2N_SHRRT_CALLEE_RULE
      (S2N_SHRRT_SPEC_RULE ["size", size]
        S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_SHRRT_SIM_TAC (lth, ex, th)
     ["b", `word_add stackpointer (word 200):int64`; "data", data;
      "pc", `pc:num`; "returnaddress", `read X30 s`;
      "stackpointer", `stackpointer:int64`; "tga", `tga:int64`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k);;

(* ------------------------------------------------------------------------- *)
(* S2N_SHRRT_SIM_TAC with an extra tactic for the conditions of the callee.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_SIMX_TAC xtac (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           xtac THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_SHRRT_SIMX_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_SHRRT_SIMX_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_SHRRT_SIMX_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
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
              print_string "S2N_SHRRT_SIMX_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_SHRRT_SIMX_TAC: a precondition left")));;

(* The bounds of the numbers of bytes absorbed, from those of the start      *)

let S2N_SHRRT_LENGTH_TAC =
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN
  REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[LENGTH; LENGTH_APPEND]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("<",_),Comb(Const("LENGTH",_),_)),_) -> true
    | Comb(Comb(Const(("<" | "<="),_),Var("dl",_)),_) -> true
    | _ -> false))) THEN
  ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* s2n_conn_update_handshake_hashes(conn, blob): the representation thawed,  *)
(* the bytes of the blob (the header, as a list from its bytes), then the    *)
(* new representation frozen.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_UPDATE_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let hdr = `word_add stackpointer (word 192):int64` in
  S2N_SHRRT_REPR_THAW_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = map snd asl in
    let rth = find (fun th -> can s2n_shrrt_repr_args (concl th) &&
                              rand(concl th) = sv) ths in
    let args = s2n_shrrt_repr_args(concl rth) in
    let bssv = el 6 args and wav = el 7 args and wrv = el 8 args in
    let bdata = rhs(concl(find (fun th -> is_eq(concl th) &&
      lhs(concl th) = vsubst[sv,`s:armstate`]
        `read (memory :> bytes64(word_add stackpointer (word 200))) s`)
      ths)) in
    let bsize = rhs(concl(find (fun th -> is_eq(concl th) &&
      lhs(concl th) = vsubst[sv,`s:armstate`]
        `read (memory :> bytes32(word_add stackpointer (word 208))) s`)
      ths)) in
    let dth =
      if bdata = hdr then
        let byte k = find (fun th -> is_eq(concl th) &&
          lhs(concl th) = vsubst[sv,`s:armstate`]
            (subst [mk_small_numeral(192 + k),`k:num`]
             `read (memory :> bytes8(word_add stackpointer (word k))) s`))
          ths in
        let b0 = byte 0 and b1 = byte 1 and b2 = byte 2 and b3 = byte 3 in
        let bl = S2N_SHRRT_BYTELIST4 in
        let th0 = S2N_SHRRT_ADDR_RULE
          (SPECL [hdr; sv; rhs(concl b0); rhs(concl b1);
                  rhs(concl b2); rhs(concl b3)] bl) in
        MP th0 (end_itlist CONJ [b0; b1; b2; b3])
      else
        let l = rhs(concl(find (fun th -> is_eq(concl th) &&
          (match lhs(concl th) with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
               Comb(Const("bytelist",_),pr))),s) ->
               s = sv && fst(dest_pair pr) = bdata
           | _ -> false)) ths)) in
        ASSUME(mk_eq(list_mk_icomb "read"
          [mk_icomb(mk_icomb(`(:>):(armstate,int64->byte)component->
              (int64->byte,byte list)component->(armstate,byte list)component`,
              `memory`),
            mk_icomb(`bytelist:int64#num->(int64->byte,byte list)component`,
              mk_pair(bdata,`dl:num`))); sv],l)) in
    let d = rhs(concl dth) in
    let th = S2N_SHRRT_CALLEE_RULE
      (S2N_SHRRT_SPEC_RULE
        ["conn", `conn:int64`; "bsize", bsize; "d", d; "hs", `hs:int64`;
         "rq", `rq:num->byte`; "ctx", `ctx:num->int64`; "bss", bssv;
         "wa", wav; "wr", wrv]
        S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    (if bdata = hdr then ASSUME_TAC dth else ALL_TAC) THEN
    S2N_SHRRT_SIMX_TAC S2N_SHRRT_LENGTH_TAC (lth, ex, th)
     (["data", `word_add stackpointer (word 200):int64`; "bdata", bdata] @
      s2n_shrrt_aws) k) THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    if exists (fun (_,th) -> can s2n_shrrt_repr_args (concl th) &&
                             rand(concl th) = sv) asl
    then S2N_SHRRT_REPR_FREEZE_TAC else ALL_TAC) THEN
  S2N_SHRRT_KEYS_MOVE_TAC THEN S2N_SHRRT_ACC_TAC;;

(* ------------------------------------------------------------------------- *)
(* s2n_tls13_keys_free(keys): the states of the keys thawed, then the change *)
(* of AWS-LC's region accumulated (the contexts of the keys were new), and   *)
(* the frozen representation of the hashes moved.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_KEYS_APART = prove
 (`!c0 c1 c2 c3 (L:int64 list).
     ALL (\c. c = word 0 \/ ~MEM c L) [c0; c1; c2; c3] /\
     ALL (\q. ~(q = word 0)) L
     ==> ALL (\q. ~MEM q [c0; c1; c2; c3]) L`,
  REWRITE_TAC[GSYM ALL_MEM; ALL; MEM] THEN MESON_TAC[]);;

let S2N_SHRRT_KEYS_FREE_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let kst i = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                `stackpointer:int64`),
                mk_comb(`word:num->int64`,mk_small_numeral(464 + 56 * i))) in
  S2N_SHRRT_KEYS_THAW_TAC THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let ths = map snd asl in
    let c i = el 4 (s2n_shrrt_keys_args(concl(find (fun th ->
      can s2n_shrrt_keys_args (concl th) && rand(concl th) = sv &&
      el 3 (s2n_shrrt_keys_args(concl th)) = kst i) ths))) in
    let cs = map c [0;1;2;3] in
    FIRST_ASSUM(fun cth ->
      match strip_comb(concl cth) with
        (Const("s2n_shrrt_keys_free_contract_gcc13_O2",_),_) ->
          let th = S2N_SHRRT_CALLEE_RULE
            (REWRITE_RULE[s2n_shrrt_keys_free_contract_gcc13_O2;
                          s2n_shrrt_keys_state_gcc13_O2] cth) in
          S2N_SHRRT_SIM_TAC (lth, ex, th)
           ((["keys", `word_add stackpointer (word 288):int64`] @
             map2 (fun i ci -> "c"^string_of_int i, ci) [0;1;2;3] cs) @
            s2n_shrrt_aws) k
      | _ -> NO_TAC)) THEN
  S2N_SHRRT_OUTCOMES_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can s2n_shrrt_keys_args (concl th) ||
    can s2n_shrrt_frozen_keys (concl th)))) THEN
  (* the change of AWS-LC's region since the start *)
  W(fun (asl,w) ->
    let ths = map snd asl in
    let acc = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m0;l;_]) ->
          m0 = `m:num` && l = s2n_shrrt_L0
      | _ -> false) ths in
    let m1 = rand(concl acc) in
    let fr = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m;_;m']) ->
          m = m1 && not(m' = m1)
      | _ -> false) ths in
    let fresh = REWRITE_RULE[s2n_shrrt_fresh_gcc13_O2] (find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_shrrt_fresh_gcc13_O2",_),_) -> true
      | _ -> false) ths) in
    let memw0 = EQT_ELIM(REWRITE_CONV[MEM] (mk_icomb(mk_icomb(
      `MEM:int64->int64 list->bool`,`word 0:int64`),s2n_shrrt_L0))) in
    let nth = MATCH_MP S2N_SHRRT_FRAME_FRESH
                (CONJ acc (CONJ fr (CONJ fresh memw0))) in
    let cs = el 3 (snd(strip_comb(concl fr))) in
    let ne = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("\\/",_),Comb(Comb(Const("=",_),c),z)),
             Comb(Const("~",_),Comb(Comb(Const("MEM",_),c'),l))) ->
          if c = c' && z = `word 0:int64` &&
             l = `s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64)`
          then th else failwith "ne"
      | _ -> failwith "ne") ths in
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl acc)) THEN
    ASSUME_TAC nth THEN
    (* the frozen representation through the frame *)
    (fun (asl,w) ->
      try
        let fz = snd(find (fun (_,th) -> can s2n_shrrt_frozen_repr (concl th))
                          asl) in
        let s,bod = dest_forall(concl fz) in
        let a,_ = dest_imp bod in
        let nz = end_itlist CONJ (map (fun k ->
          snd(find (fun (_,th) -> concl th =
            mk_neg(mk_eq(mk_comb(`ctx:num->int64`,mk_small_numeral k),
                         `word 0:int64`))) asl)) (0--7)) in
        let allnz = EQ_MP (SYM((REWRITE_CONV
                      [s2n_handshake_hashes_ctxs_gcc13_O2; ALL] THENC
                      DEPTH_CONV BETA_CONV)
                   `ALL (\q. ~(q = word 0))
                      (s2n_handshake_hashes_ctxs_gcc13_O2 (ctx:num->int64))`))
                   nz in
        let cl = dest_list cs in
        let allc = EQ_MP (SYM((REWRITE_CONV[ALL] THENC DEPTH_CONV BETA_CONV)
          (mk_icomb(mk_icomb(`ALL:(int64->bool)->int64 list->bool`,
             `\c:int64. c = word 0 \/
                ~MEM c (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`),cs))))
          (end_itlist CONJ (map (fun c -> find (fun th ->
             lhand(lhand(concl th)) = c) ne) cl)) in
        let apart = MATCH_MP S2N_SHRRT_KEYS_APART (CONJ allc allnz) in
        let nfz = GEN s (DISCH a (MATCH_MP S2N_SHRRT_REPR_MOVE
          (CONJ (MP (SPEC s fz) (ASSUME a)) (CONJ fr apart)))) in
        (FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl fz)) THEN
         ASSUME_TAC nfz) (asl,w)
      with Failure _ -> ALL_TAC (asl,w)));;

(* ------------------------------------------------------------------------- *)
(* The setup, the start and the end of the paths.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `hs:int64`; `sec:int64`; `cs:int64`; `prf:int32`;
    `ha:num`; `rq:num->byte`; `ctx:num->int64`; `bss:num->byte list`;
    `wa:num`; `wr:bool`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 880 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `msf:int64`; `cpf:int64`;
    `mdf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `duf:int64`;
    `rsf:int64`; `dif:int64`; `nwf:int64`; `fcf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (MATCH_MP S2N_SHRRT_MEMSET_ZERO msc) THEN
    MP_TAC rest);;

(* The start of a path: the stack bound and the frame of the function above  *)
(* the windows of the callees, the preserved registers, the initial state    *)

let S2N_SHRRT_PREP_TAC =
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 880):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 880 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_SHRRT_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_SHRRT_PCREL_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV));;

let S2N_SHRRT_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(S2N_SHRRT_FRAME_TAC THEN NO_TAC) THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The paths: the NULL tests, ha from 1 to 7, and other ha.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_NULL_RUN =
  let ex = S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_EXEC in
  S2N_SHRRT_RUN_TAC (S2N_SHRRT_STEP_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k)]))
   [VAL_EQ_0];;

let S2N_SHRRT_GOOD_PREP_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  W(fun (asl,w) ->
    let h12 = snd(find (fun (_,th) -> concl th = `1 <= ha /\ ha <= 7`) asl) in
    let rth = snd(find (fun (_,th) -> can s2n_shrrt_repr_args (concl th) &&
                                      rand(concl th) = `s0:armstate`) asl) in
    let hl = snd(find (fun (_,th) -> is_imp(concl th) &&
                   lhand(concl th) = `1 <= ha /\ ha <= 7`) asl) in
    let sth = MATCH_MP S2N_SHRRT_STATE_OF_ALG
                (CONJ (CONJUNCT1 h12) (CONJ (CONJUNCT2 h12) rth)) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_STATE_LIVE (CONJUNCT1 sth)) THEN
    ASSUME_TAC(CONJUNCT2 sth) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_HA_FACTS h12) THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_DL_FACTS h12) THEN
    ASSUME_TAC(MP hl h12) THEN
    STRIP_ASSUME_TAC h12) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `1 <= ha /\ ha <= 7`)) THEN
  ABBREV_TAC `dl = EL ha s2n_hash_digest_sizes_gcc13_O2` THEN
  W(fun (asl,w) ->
    let d1 = snd(find (fun (_,th) -> concl th = `dl < 256`) asl)
    and d2 = snd(find (fun (_,th) -> concl th = `~(dl = 0)`) asl) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_SHRRT_DL_WORDS (CONJ d1 d2))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[s2n_handshake_hashes_gcc13_O2;
                  s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL;
                  WORD_ADD_0] o
     check (fun th -> can s2n_shrrt_repr_args (concl th))) THEN
  S2N_SHRRT_FREEZE_TAC s2n_shrrt_states THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k] S2N_SHRRT_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC])
   [56; 112; 168; 224; 280; 336; 392; 440] THEN
  MP_TAC(SPECL [`hs:int64`; `ha:num`] S2N_SHRRT_STATE_ADDR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let a,b = CONJ_PAIR th in
    S2N_SHRRT_SUBREGION_TAC a THEN STRIP_ASSUME_TAC b) THEN
  S2N_SHRRT_SP_NZ_TAC [192; 200; 224; 288] THEN
  ASSUME_TAC(ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                     `m:num`; s2n_shrrt_L0]
                    S2N_HANDSHAKE_HASHES_FRAME_REFL);;

let S2N_SHRRT_GOOD_RUN =
  let ex = S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_EXEC in
  S2N_SHRRT_RUN_TAC (S2N_SHRRT_STEP_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k);
     layout "plt_memset", S2N_SHRRT_MEMSET_TAC ex;
     layout "s2n_tls13_keys_from_conn", S2N_SHRRT_KEYS_NEW_TAC ex;
     0x6b85c, S2N_SHRRT_HDR_SPLIT_TAC ex;
     layout "s2n_handshake_copy_hash_state", S2N_SHRRT_COPY_TAC ex;
     layout "s2n_hash_digest", S2N_SHRRT_DIGEST_TAC ex;
     layout "s2n_handshake_reset_hash_state", S2N_SHRRT_RESET_TAC ex;
     layout "s2n_blob_init", S2N_SHRRT_BLOB_INIT_TAC ex;
     layout "s2n_conn_update_handshake_hashes", S2N_SHRRT_UPDATE_TAC ex;
     layout "s2n_tls13_keys_free", S2N_SHRRT_KEYS_FREE_TAC ex]))
   [VAL_EQ_0];;

(* ------------------------------------------------------------------------- *)
(* A hash algorithm ha of the PRF that is not one of 1 to 7:                 *)
(* s2n_handshake_copy_hash_state reports S2N_ERR_HASH_INVALID_ALGORITHM.     *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_BAD_FACTS = prove
 (`!ha. ha <= 8 /\ ~(1 <= ha /\ ha <= 7)
        ==> val(word ha:int32) = ha /\ (ha = 0 \/ 7 < ha)`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN ASM_ARITH_TAC);;

let S2N_SHRRT_BAD_PREP_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  W(fun (asl,w) ->
    let h8 = snd(find (fun (_,th) -> concl th = `ha <= 8`) asl)
    and hn = snd(find (fun (_,th) -> concl th = `~(1 <= ha /\ ha <= 7)`)
                      asl) in
    let th = MATCH_MP S2N_SHRRT_BAD_FACTS (CONJ h8 hn) in
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  S2N_SHRRT_SP_NZ_TAC [192; 200; 224; 288] THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`hs:int64`; `496`; mk_small_numeral k] S2N_SHRRT_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC])
   [440] THEN
  ASSUME_TAC(ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                     `m:num`; s2n_shrrt_L0]
                    S2N_HANDSHAKE_HASHES_FRAME_REFL);;

let S2N_SHRRT_BAD_COPY_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  S2N_SHRRT_WFACT_TAC 1 THEN
  S2N_SHRRT_SIM_TAC (lth, ex, S2N_SHRRT_COPY_TH) s2n_shrrt_aws k THEN
  S2N_SHRRT_OUTCOMES_TAC;;

let S2N_SHRRT_BAD_RUN =
  let ex = S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_EXEC in
  S2N_SHRRT_RUN_TAC (S2N_SHRRT_STEP_TAC (ex,
    [layout "plt_memset", S2N_SHRRT_MEMSET_TAC ex;
     layout "s2n_tls13_keys_from_conn", S2N_SHRRT_KEYS_NEW_TAC ex;
     0x6b85c, S2N_SHRRT_HDR_SPLIT_TAC ex;
     layout "s2n_handshake_copy_hash_state", S2N_SHRRT_BAD_COPY_TAC ex;
     layout "s2n_tls13_keys_free", S2N_SHRRT_KEYS_FREE_TAC ex]))
   [VAL_EQ_0];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, the preserved registers and the             *)
(* postcondition, with the representation of the hashes on success.          *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_BSS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let lth = find (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),
          Comb(Comb(Var("H",_),Var("ha",_)),_))),_) -> true
      | _ -> false) ths in
    let hl = find (fun th -> concl th = `(HL:num->num) ha = dl`) ths in
    let d1 = find (fun th -> concl th = `dl < 256`) ths in
    let lth' = if rhs(concl lth) = `dl:num` then lth else TRANS lth hl in
    let mh = MATCH_MP TLS_MESSAGE_HASH_BYTES
               (EQ_MP (SYM(AP_THM (AP_TERM `(<):num->num->bool` lth') `256`))
                      d1) in
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[s2n_shrrt_bss_gcc13_O2; mh; lth'] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_CASES_TAC `a = 0` THEN
    ASM_REWRITE_TAC[s2n_conn_hash_updated_gcc13_O2; ARITH; COND_ID] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; COND_ID]);;

let S2N_SHRRT_POST_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let acc = find (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m0;l;_]) ->
          m0 = `m:num` && l = s2n_shrrt_L0
      | _ -> false) ths in
    let mfin = rand(concl acc) in
    EXISTS_TAC mfin THEN ASM_REWRITE_TAC[] THEN
    (DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC ORELSE
     (DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      W(fun (asl,w) ->
        let sv = rand w in
        let fz = snd(find (fun (_,th) -> can s2n_shrrt_frozen_repr (concl th))
                          asl) in
        let lhs0 = list_mk_icomb "read" [s2n_shrrt_hs_region; sv] in
        let mth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = lhs0) asl) in
        let rth = MP (SPEC sv fz) mth in
        MATCH_MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_SHRRT_REPR_BSS) rth)
        THEN S2N_SHRRT_BSS_TAC))));;

let S2N_SHRRT_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_SHRRT_FRAME_TAC THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE THEN NO_TAC;
         S2N_SHRRT_POST_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is  *)
(* stackpointer + 880, and the callees are called with stackpointer + 128.   *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   S2N_SHRRT_SETUP_TAC THEN
   (* A NULL connection: the error report *)
   ASM_CASES_TAC `conn:int64 = word 0` THENL
    [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN S2N_SHRRT_PREP_TAC THEN
     S2N_SHRRT_NULL_RUN THEN S2N_SHRRT_END_TAC;
     ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   (* NULL handshake hashes: the error report *)
   ASM_CASES_TAC `hs:int64 = word 0` THENL
    [ASM_REWRITE_TAC[] THEN S2N_SHRRT_PREP_TAC THEN
     S2N_SHRRT_NULL_RUN THEN S2N_SHRRT_END_TAC;
     ALL_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) = `~(hs:int64 = word 0)`)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
   ASM_CASES_TAC `1 <= ha /\ ha <= 7` THENL
    [(* The hash algorithm of the PRF is one of s2n's hashes *)
     S2N_SHRRT_PREP_TAC THEN S2N_SHRRT_GOOD_PREP_TAC THEN
     S2N_SHRRT_GOOD_RUN THEN S2N_SHRRT_FINAL_TAC;
     (* Otherwise the copy of the hash state fails *)
     S2N_SHRRT_PREP_TAC THEN S2N_SHRRT_BAD_PREP_TAC THEN
     S2N_SHRRT_BAD_RUN THEN S2N_SHRRT_FINAL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the contracts of              *)
(* s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                         *)
(* s2n_handshake_reset_hash_state from the lemmas of their proof files.      *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_reset_hash_state_proof.ml";;

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
   S2N_SHRRT_CALLEES_TAC
    S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [S2N_TLS13_KEYS_FROM_CONN_SHRRT_CONTRACT_GCC13_O2;
     S2N_TLS13_KEYS_FREE_SHRRT_CONTRACT_GCC13_O2;
     S2N_HANDSHAKE_RESET_HASH_STATE_SHRRT_CONTRACT_GCC13_O2]);;
