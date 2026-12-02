(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_crypto_parameters_wipe_spec.ml: splits on     *)
(* params (the error report) and on the pointers cs, ra, ci and dk of the    *)
(* chain to destroy_key (four paths without the callback, one with both      *)
(* calls of it, from its contract). The two HMAC states are carried through  *)
(* memcpy frozen to their 432 bytes (S2N_CPW_CTXS_FROZEN, _HMAC_FROZEN and   *)
(* _XOR_FROZEN), as functions of those bytes that do not depend on where     *)
(* they are, and the objects of AWS-LC through the frames of s2n_hmac_init   *)
(* and of destroy_key and the two ties of the decoders (the S2N_CPW_AWS      *)
(* lemmas). The helpers in the first part are copies of those of             *)
(* s2n_prf_new_proof.ml, with the prefix of this file.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_crypto_parameters_wipe"; "plt_tls_get_addr"; "plt_memcpy";
    "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Frames, stack windows, calls of functions in the image and runs (copies   *)
(* of the helpers of s2n_prf_new_proof.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CPW_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CPW_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CPW_CONTAINED_TAC");;

let S2N_CPW_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CPW_CONTAINED_TAC in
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

let S2N_CPW_SUBSUMED_TAC =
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
      | _ -> S2N_CPW_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CPW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CPW_SUBSUMED_TAC;;

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_CPW_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CPW_STACK_NORM_CONV =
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

let S2N_CPW_STACK_BOUND = prove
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

let S2N_CPW_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_CPW_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_CPW_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_CPW_PC_COND g then
          (S2N_CPW_PC_TAC ths THEN
           (fun g' -> if S2N_CPW_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

let S2N_CPW_REDUCE_CONV =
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

let S2N_CPW_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_CPW_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_CPW_WFACT_TAC n =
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

let S2N_CPW_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_CPW_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CPW_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CPW_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CPW_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_CPW_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CPW_SIM_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_CPW_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* Addresses inside a region that does not contain 0 are not NULL            *)

let S2N_CPW_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_CPW_COND_TAC =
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

let S2N_CPW_STEP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CPW_STEP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CPW_STEP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CPW_STEP_TAC: no decoding" in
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
                           failwith "S2N_CPW_STEP_TAC: unknown TLS variable")
              | None -> failwith "S2N_CPW_STEP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* Sub-reads at the same offset of two ranges with the same contents, the    *)
(* HMAC states and their contexts as functions of the 432 bytes of the       *)
(* struct (so that they survive memcpy), frozen to those bytes, and their    *)
(* monotonicity in the relations of AWS-LC's digest contexts.                *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_SUBREAD2 = prove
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

let S2N_CPW_READ_AS_BYTES = prove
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

let S2N_CPW_HMAC_COPY = prove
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
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CPW_SUBREAD2 THEN
    EXISTS_TAC `432` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_CPW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CPW_CTXS_COPY = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m st st' ictx ikctx octx
    okctx s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st',432)) s'
     ==> (s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s <=>
          s2n_hmac_ctxs_gcc13_O2 pc mdr m st' ictx ikctx octx okctx s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 432
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st' (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CPW_SUBREAD2 THEN
    EXISTS_TAC `432` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  REWRITE_TAC[S2N_CPW_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CPW_HMAC_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s0.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s0
     ==> !a s. read (memory :> bytes(a,432)) s =
               read (memory :> bytes(st,432)) s0
               ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m a ictx ikctx octx
                     okctx alg key msg s`,
  MESON_TAC[S2N_CPW_HMAC_COPY]);;

let S2N_CPW_CTXS_FROZEN = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m st ictx ikctx octx okctx
    s0.
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s0
     ==> !a s. read (memory :> bytes(a,432)) s =
               read (memory :> bytes(st,432)) s0
               ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m a ictx ikctx octx okctx
                     s`,
  MESON_TAC[S2N_CPW_CTXS_COPY]);;

let S2N_CPW_XOR_FROZEN = prove
 (`!(st:int64) s0.
     read (memory :> bytes(word_add st (word 240),128)) s0 = 0
     ==> !a s. read (memory :> bytes(a,432)) s =
               read (memory :> bytes(st,432)) s0
               ==> read (memory :> bytes(word_add a (word 240),128)) s = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `st:int64`; `432`; `240`; `128`;
                 `s:armstate`; `s0:armstate`] S2N_CPW_SUBREAD2) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CPW_HASH_MONO = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs
    s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     (!a cs. mdr m ctx a cs ==> mdr m' ctx a cs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_CPW_CTXS_MONO = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m m' st ictx ikctx octx okctx
    s.
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st ictx ikctx octx okctx s /\
     (!q a bs. MEM q [ictx; ikctx; octx; okctx] /\ mdr m q a bs
               ==> mdr m' q a bs)
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m' st ictx ikctx octx okctx s`,
  REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; MEM] THEN MESON_TAC[]);;

let S2N_CPW_HMAC_MONO4 = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st ictx ikctx octx
    okctx alg key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s /\
     (!a bs. mdr m ictx a bs ==> mdr m' ictx a bs) /\
     (!a bs. mdr m ikctx a bs ==> mdr m' ikctx a bs) /\
     (!a bs. mdr m octx a bs ==> mdr m' octx a bs) /\
     (!a bs. mdr m okctx a bs ==> mdr m' okctx a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx octx okctx alg
           key msg s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_CPW_CTXS_MONO THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[MEM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC S2N_CPW_HASH_MONO THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `r:bool` THEN MATCH_MP_TAC S2N_CPW_HASH_MONO THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_CPW_HASH_MONO THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_CPW_HASH_MONO THEN EXISTS_TAC `m:num` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CPW_HMAC_MONO = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st ictx ikctx octx
    okctx alg key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg key
       msg s /\
     (!q a bs. MEM q [ictx; ikctx; octx; okctx] /\ mdr m q a bs
               ==> mdr m' q a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st ictx ikctx octx okctx alg
           key msg s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CPW_HMAC_MONO4 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MEM]);;

(* ------------------------------------------------------------------------- *)
(* The bytes that memset zeroes, and zero sub-ranges.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_CPW_ZERO_SUB = prove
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

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC: the frames of the two calls of s2n_hmac_init and   *)
(* of the two calls of destroy_key composed.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_AWS_HMAC = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 c1 c2 c3 c4 d1 d2 d3 d4.
     s2n_hmac_frame mdr ko m [c1; c2; c3; c4] m1 /\
     s2n_hmac_frame mdr ko m1 [d1; d2; d3; d4] m2 /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     PAIRWISE (\p q. ~(p = q)) [c1; c2; c3; c4; d1; d2; d3; d4]
     ==> (!q a bs. ~MEM q [c1; c2; c3; c4; d1; d2; d3; d4] /\ mdr m q a bs
                   ==> mdr m2 q a bs) /\
         (!q a bs. MEM q [d1; d2; d3; d4] /\ mdr m q a bs
                   ==> mdr m1 q a bs) /\
         (!q a bs. MEM q [c1; c2; c3; c4] /\ mdr m1 q a bs
                   ==> mdr m2 q a bs) /\
         aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m`,
  REWRITE_TAC[s2n_hmac_frame; MEM; PAIRWISE; ALL; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN TRY STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_CPW_AWS_KEY1 = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m2 m3 cc1 ac1 cc2 ac2.
     aead_frame aeadv blkv cipv ko' m2 {ac1} {} {cc1} m3 /\
     ~(cipv m3 cc1 = NONE) /\ ~(aeadv m3 ac1 = NONE) /\
     ~(cipv m2 cc2 = NONE) /\ ~(aeadv m2 ac2 = NONE)
     ==> ~(cipv m3 cc2 = NONE) /\ ~(aeadv m3 ac2 = NONE)`,
  REWRITE_TAC[aead_frame; IN_SING; NOT_IN_EMPTY] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The callee s2n_hmac_init for the algorithm 0 and the empty key, for the   *)
(* stack pointer stackpointer + 208 of the calls; the setup of the goal.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_EMPTY_KEY = prove
 (`(!s. read (memory :> bytelist(word 0:int64,0)) s = []) /\
   (!(x:int64) n. nonoverlapping (word 0:int64,0) (x,n))`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  MESON_TAC[NONOVERLAPPING_TRIVIAL]);;

let S2N_CPW_HI_TH =
  S2N_CPW_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPW_STACK_NORM_CONV)
     (S2N_CPW_REBASE 208
       (REWRITE_RULE[S2N_CPW_EMPTY_KEY; ALL]
         (S2N_CPW_SPEC_RULE
           ["alg", `word 0:int32`; "key", `word 0:int64`;
            "klen", `word 0:int32`; "kb", `[]:byte list`]
           S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))));;

let S2N_CPW_FRAME_D = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 c1 c2 c3 c4
    d1 d2 d3 d4.
     s2n_hmac_frame mdr ko m [c1; c2; c3; c4] m1 /\
     PAIRWISE (\p q. ~(p = q)) [c1; c2; c3; c4; d1; d2; d3; d4]
     ==> (!q a bs. MEM q [d1; d2; d3; d4] /\ mdr m q a bs
                   ==> mdr m1 q a bs)`,
  REWRITE_TAC[s2n_hmac_frame; MEM; PAIRWISE; ALL] THEN MESON_TAC[]);;

let S2N_CPW_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `cs:int64`; `ra:int64`; `ci:int64`; `dk:int64`;
    `cc1:int64`; `ac1:int64`; `cc2:int64`; `ac2:int64`;
    `ictx1:int64`; `ikctx1:int64`; `octx1:int64`; `okctx1:int64`;
    `ictx2:int64`; `ikctx2:int64`; `octx2:int64`; `okctx2:int64`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1168 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mcf:int64`; `msf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `acf:int64`; `ccf:int64`;
    `sk:num`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              WORD_RULE `word_sub (word_add (x:int64) (word 1168))
                                  (word 960) = word_add x (word 208)`] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mcc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memcpy" (REWRITE_RULE[memcpy_contract] mcc) THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest);;

let S2N_CPW_PREP_TAC =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1168):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1168 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPW_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c at the state s (an assumption c s = v).      *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_VALUE asl c s =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = l) asl)))
  with Failure _ -> failwith "S2N_CPW_VALUE";;

let S2N_CPW_BYTES_READ a n s =
  vsubst [a,`a:int64`; n,`n:num`; s,`s:armstate`]
   `read (memory :> bytes(a:int64,n:num)) (s:armstate)`;;

let S2N_CPW_STATE_NUMBER w =
  match w with
    Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
      when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_CPW_STATE_NUMBER";;

(* ------------------------------------------------------------------------- *)
(* memcpy (of the 432 bytes of an HMAC state, whose contents are an          *)
(* assumption) and memset (of the 952 bytes, with the 48 bytes at 904 that   *)
(* stay zero) through the PLT.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_MEMCPY_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let src = S2N_CPW_VALUE asl `read X1:armstate->int64` s in
    let x = S2N_CPW_VALUE asl (rator(S2N_CPW_BYTES_READ src `432` s)) s in
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    S2N_CALL_TAC "memcpy" ex
     [`read X0 s`; `read X1 s`; `word 432:int64`; x; `read X30 s`] (k + 4));;

let S2N_CPW_MEMSET_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC "memset" ex
   [`read X0 s`; `read X1 s`; `word 952:int64`; `read X30 s`] (k + 4) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_CPW_ZERO_BYTES o
                REWRITE_RULE[WORD_ZX_0] o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),z)
        when z = `0` ->
        ASSUME_TAC(S2N_CPW_ADDR_RULE(MATCH_MP S2N_CPW_ZERO_SUB
          (CONJ th (ARITH_RULE `904 + 48 <= 952`))))
    | _ -> failwith "S2N_CPW_MEMSET_TAC");;

(* ------------------------------------------------------------------------- *)
(* s2n_hmac_init on a copy in the frame: the contexts of the copy from its   *)
(* frozen form (the second at the contents of AWS-LC's region after the      *)
(* first call), and the result frozen to the 432 bytes of the copy.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_IS_FROZEN name tm =
  match tm with
    Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
      Comb(Comb(Const("==>",_),_),c))))) ->
      (match strip_comb c with (Const(n,_),_) -> n = name | _ -> false)
  | _ -> false;;

let S2N_CPW_THAW_TAC name =
  W(fun (asl,w) ->
    let s = rand w in
    let fzs = filter (fun (_,th) -> S2N_CPW_IS_FROZEN name (concl th)) asl in
    let thaw (_,fz) =
      let v = rand(lhand(snd(strip_forall(concl fz)))) in
      let rds = filter (fun (_,th) ->
        match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),Const("memory",_)),
                 Comb(Const("bytes",_),Comb(Comb(Const(",",_),_),n)))),
            s')),v') -> s' = s && v' = v && n = `432`
        | _ -> false) asl in
      map (fun (_,rth) ->
        let a = lhand(rand(rand(rand(rator(lhand(concl rth)))))) in
        MP (SPECL [a; s] fz) rth) rds in
    MAP_EVERY ASSUME_TAC (flat (map thaw fzs)));;

let S2N_CPW_HI_TAC ex k =
  S2N_CPW_WFACT_TAC 1 THEN S2N_CPW_WFACT_TAC 3 THEN
  S2N_CPW_THAW_TAC "s2n_hmac_ctxs_gcc13_O2" THEN
  W(fun (asl,w) ->
    let s = rand w in
    let st = S2N_CPW_VALUE asl `read X0:armstate->int64` s in
    let first = (st = `word_add stackpointer (word 304):int64`) in
    let cx = if first then
               [`ictx1:int64`; `ikctx1:int64`; `octx1:int64`; `okctx1:int64`]
             else
               [`ictx2:int64`; `ikctx2:int64`; `octx2:int64`; `okctx2:int64`]
    in
    let mcur = S2N_CPW_VALUE asl
      (rator(S2N_CPW_BYTES_READ `ka:int64` `kl:num` s)) s in
    (* the contexts of the copy at the current contents of the region        *)
    (if mcur = `m:num` then ALL_TAC else
     let cth = snd(find (fun (_,th) ->
       match strip_comb(concl th) with
         (Const("s2n_hmac_ctxs_gcc13_O2",_),l) ->
           el 3 l = st && last l = s
       | _ -> false) asl) in
     let fr = snd(find (fun (_,th) ->
       match strip_comb(concl th) with
         (Const("s2n_hmac_frame",_),[_;_;m0;_;m1]) ->
           m0 = `m:num` && m1 = mcur
       | _ -> false) asl) in
     let pw = snd(find (fun (_,th) ->
       match strip_comb(concl th) with
         (Const("PAIRWISE",_),_) -> true
       | _ -> false) asl) in
     let mono = MATCH_MP S2N_CPW_FRAME_D (CONJ fr pw) in
     ASSUME_TAC(MATCH_MP S2N_CPW_CTXS_MONO (CONJ cth mono))) THEN
    S2N_CPW_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPW_HI_TH)
     (["st", st; "ictx", el 0 cx; "ikctx", el 1 cx; "octx", el 2 cx;
       "okctx", el 3 cx; "mds", `mds:num->int64`;
       "H", `H:num->byte list->byte list`; "HL", `HL:num->num`;
       "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
       "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
       "tga", `tga:int64`; "dif", `dif:int64`; "mdf", `mdf:int64`;
       "duf", `duf:int64`; "szf", `szf:int64`; "fnf", `fnf:int64`;
       "xff", `xff:int64`; "cpf", `cpf:int64`; "mmf", `mmf:int64`;
       "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
       "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
       "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
       "ev", `ev:num`]) k THEN
    REPEAT S2N_CPW_COND_TAC THEN
    W(fun (asl,w) ->
      let s' = rand w in
      let hth = snd(find (fun (_,th) ->
        match strip_comb(concl th) with
          (Const("s2n_hmac_state_gcc13_O2",_),l) -> last l = s'
        | _ -> false) asl) in
      let xl = S2N_CPW_BYTES_READ
                 (list_mk_icomb "word_add" [st; `word 240:int64`])
                 `128` s' in
      SUBGOAL_THEN (mk_eq(xl,`0`)) ASSUME_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun xth ->
        if lhand(concl xth) = xl
        then ASSUME_TAC(MATCH_MP S2N_CPW_XOR_FROZEN xth) else NO_TAC) THEN
      ASSUME_TAC(MATCH_MP S2N_CPW_HMAC_FROZEN hth) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl hth)) THEN
      ABBREV_TAC (mk_eq((if first then `y1:num` else `y2:num`),
                        S2N_CPW_BYTES_READ st `432` s'))));;

(* ------------------------------------------------------------------------- *)
(* The run of a path, and the case splits on the pointers of the chain to    *)
(* destroy_key (the guarded facts about them decided in the assumptions).    *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_RUN extra =
  let ex = S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_EXEC in
  S2N_CPW_RUN_TAC (S2N_CPW_STEP_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k);
      layout "plt_memcpy", S2N_CPW_MEMCPY_TAC ex;
      layout "plt_memset", S2N_CPW_MEMSET_TAC ex;
      layout "s2n_hmac_init", S2N_CPW_HI_TAC ex] @
     extra))
   [VAL_EQ_0];;
let S2N_CPW_SPLIT_TAC t =
  ASM_CASES_TAC t THEN
  FIRST_ASSUM(fun th ->
    if concl th = t then
      RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO th]) THEN ASSUME_TAC th
    else if concl th = mk_neg t then
      RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th]) THEN ASSUME_TAC th
    else NO_TAC) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  ASM_REWRITE_TAC[];;

(* The start of a path: the preserved registers, the HMAC states frozen to   *)
(* their bytes x1 and x2, and the copies in the frame not at address 0.      *)

let S2N_CPW_START_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_PCREL_MEMORY_TAC THEN
  MAP_EVERY (fun (k,v) ->
     FIRST_X_ASSUM(fun th ->
       match strip_comb(concl th) with
         (Const("s2n_hmac_ctxs_gcc13_O2",_),l)
           when el 3 l = mk_comb(`word_add (params:int64)`,
                                 mk_comb(`word:num->int64`,
                                         mk_small_numeral k)) ->
           ASSUME_TAC(MATCH_MP S2N_CPW_CTXS_FROZEN th)
       | _ -> NO_TAC) THEN
     ABBREV_TAC (mk_eq(v,S2N_CPW_BYTES_READ
       (mk_comb(`word_add (params:int64)`,
                mk_comb(`word:num->int64`,mk_small_numeral k)))
       `432` `s0:armstate`)))
   [40,`x1:num`; 472,`x2:num`] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `1168`; `304`] S2N_CPW_NONZERO) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `1168`; `736`] S2N_CPW_NONZERO) THEN
  REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the reset HMAC states and their zero xor_pads at the   *)
(* final state from their frozen forms, the objects of AWS-LC from the       *)
(* frames of the calls, the frame of the steps, and the final contents of    *)
(* AWS-LC's region as the witness.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_FIND asl p = snd(find (fun (_,th) -> p(concl th)) asl);;

let S2N_CPW_HEAD n tm =
  match strip_comb tm with (Const(c,_),_) -> c = n | _ -> false;;

let S2N_CPW_HMAC_END_TAC =
  W(fun (asl,w) ->
    let fr0 = S2N_CPW_FIND asl (fun t -> S2N_CPW_HEAD "s2n_hmac_frame" t &&
                                         el 2 (snd(strip_comb t)) = `m:num`) in
    let m1 = el 4 (snd(strip_comb(concl fr0))) in
    let fr1 = S2N_CPW_FIND asl (fun t -> S2N_CPW_HEAD "s2n_hmac_frame" t &&
                                         el 2 (snd(strip_comb t)) = m1) in
    let tie = S2N_CPW_FIND asl (fun t ->
      is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
           Comb(Var("ko",_),_)),_)),_) -> true
       | _ -> false)) in
    let pw = S2N_CPW_FIND asl (S2N_CPW_HEAD "PAIRWISE") in
    STRIP_ASSUME_TAC(MATCH_MP S2N_CPW_AWS_HMAC
      (CONJ fr0 (CONJ fr1 (CONJ tie pw)))));;

let S2N_CPW_STATE_END_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let mfin = S2N_CPW_VALUE asl
      (rator(S2N_CPW_BYTES_READ `ka:int64` `kl:num` s)) s in
    let sts = filter (fun (_,th) ->
      match strip_comb(concl th) with
        (Const("s2n_hmac_state_gcc13_O2",_),l) ->
          last l = s && (el 5 l = `word_add params (word 40):int64` ||
                         el 5 l = `word_add params (word 472):int64`)
      | _ -> false) asl in
    let monos = filter (fun (_,th) ->
      match concl th with
        Comb(Const("!",_),Abs(q,_)) ->
          (match snd(strip_forall(concl th)) with
             Comb(Comb(Const("==>",_),Comb(Comb(Const("/\\",_),
               Comb(Comb(Const("MEM",_),_),_)),_)),c) -> true
           | _ -> false)
      | _ -> false) asl in
    let lift (_,sth) =
      let m0 = el 4 (snd(strip_comb(concl sth))) in
      if m0 = mfin then [sth] else
      let cx = mk_list(map (fun i -> el i (snd(strip_comb(concl sth))))
                           [6;7;8;9],`:int64`) in
      let ok (_,mth) =
        match snd(strip_forall(concl mth)) with
          Comb(Comb(Const("==>",_),Comb(Comb(Const("/\\",_),
            Comb(Comb(Const("MEM",_),_),l)),
            Comb(Comb(Comb(Comb(_,m0'),_),_),_))),
            Comb(Comb(Comb(Comb(_,m1'),_),_),_)) ->
            l = cx && m0' = m0 && m1' = mfin
        | _ -> false in
      try [MATCH_MP S2N_CPW_HMAC_MONO (CONJ sth (snd(find ok monos)))]
      with Failure _ -> [] in
    MAP_EVERY ASSUME_TAC (flat(map lift sts)));;

let S2N_CPW_END_TAC =
  S2N_CPW_THAW_TAC "s2n_hmac_state_gcc13_O2" THEN S2N_CPW_THAW_TAC "=" THEN
  RULE_ASSUM_TAC S2N_CPW_ADDR_RULE THEN
  S2N_CPW_HMAC_END_TAC THEN S2N_CPW_STATE_END_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC else
    let w' = mk_conj(list_mk_conj mcjs,list_mk_conj ocjs) in
    GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
    CONJ_TAC THENL [S2N_CPW_FRAME_TAC; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The calls of destroy_key through the pointer dk (at which the run stops), *)
(* from its contract (an assumption) for the stack pointer of the call:      *)
(* its window is (stackpointer - sk + 176, sk + 32). The contexts of the     *)
(* key at the call are contexts of AWS-LC: at the first call from the        *)
(* frames of s2n_hmac_init, at the second from the frame of the first call.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_WINDOW = prove
 (`!(x:int64) sk.
     word_sub (word_add x (word 208)) (word(sk + 32)) =
     word_add (word_sub x (word sk)) (word 176)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CPW_CB_TH cth =
  let th0 = REWRITE_RULE[s2n_cpw_destroy_key_contract_gcc13_O2] cth in
  let vs = fst(strip_forall(concl th0)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let th1 = INST [`word_add stackpointer (word 208):int64`,spv]
                 (SPEC_ALL th0) in
  GENL (filter ((<>) spv) vs) (REWRITE_RULE[S2N_CPW_WINDOW] th1);;

let S2N_CPW_KEY2_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let mcur = S2N_CPW_VALUE asl
      (rator(S2N_CPW_BYTES_READ `ka:int64` `kl:num` s)) s in
    let f3 = S2N_CPW_FIND asl (fun t -> S2N_CPW_HEAD "aead_frame" t &&
                                        last(snd(strip_comb t)) = mcur) in
    let m2 = el 4 (snd(strip_comb(concl f3))) in
    let pre t = S2N_CPW_FIND asl (fun t' -> t' = t) in
    let c1 = pre (vsubst [mcur,`m3:num`]
                   `~((cipv:num->int64->C option) m3 cc1 = NONE)`)
    and a1 = pre (vsubst [mcur,`m3:num`]
                   `~((aeadv:num->int64->(num#byte list)option) m3 ac1 =
                      NONE)`) in
    let c2 = TAC_PROOF((asl,vsubst [m2,`m2:num`]
                    `~((cipv:num->int64->C option) m2 cc2 = NONE)`),
                   ASM_REWRITE_TAC[])
    and a2 = TAC_PROOF((asl,vsubst [m2,`m2:num`]
                    `~((aeadv:num->int64->(num#byte list)option) m2 ac2 =
                       NONE)`),
                   ASM_REWRITE_TAC[]) in
    STRIP_ASSUME_TAC(MATCH_MP S2N_CPW_AWS_KEY1
      (CONJ f3 (CONJ c1 (CONJ a1 (CONJ c2 a2))))));;

let S2N_CPW_CB_TAC ex =
  W(fun (asl,w) ->
    let s = rand w in
    let k = S2N_CPW_STATE_NUMBER w + 1 in
    let f = S2N_CPW_VALUE asl `read PC:armstate->int64` s in
    let key = S2N_CPW_VALUE asl `read X0:armstate->int64` s in
    let first = (key = `word_add params (word 8):int64`) in
    let cc,ac = if first then `cc1:int64`,`ac1:int64`
                else `cc2:int64`,`ac2:int64` in
    let cth = S2N_CPW_FIND asl (fun t ->
      match strip_comb t with
        (Const("s2n_cpw_destroy_key_contract_gcc13_O2",_),f'::_) -> f' = f
      | _ -> false) in
    (if first then S2N_CPW_HMAC_END_TAC else S2N_CPW_KEY2_TAC) THEN
    S2N_CPW_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                     S2N_CPW_CB_TH cth)
     ["key", key; "cc", cc; "ac", ac;
      "m", `read (memory :> bytes(ka,kl)) s`;
      "returnaddress", `read X30 s`] k);;

let S2N_CPW_RUN_CB =
  let ex = S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_EXEC in
  let rec drive n g =
    if n = 0 then failwith "S2N_CPW_RUN_CB: too many stops" else
    (S2N_CPW_RUN [] THEN
     W(fun (asl,w) ->
       let s = rand w in
       let pc = S2N_CPW_VALUE asl `read PC:armstate->int64` s in
       if is_var pc && not(pc = `returnaddress:int64`) then
         S2N_CPW_CB_TAC ex THEN drive (n - 1)
       else ALL_TAC)) g in
  drive 3;;

let S2N_CPW_AWS_KEYS2 = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m2 m3 m4 cc1 ac1 cc2 ac2.
     aead_frame aeadv blkv cipv ko' m2 {ac1} {} {cc1} m3 /\
     aead_frame aeadv blkv cipv ko' m3 {ac2} {} {cc2} m4 /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m /\
     ~(cipv m3 cc1 = NONE) /\ ~(aeadv m3 ac1 = NONE) /\
     ~(cipv m4 cc2 = NONE) /\ ~(aeadv m4 ac2 = NONE)
     ==> mdr m4 = mdr m2 /\
         (!p. ~(p = ac1) /\ ~(p = ac2) ==> aeadv m4 p = aeadv m p) /\
         blkv m4 = blkv m /\
         (!p. ~(p = cc1) /\ ~(p = cc2) ==> cipv m4 p = cipv m p) /\
         ~(cipv m4 cc1 = NONE) /\ ~(aeadv m4 ac1 = NONE) /\
         ~(cipv m4 cc2 = NONE) /\ ~(aeadv m4 ac2 = NONE)`,
  REWRITE_TAC[aead_frame; IN_SING; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let S2N_CPW_CB_END_TAC =
  S2N_CPW_THAW_TAC "s2n_hmac_state_gcc13_O2" THEN S2N_CPW_THAW_TAC "=" THEN
  RULE_ASSUM_TAC S2N_CPW_ADDR_RULE THEN
  W(fun (asl,w) ->
    let s = rand w in
    let m4 = S2N_CPW_VALUE asl
      (rator(S2N_CPW_BYTES_READ `ka:int64` `kl:num` s)) s in
    let f4 = S2N_CPW_FIND asl (fun t -> S2N_CPW_HEAD "aead_frame" t &&
                                        last(snd(strip_comb t)) = m4) in
    let m3 = el 4 (snd(strip_comb(concl f4))) in
    let f3 = S2N_CPW_FIND asl (fun t -> S2N_CPW_HEAD "aead_frame" t &&
                                        last(snd(strip_comb t)) = m3) in
    let m2 = el 4 (snd(strip_comb(concl f3))) in
    let tie = S2N_CPW_FIND asl (fun t ->
      is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
           Comb(Var("ko'",_),_)),_)),_) -> true
       | _ -> false)) in
    let pre t = S2N_CPW_FIND asl (fun t' -> t' = t) in
    let ins = vsubst [m2,`m2:num`; m3,`m3:num`; m4,`m4:num`] in
    let hs = map (fun t -> pre(ins t))
      [`(aeadv:num->int64->(num#byte list)option) m2 = aeadv m`;
       `(blkv:num->int64->num option) m2 = blkv m`;
       `(cipv:num->int64->C option) m2 = cipv m`;
       `~((cipv:num->int64->C option) m3 cc1 = NONE)`;
       `~((aeadv:num->int64->(num#byte list)option) m3 ac1 = NONE)`;
       `~((cipv:num->int64->C option) m4 cc2 = NONE)`;
       `~((aeadv:num->int64->(num#byte list)option) m4 ac2 = NONE)`] in
    let kth = MATCH_MP S2N_CPW_AWS_KEYS2
      (end_itlist CONJ (f3::f4::tie::hs)) in
    let e = CONJUNCT1 kth in
    let mono3 = map (fun (_,th) -> REWRITE_RULE[GSYM e] th)
      (filter (fun (_,th) ->
         match snd(strip_forall(concl th)) with
           Comb(Comb(Const("==>",_),_),Comb(Comb(Comb(Comb(_,m'),_),_),_)) ->
             is_forall(concl th) && m' = m2 &&
             (match concl th with
                Comb(Const("!",_),Abs(q,_)) -> type_of q = `:int64`
              | _ -> false)
         | _ -> false) asl) in
    let mono2 = TAC_PROOF((asl,vsubst [m2,`m2:num`; m4,`m4:num`]
      `!q a bs. MEM q [ictx2; ikctx2; octx2; okctx2] /\
                (mdr:num->int64->num->byte list->bool) m2 q a bs
                ==> mdr m4 q a bs`),
      REWRITE_TAC[e] THEN MESON_TAC[]) in
    STRIP_ASSUME_TAC kth THEN MAP_EVERY ASSUME_TAC (mono2::mono3)) THEN
  S2N_CPW_STATE_END_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC else
    let w' = mk_conj(list_mk_conj mcjs,list_mk_conj ocjs) in
    GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
    CONJ_TAC THENL [S2N_CPW_FRAME_TAC; ALL_TAC]) THEN
  W(fun (asl,w) -> EXISTS_TAC (lhand(fst(dest_conj(snd(dest_exists w)))))) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The paths without and with the calls of destroy_key.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CPW_NOCB_TAC =
  S2N_CPW_START_TAC THEN S2N_CPW_RUN [] THEN S2N_CPW_END_TAC THEN
  W(fun (asl,w) ->
    EXISTS_TAC (lhand(fst(dest_conj(snd(dest_exists w)))))) THEN
  ASM_REWRITE_TAC[];;

let S2N_CPW_CB_PATH_TAC =
  S2N_CPW_START_TAC THEN
  MP_TAC(SPECL [`params:int64`; `952`; `8`] S2N_CPW_NONZERO) THEN
  MP_TAC(SPECL [`params:int64`; `952`; `24`] S2N_CPW_NONZERO) THEN
  REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; DISCH_TAC] THEN
  S2N_CPW_RUN_CB THEN S2N_CPW_CB_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CPW_SETUP_TAC THEN
  ASM_CASES_TAC `params:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL params: the error report *)
    S2N_CPW_PREP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_CPW_RUN [] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CPW_PREP_TAC THEN
  S2N_CPW_SPLIT_TAC `cs:int64 = word 0` THENL
   [S2N_CPW_NOCB_TAC; ALL_TAC] THEN
  S2N_CPW_SPLIT_TAC `ra:int64 = word 0` THENL
   [S2N_CPW_NOCB_TAC; ALL_TAC] THEN
  S2N_CPW_SPLIT_TAC `ci:int64 = word 0` THENL
   [S2N_CPW_NOCB_TAC; ALL_TAC] THEN
  S2N_CPW_SPLIT_TAC `dk:int64 = word 0` THENL
   [S2N_CPW_NOCB_TAC; S2N_CPW_CB_PATH_TAC]);;
