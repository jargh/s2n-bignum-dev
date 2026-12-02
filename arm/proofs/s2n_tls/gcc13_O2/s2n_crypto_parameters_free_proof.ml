(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_crypto_parameters_free_spec.ml: splits on pp  *)
(* and on p being NULL (the return of 0), then the calls of s2n_hmac_free    *)
(* and s2n_session_key_free (with their theorems, on the live block of the   *)
(* struct, which the snapshot of the allocator does not record, since it is  *)
(* not live after the call; the theorem of s2n_session_key_free proved, with *)
(* the AEAD decoders' type of other objects instantiated) and the call of    *)
(* s2n_free_object through the heap (utils/alloc_call.ml). The objects of    *)
(* AWS-LC go through the frames of the calls and the ties of the decoders    *)
(* (S2N_CPF_AWS_END). The helpers are copies of those of                     *)
(* s2n_prf_free_proof.ml, with the prefix of this file.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_crypto_parameters_free"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero bytes, and the fields of a blob.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_ZERO_SUB = prove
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

let S2N_CPF_ZERO_WORDS = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CPF_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_CPF_WORD64_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes64 a) s = word 0 <=>
                 read (memory :> bytes(a,8)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
           READ_BYTES_BOUND]);;

let S2N_CPF_WORD32_ZERO = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s = word 0 <=>
                 read (memory :> bytes(a,4)) s = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes32; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_32] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
           READ_BYTES_BOUND]);;

let S2N_CPF_BYTES64_OF_32 = prove
 (`!(a:int64) s.
     read (memory :> bytes32 a) s = word 0 /\
     read (memory :> bytes32(word_add a (word 4))) s = word 0
     ==> read (memory :> bytes64 a) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CPF_WORD64_ZERO; S2N_CPF_WORD32_ZERO] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `8 = 4 + 4`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN SIMP_TAC[] THEN ARITH_TAC);;

let S2N_CPF_SPLIT64 = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s = word 0
     ==> read (memory :> bytes32 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 4))) s = word 0 /\
         read (memory :> bytes8 a) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CPF_WORD64_ZERO] THEN DISCH_TAC THEN
  let w32 = CONJUNCT1(CONJUNCT2 S2N_CPF_ZERO_WORDS)
  and w8 = CONJUNCT2(CONJUNCT2 S2N_CPF_ZERO_WORDS) in
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `4`; `s:armstate`] w32) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `0`; `s:armstate`] w8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_CPF_SP_POP = prove
 (`!(x:int64) k. word_add (word_sub x (word k)) (word k) = x`,
  CONV_TAC WORD_RULE);;


(* ------------------------------------------------------------------------- *)
(* Frames, stack windows, calls of functions in the image and runs (as in    *)
(* s2n_conn_update_handshake_hashes_proof.ml and                             *)
(* s2n_handshake_hashes_free_proof.ml, whose helpers these are copies        *)
(* of, with STEP_TAC a copy of S2N_RUN_TAC of common.ml that stops when      *)
(* the goal is no longer one of the simulation).                             *)
(* ------------------------------------------------------------------------- *)


let S2N_CPF_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CPF_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CPF_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CPF_CONTAINED_TAC");;

let S2N_CPF_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CPF_CONTAINED_TAC in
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

let S2N_CPF_SUBSUMED_TAC =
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
      | _ -> S2N_CPF_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CPF_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CPF_SUBSUMED_TAC;;

(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), its stack window put in the form word_sub (word_add             *)
(* stackpointer (word j)) (word sk) or word_sub stackpointer (word sk).      *)

let S2N_CPF_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_CPF_STACK_NORM_CONV =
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

let S2N_CPF_STACK_BOUND = prove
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

let S2N_CPF_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_CPF_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_CPF_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_CPF_PC_COND g then
          (S2N_CPF_PC_TAC ths THEN
           (fun g' -> if S2N_CPF_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

let S2N_CPF_REDUCE_CONV =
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

let S2N_CPF_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_CPF_REDUCE_CONV th1) in
  GENL rest th2;;

let S2N_CPF_WFACT_TAC n =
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

let S2N_CPF_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_CPF_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CPF_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CPF_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CPF_SIM_TAC: subth vars do not match ilist0" in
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
              print_string "S2N_CPF_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CPF_SIM_TAC: a precondition left")));;

(* The addresses of the fields of states in the form hs + k                  *)

let S2N_CPF_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)

(* Sub-reads of a range of memory, and the frame of a hash state: it         *)
(* depends only on the 40 bytes of its fields (as in                         *)
(* s2n_conn_update_handshake_hashes_proof.ml).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_SUBREAD = prove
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

let S2N_CPF_SUBREADS = prove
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
  MATCH_MP_TAC S2N_CPF_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_CPF_STATE_FRAME = prove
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
             `s':armstate`] S2N_CPF_SUBREADS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]))
   [0; 8; 12; 16; 32]);;

(* Addresses inside a region that does not contain 0 are not NULL            *)

let S2N_CPF_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The cases of a conditional assumption: rewritten by its condition (or     *)
(* the negation) if that is an assumption, otherwise split.                  *)

let S2N_CPF_COND_TAC =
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

let S2N_CPF_STEP_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),Var(sn,_))
        when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CPF_STEP_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_CPF_STEP_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_CPF_STEP_TAC: no decoding" in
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
                           failwith "S2N_CPF_STEP_TAC: unknown TLS variable")
              | None -> failwith "S2N_CPF_STEP_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let S2N_CPF_FRAME_SPLIT_CONV =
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

let S2N_CPF_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CPF_FRAME_SPLIT_CONV tm in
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

let S2N_CPF_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CPF_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_CPF_SNAPSHOT_TAC sv =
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

let S2N_CPF_SIDE_TAC =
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

let S2N_CPF_SNAPSHOT_FRAME_TAC =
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
      | _ -> failwith "S2N_CPF_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CPF_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CPF_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The frame at the end: the frame of the steps since the snapshot subsumed  *)
(* by the frame of the statement, with the stack ranges contained in its     *)
(* stack region (S2N_CPF_CONTAINED_TAC) and the ranges in owned regions.     *)

let S2N_CPF_ALLOC_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_CPF_CONTAINED_TAC) in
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

let S2N_CPF_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CPF_ALLOC_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(* ALLOC_REBASE_TAC of utils/alloc_call.ml with the subsumption tactic of    *)
(* this file, which also places the stack windows of the earlier calls of    *)
(* functions in the image (S2N_CPF_CONTAINED_TAC)                            *)

let S2N_CPF_REBASE_FRAME_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = S2N_CPF_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CPF_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_CPF_SUB_TAC (execth,subth) =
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
    S2N_CPF_IDEMPOT_TAC THEN
    S2N_CPF_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CPF_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CPF_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CPF_REBASE_FRAME_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CPF_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


let S2N_CPF_ALLOC_FINAL_TAC sv =
  S2N_CPF_IDEMPOT_TAC THEN
  S2N_CPF_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = S2N_CPF_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CPF_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CPF_READ_BYTES_0 = prove
 (`!(a:int64) s. read (memory :> bytes(a,0)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL]);;


let S2N_CPF_LIVE_FREE = prove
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


let S2N_CPF_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_CPF_LIVE_APART = prove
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
                 `(p:int64,n:num)`; `x:int64#num`] S2N_CPF_PAIRWISE_MEM) THEN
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

let S2N_CPF_APART_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ALL (nonoverlapping (p,n)) (live(free h p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `p:int64`] S2N_CPF_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `p:int64`; `n:num`;
                `(live:H->(int64#num)list) ((free:H->int64->H) h p)`]
               S2N_CPF_LIVE_APART) THEN
  ASM_REWRITE_TAC[MEM_FILTER] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  MESON_TAC[]);;

(* A part of a block in the owned regions is in them                         *)

let S2N_CPF_EX_CONTAINED_SUB = prove
 (`!(l:(int64#num)list) a n b m.
     EX (contained (a,n)) l /\ contained (b,m) (a,n)
     ==> EX (contained (b,m)) l`,
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The objects of AWS-LC: the contexts of the second HMAC state after the    *)
(* first s2n_hmac_free, the contexts of the second key after the first       *)
(* s2n_session_key_free, and the frames of the four calls composed.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_IMP_CONJ = TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;;

let S2N_CPF_CTXS2 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) m m1 c1 c2 c3 c4
    d1 d2 d3 d4.
     s2n_hmac_frame mdr ko m [c1; c2; c3; c4] m1 /\
     PAIRWISE (\x y. ~(x = y)) [c1; c2; c3; c4; d1; d2; d3; d4] /\
     mdr m d1 0 [] /\ mdr m d2 0 [] /\ mdr m d3 0 [] /\ mdr m d4 0 []
     ==> mdr m1 d1 0 [] /\ mdr m1 d2 0 [] /\ mdr m1 d3 0 [] /\
         mdr m1 d4 0 []`,
  REWRITE_TAC[s2n_hmac_frame; MEM; PAIRWISE; ALL] THEN MESON_TAC[]);;

let S2N_CPF_AWS_HF = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1 m2 l1 l2.
     s2n_hmac_frame mdr ko m l1 m1 /\ s2n_hmac_frame mdr ko m1 l2 m2 /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m`,
  REWRITE_TAC[s2n_hmac_frame] THEN MESON_TAC[]);;

let S2N_CPF_KEY2 = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m2 m3 cc1 ac1 cc2 ac2.
     aead_frame aeadv blkv cipv ko' m2 {ac1} {ac1} {cc1} m3 /\
     aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m /\
     (~(cc1 = word 0) ==> ~(cc1 = cc2)) /\
     (~(ac1 = word 0) ==> ~(ac1 = ac2)) /\
     (~(cc2 = word 0) ==> ~(cipv m cc2 = NONE)) /\
     (~(ac2 = word 0) ==> ~(aeadv m ac2 = NONE)) /\
     (~(ac2 = word 0) ==> ~(blkv m ac2 = NONE))
     ==> (~(cc2 = word 0) ==> ~(cipv m3 cc2 = NONE)) /\
         (~(ac2 = word 0)
          ==> ~(aeadv m3 ac2 = NONE) /\ ~(blkv m3 ac2 = NONE))`,
  REWRITE_TAC[aead_frame; IN_SING] THEN MESON_TAC[]);;

let S2N_CPF_AWS_END = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) m m1 m2 m3 m4 cc1 ac1 cc2 ac2
    c1 c2 c3 c4 d1 d2 d3 d4.
     s2n_hmac_frame mdr ko m [c1; c2; c3; c4] m1 /\
     s2n_hmac_frame mdr ko m1 [d1; d2; d3; d4] m2 /\
     aeadv m2 = aeadv m /\ blkv m2 = blkv m /\ cipv m2 = cipv m /\
     aead_frame aeadv blkv cipv ko' m2 {ac1} {ac1} {cc1} m3 /\
     aead_frame aeadv blkv cipv ko' m3 {ac2} {ac2} {cc2} m4 /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     (~(cc1 = word 0) ==> ~(cc1 = cc2)) /\
     (~(ac1 = word 0) ==> ~(ac1 = ac2)) /\
     (~(cc1 = word 0) ==> cipv m3 cc1 = NONE) /\
     (~(ac1 = word 0) ==> aeadv m3 ac1 = NONE /\ blkv m3 ac1 = NONE) /\
     (~(cc2 = word 0) ==> cipv m4 cc2 = NONE) /\
     (~(ac2 = word 0) ==> aeadv m4 ac2 = NONE /\ blkv m4 ac2 = NONE)
     ==> (!q a bs.
            ~MEM q [c1; c2; c3; c4; d1; d2; d3; d4] /\ mdr m q a bs
            ==> mdr m4 q a bs) /\
         (!x. ~(x = ac1) /\ ~(x = ac2)
              ==> aeadv m4 x = aeadv m x /\ blkv m4 x = blkv m x) /\
         (!x. ~(x = cc1) /\ ~(x = cc2) ==> cipv m4 x = cipv m x) /\
         (~(cc1 = word 0) ==> cipv m4 cc1 = NONE) /\
         (~(cc2 = word 0) ==> cipv m4 cc2 = NONE) /\
         (~(ac1 = word 0) ==> aeadv m4 ac1 = NONE /\ blkv m4 ac1 = NONE) /\
         (~(ac2 = word 0) ==> aeadv m4 ac2 = NONE /\ blkv m4 ac2 = NONE)`,
  REWRITE_TAC[s2n_hmac_frame; aead_frame; IN_SING; MEM; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRY(CONJ_TAC) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The callees for the stack pointer stackpointer + 112 of the calls: the    *)
(* theorem of s2n_hmac_free (its precondition about the contexts unfolded),  *)
(* that of s2n_session_key_free with the AEAD decoders of type L for their   *)
(* other objects, and that of s2n_free_object for the size 952.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_HF_TH =
  S2N_CPF_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPF_STACK_NORM_CONV)
     (S2N_CPF_REBASE 112
       (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2]
         S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_CPF_SKF_TH =
  S2N_CPF_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPF_STACK_NORM_CONV)
     (S2N_CPF_REBASE 112
       (INST_TYPE [`:L`,`:K`]
         S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_CPF_FO_TH =
  S2N_CPF_ADDR_RULE
   (CONV_RULE(ONCE_DEPTH_CONV S2N_CPF_STACK_NORM_CONV)
     (S2N_CPF_SPEC_RULE
       ["size", `word 952:int32`; "ini", `word 1:byte`;
        "stackpointer", `word_add stackpointer (word 112):int64`]
       S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_CPF_VALUE asl c s =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhand(concl th) = l) asl)))
  with Failure _ -> failwith "S2N_CPF_VALUE";;

let S2N_CPF_KA s =
  vsubst [s,`s:armstate`] `read (memory :> bytes(ka:int64,kl:num))`;;

let S2N_CPF_FIND asl p = snd(find (fun (_,th) -> p(concl th)) asl);;

let S2N_CPF_HEAD n tm =
  match strip_comb tm with (Const(c,_),_) -> c = n | _ -> false;;

let S2N_CPF_HF_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let st = S2N_CPF_VALUE asl `read X0:armstate->int64` s in
    let first = (st = `word_add p (word 40):int64`) in
    let cx = if first then
               [`ictx1:int64`; `ikctx1:int64`; `octx1:int64`; `okctx1:int64`]
             else
               [`ictx2:int64`; `ikctx2:int64`; `octx2:int64`; `okctx2:int64`]
    in
    let mcur = S2N_CPF_VALUE asl (S2N_CPF_KA s) s in
    (if first then ALL_TAC else
     let fr = S2N_CPF_FIND asl (fun t -> S2N_CPF_HEAD "s2n_hmac_frame" t &&
                                         last(snd(strip_comb t)) = mcur) in
     let pw = S2N_CPF_FIND asl (S2N_CPF_HEAD "PAIRWISE") in
     let rel c = S2N_CPF_FIND asl (fun t ->
       t = list_mk_comb(`mdr:num->int64->num->byte list->bool`,
                        [`m:num`; c; `0`; `[]:byte list`])) in
     STRIP_ASSUME_TAC(MATCH_MP S2N_CPF_CTXS2
       (end_itlist CONJ (fr::pw::map rel cx)))) THEN
    S2N_CPF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPF_HF_TH)
     ["st", st; "ictx", el 0 cx; "ikctx", el 1 cx; "octx", el 2 cx;
      "okctx", el 3 cx; "m", mcur; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "fcf", `fcf:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    REPEAT S2N_CPF_COND_TAC);;

let S2N_CPF_SKF_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let key = S2N_CPF_VALUE asl `read X0:armstate->int64` s in
    let first = (key = `word_add p (word 8):int64`) in
    let cc,ac = if first then `cc1:int64`,`ac1:int64`
                else `cc2:int64`,`ac2:int64` in
    let mcur = S2N_CPF_VALUE asl (S2N_CPF_KA s) s in
    (if first then
       let fr1 = S2N_CPF_FIND asl (fun t -> S2N_CPF_HEAD "s2n_hmac_frame" t &&
                                            last(snd(strip_comb t)) = mcur) in
       let m1 = el 2 (snd(strip_comb(concl fr1))) in
       let fr0 = S2N_CPF_FIND asl (fun t -> S2N_CPF_HEAD "s2n_hmac_frame" t &&
                                            last(snd(strip_comb t)) = m1) in
       let tie = S2N_CPF_FIND asl (fun t ->
         is_forall t &&
         (match snd(strip_forall t) with
            Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
              Comb(Var("ko",_),_)),_)),_) -> true
          | _ -> false)) in
       STRIP_ASSUME_TAC(MATCH_MP S2N_CPF_AWS_HF
         (CONJ fr0 (CONJ fr1 tie))) THEN
       SUBGOAL_THEN
        `~(ac1:int64 = word 0)
         ==> ~((aeadv:num->int64->(num#byte list)option) m ac1 = NONE) /\
             ~((blkv:num->int64->num option) m ac1 = NONE)`
       ASSUME_TAC THENL
        [DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[];
         ALL_TAC]
     else
       let f3 = S2N_CPF_FIND asl (fun t -> S2N_CPF_HEAD "aead_frame" t &&
                                           last(snd(strip_comb t)) = mcur) in
       let m2 = el 4 (snd(strip_comb(concl f3))) in
       let eqs = map (fun t -> S2N_CPF_FIND asl (fun t' -> t' = t))
         (map (vsubst [m2,`m2:num`])
           [`(aeadv:num->int64->(num#byte list)option) m2 = aeadv m`;
            `(blkv:num->int64->num option) m2 = blkv m`;
            `(cipv:num->int64->C option) m2 = cipv m`]) in
       let pres = map (fun t -> S2N_CPF_FIND asl (fun t' -> t' = t))
          [`~(cc1:int64 = word 0) ==> ~(cc1 = cc2)`;
           `~(ac1:int64 = word 0) ==> ~(ac1 = ac2)`;
           `~(cc2:int64 = word 0) ==>
            ~((cipv:num->int64->C option) m cc2 = NONE)`;
           `~(ac2:int64 = word 0) ==>
            ~((aeadv:num->int64->(num#byte list)option) m ac2 = NONE)`;
           `~(ac2:int64 = word 0) ==>
            ~((blkv:num->int64->num option) m ac2 = NONE)`] in
       STRIP_ASSUME_TAC(MATCH_MP S2N_CPF_KEY2
         (end_itlist CONJ (f3::eqs @ pres)))) THEN
    S2N_CPF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPF_SKF_TH)
     ["key", key; "cc", cc; "ac", ac; "m", mcur; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "cff", `cff:int64`; "aff", `aff:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "aeadv", `aeadv:num->int64->(num#byte list)option`;
      "blkv", `blkv:num->int64->num option`;
      "cipv", `cipv:num->int64->C option`; "ko", `ko':num->L`;
      "ea", `ea:int64`; "el", `el:num`; "ev", `ev:num`] k);;

let S2N_CPF_FO_TAC ex k =
  S2N_CPF_WFACT_TAC 1 THEN
  S2N_CPF_SUB_TAC (ex,S2N_CPF_FO_TH)
   [`pp:int64`; `p:int64`; `h:H`;
    `cont:int64#num->num`; `(free:H->int64->H) h p`; `pc:num`;
    `read X30 s`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k THEN
  REPEAT S2N_CPF_COND_TAC;;

(* ------------------------------------------------------------------------- *)
(* The paths of the function, as in s2n_prf_free_proof.ml.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_RUN extra =
  let ex = S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_EXEC in
  S2N_CPF_RUN_TAC (S2N_CPF_STEP_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k)] @
     extra))
   [VAL_EQ_0];;

let S2N_CPF_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 144):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 144 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CPF_STACK_BOUND THEN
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
  S2N_CPF_SNAPSHOT_TAC `s0:armstate`;;

let S2N_CPF_FINAL_TAC =
  W(fun (asl,w) -> S2N_CPF_ALLOC_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

let S2N_CPF_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`pp:int64`; `p:int64`; `cc1:int64`; `ac1:int64`; `cc2:int64`;
    `ac2:int64`; `ictx1:int64`; `ikctx1:int64`; `octx1:int64`;
    `okctx1:int64`; `ictx2:int64`; `ikctx2:int64`; `octx2:int64`;
    `okctx2:int64`; `m:num`; `h:H`; `cont:int64#num->num`; `h':H`;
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
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* ------------------------------------------------------------------------- *)
(* The end of the path that frees: the objects of AWS-LC from the frames of  *)
(* the four calls (S2N_CPF_AWS_END) and the final contents as the witness.   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPF_AWS_END_TAC =
  W(fun (asl,w) ->
    let afs = filter (fun (_,th) -> S2N_CPF_HEAD "aead_frame" (concl th)) asl
    and hfs = filter (fun (_,th) -> S2N_CPF_HEAD "s2n_hmac_frame" (concl th))
                     asl in
    let arg i th = el i (snd(strip_comb(concl th))) in
    let f1 = snd(find (fun (_,th) -> arg 2 th = `m:num`) hfs) in
    let m1 = arg 4 f1 in
    let f2 = snd(find (fun (_,th) -> arg 2 th = m1) hfs) in
    let m2 = arg 4 f2 in
    let f3 = snd(find (fun (_,th) -> arg 4 th = m2) afs) in
    let m3 = arg 8 f3 in
    let f4 = snd(find (fun (_,th) -> arg 4 th = m3) afs) in
    let m4 = arg 8 f4 in
    let pre t = S2N_CPF_FIND asl (fun t' -> t' = t) in
    let ins = vsubst [m2,`m2:num`; m3,`m3:num`; m4,`m4:num`] in
    let tie = S2N_CPF_FIND asl (fun t ->
      is_forall t &&
      (match snd(strip_forall t) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
           Comb(Var("ko'",_),_)),_)),_) -> true
       | _ -> false)) in
    let hs1 = map (fun t -> pre(ins t))
      [`(aeadv:num->int64->(num#byte list)option) m2 = aeadv m`;
       `(blkv:num->int64->num option) m2 = blkv m`;
       `(cipv:num->int64->C option) m2 = cipv m`]
    and hs2 = map (fun t -> pre(ins t))
      [`~(cc1:int64 = word 0) ==> ~(cc1 = cc2)`;
       `~(ac1:int64 = word 0) ==> ~(ac1 = ac2)`;
       `~(cc1:int64 = word 0) ==> (cipv:num->int64->C option) m3 cc1 = NONE`;
       `~(ac1:int64 = word 0)
        ==> (aeadv:num->int64->(num#byte list)option) m3 ac1 = NONE /\
            (blkv:num->int64->num option) m3 ac1 = NONE`;
       `~(cc2:int64 = word 0) ==> (cipv:num->int64->C option) m4 cc2 = NONE`;
       `~(ac2:int64 = word 0)
        ==> (aeadv:num->int64->(num#byte list)option) m4 ac2 = NONE /\
            (blkv:num->int64->num option) m4 ac2 = NONE`] in
    let th = MATCH_MP S2N_CPF_AWS_END
      (end_itlist CONJ ([f1; f2] @ hs1 @ [f3; f4; tie] @ hs2)) in
    let ths = CONJUNCTS th @ CONJUNCTS(REWRITE_RULE[S2N_CPF_IMP_CONJ] th) in
    EXISTS_TAC m4 THEN REPEAT CONJ_TAC THEN
    FIRST (REFL_TAC :: FIRST_ASSUM ACCEPT_TAC :: map MATCH_ACCEPT_TAC ths));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_EXEC in
  (* The state h' after the call, from the case assumptions ths              *)
  let state ths =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `h':H`) o REWRITE_RULE ths) in
  S2N_CPF_MAIN_SETUP_TAC THEN
  (* A NULL pp: the result 0                                                 *)
  ASM_CASES_TAC `pp:int64 = word 0` THENL
   [state[ASSUME `pp:int64 = word 0`] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_CPF_PREP_TAC THEN S2N_CPF_RUN [] THEN S2N_CPF_FINAL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(pp:int64 = word 0)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(pp:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(pp:int64 = word 0)`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  (* A NULL p: the result 0                                                  *)
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [state[ASSUME `p:int64 = word 0`] THEN
    REWRITE_TAC[ASSUME `p:int64 = word 0`] THEN
    S2N_CPF_PREP_TAC THEN S2N_CPF_RUN [] THEN S2N_CPF_FINAL_TAC;
    ALL_TAC] THEN
  (* The HMAC states, the keys and the struct are freed                      *)
  state[ASSUME `~(pp:int64 = word 0)`; ASSUME `~(p:int64 = word 0)`] THEN
  REWRITE_TAC[ASSUME `~(p:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(pp:int64 = word 0) /\ ~(p:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[S2N_CPF_IMP_CONJ] THEN STRIP_TAC THEN
  S2N_CPF_PREP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`] S2N_CPF_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRY DISJ2_TAC THEN EXISTS_TAC `952` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`; `952`]
               S2N_CPF_APART_FREE) THEN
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
                   S2N_CPF_EX_CONTAINED_SUB) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
       REWRITE_TAC[WORD_RULE `word_sub (word_add (p:int64) x) p = x`] THEN
       CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;
       DISCH_TAC])
   [8,16; 24,16; 64,200; 496,200] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if S2N_CPF_HEAD "s2n_hmac_ctxs_gcc13_O2" (concl th) then
      STRIP_ASSUME_TAC(S2N_CPF_ADDR_RULE
        (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2] th))
    else NO_TAC)) THEN
  SUBGOAL_THEN `~(word_add p (word 8):int64 = word 0) /\
                ~(word_add p (word 24):int64 = word 0) /\
                ~(word_add p (word 40):int64 = word 0) /\
                ~(word_add p (word 472):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CPF_NONZERO THEN
    EXISTS_TAC `952` THEN CONV_TAC NUM_REDUCE_CONV THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  S2N_CPF_RUN
   [layout "s2n_hmac_free", S2N_CPF_HF_TAC ex;
    layout "s2n_session_key_free", S2N_CPF_SKF_TAC ex;
    layout "s2n_free_object", S2N_CPF_FO_TAC ex] THEN
  S2N_CPF_FINAL_TAC THEN S2N_CPF_AWS_END_TAC);;
