(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_conn_update_required_handshake_hashes_spec.ml. The paths are split    *)
(* before the simulation by the NULL pointers, the protocol version (above   *)
(* 34, 34, 33, from 30 to 32, up to 29), the NULL configuration, the type of *)
(* client authentication and the message type, and the PRF (above 8, or each *)
(* value from 0 to 8, so that the byte that is set to 1 has a known          *)
(* address). The branches on the version and on the types (CMP and CCMP) are *)
(* resolved with instances of S2N_WORD_HI_LEMMA, and the stores of 8 and 2   *)
(* bytes into the array are split into its bytes (S2N_CURH_BYTES_TAC), the   *)
(* zeros right after they are stored.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_required_handshake_hashes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_conn_update_required_handshake_hashes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk (the stack bound of the AWS-LC          *)
(* functions), as in the stack regions (as in s2n_hash_copy_proof.ml), and   *)
(* the leaves of a frame with it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CURH_CONTAINED_TAC =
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
        if ba <> bb then failwith "S2N_CURH_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_CURH_CONTAINED_TAC" else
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
    | _ -> failwith "S2N_CURH_CONTAINED_TAC");;

let S2N_CURH_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_CURH_CONTAINED_TAC in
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
(* assumption) and R subsumed by the frame of the statement.                 *)

let S2N_CURH_SUBSUMED_TAC =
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
      | _ -> S2N_CURH_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CURH_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_CURH_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CURH_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_CURH_PC_TAC (ths1,ths2) =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths1 THEN ASM_REWRITE_TAC ths2 THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths2 THEN DISCH_TAC);;

let S2N_CURH_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_CURH_PC_COND g then
          (S2N_CURH_PC_TAC ths THEN
           (fun g' -> if S2N_CURH_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;
(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), EL k of the       *)
(* table of HMAC hash algorithms, comparisons and sums.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CURH_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  let el tm =
    match tm with
      Comb(Comb(Const("EL",_),k),l) when is_numeral k && can dest_list l ->
        EL_CONV tm
    | _ -> failwith "el" in
  DEPTH_CONV(val_word ORELSEC el ORELSEC NUM_EQ_CONV ORELSEC
             NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC
             NUM_MULT_CONV ORELSEC NUM_ADD_CONV);;

let S2N_CURH_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[s2n_hmac_hash_algs_gcc13_O2] th1 in
  let th3 = REWRITE_RULE[] (CONV_RULE S2N_CURH_REDUCE_CONV th2) in
  GENL rest th3;;

(* The fact read Wn s = word_zx v, simplified, from read Xn s = v for the    *)
(* current state s, for a 32-bit argument in Wn.                             *)

let S2N_CURH_WFACT_TAC n =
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
                                   TRY_CONV WORD_REDUCE_CONV THENC
                                   REWRITE_CONV[WORD_SUB_0;
                                                WORD_ZX_ZX_32_64])) wth));;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the arguments given by   *)
(* the names of the callee's variables (so that variables that its           *)
(* specialization removes need no care), reporting the conditions of the     *)
(* callee that it cannot prove (it fails then).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CURH_SIM_TAC (lenth,execth,subth) =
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
             print_string "S2N_CURH_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_CURH_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_CURH_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_CURH_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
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
              print_string "S2N_CURH_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_CURH_SIM_TAC: a precondition left")));;


let S2N_CURH_SP_NZ = prove
 (`!sp:int64 k. aligned 16 sp /\ ~(k MOD 16 = 0) /\ k < 2 EXP 64
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned; DIVIDES_MOD; GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_64] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 16`) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP 64 = 16 * 2 EXP 60` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[MOD_MOD; ARITH_EQ; MULT_EQ_0; EXP_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL; MOD_0]);;

let S2N_CURH_READ_BYTES64 = prove
 (`!(a:int64) s n.
     read (memory :> bytes64 a) s = word n
     ==> read (memory :> bytes(a,8)) s = n MOD 2 EXP 64`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT]);;

let S2N_CURH_READ_BYTES16 = prove
 (`!(a:int64) s n.
     read (memory :> bytes16 a) s = word n
     ==> read (memory :> bytes(a,2)) s = n MOD 2 EXP 16`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int16->num`) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16;
              ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT]);;

let S2N_CURH_BYTE_OF = prove
 (`!(a:int64) n m s k.
     read (memory :> bytes(a,n)) s = m /\ k < n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word((m DIV 2 EXP (8 * k)) MOD 2 EXP (8 * 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  REWRITE_TAC[bytes8; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let s2n_curh_addr_conv =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0];;

let S2N_CURH_BYTES_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
                  Comb(Comb(Const("read",_),
                            Comb(Comb(Const(":>",_),Const("memory",_)),
                                 Comb(Const(b,_),_))),s)),
             Comb(Const("word",_),n))
          when s = sv && (b = "bytes64" || b = "bytes16") && is_numeral n ->
            (b,th)
      | _ -> failwith "S2N_CURH_BYTES_TAC") asl in
    MAP_EVERY (fun (b,th) ->
      let rule,len = if b = "bytes64" then S2N_CURH_READ_BYTES64,8
                     else S2N_CURH_READ_BYTES16,2 in
      let bth = CONV_RULE(RAND_CONV NUM_REDUCE_CONV) (MATCH_MP rule th) in
      MAP_EVERY (fun k ->
        let kth = ARITH_RULE(mk_binop `(<):num->num->bool`
                    (mk_small_numeral k) (mk_small_numeral len)) in
        let r = MATCH_MP S2N_CURH_BYTE_OF (CONJ bth kth) in
        ASSUME_TAC(CONV_RULE(LAND_CONV s2n_curh_addr_conv THENC
                             RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) r))
       (0--(len-1))) facts);;

(* A case split on t, with the case fact rewritten into the assumptions and  *)
(* the goal and the conjunctions in the assumptions split.                  *)

let S2N_CURH_CASE_TAC t =
  let resolve =
    POP_ASSUM(fun th ->
      RULE_ASSUM_TAC(CONV_RULE S2N_CURH_REDUCE_CONV o
                     REWRITE_RULE[th; ALL]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      REWRITE_TAC[th] THEN CONV_TAC S2N_CURH_REDUCE_CONV THEN
      REWRITE_TAC[] THEN
      ASSUME_TAC th) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) in
  ASM_CASES_TAC t THEN resolve;;

let S2N_CURH_ZX_WORD = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CURH_HI9 = GEN `a:int32` (REWRITE_RULE[VAL_EQ_0]
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 9:int32`] S2N_WORD_HI_LEMMA)));;

let S2N_CURH_HI33 = GEN `a:int32` (REWRITE_RULE[VAL_EQ_0]
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA)));;

let S2N_CURH_HI32 = GEN `a:int32` (REWRITE_RULE[VAL_EQ_0]
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 32:int32`] S2N_WORD_HI_LEMMA)));;

let S2N_CURH_HI29 = GEN `a:int32` (REWRITE_RULE[VAL_EQ_0]
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 29:int32`] S2N_WORD_HI_LEMMA)));;

let S2N_CURH_HI1 = GEN `a:int32` (REWRITE_RULE[VAL_EQ_0]
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 1:int32`] S2N_WORD_HI_LEMMA)));;

let S2N_CURH_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_CURH_VER_HI = prove
 (`!ver:byte. 34 < val ver
     ==> 1 < val(word_and (word_sub (word_zx ver:int32) (word 33))
                          (word 255):int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_sub (word_zx (ver:byte):int32) (word 33)`; `8`]
         (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
  CONV_TAC(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)))) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32; VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN;
              DIMINDEX_8] THEN
  MP_TAC(ISPEC `ver:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(ver:byte) MOD 2 EXP 32 = val ver` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(ver:byte) < 2 EXP 8` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `34 < v ==> 33 <= v`] THEN
  SUBGOAL_THEN `(val(ver:byte) - 33) MOD 256 = val ver - 33` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(ver:byte) < 2 EXP 8` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(val(ver:byte) - 33) MOD 4294967296 = val ver - 33`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(ver:byte) < 2 EXP 8` THEN
    ARITH_TAC;
    UNDISCH_TAC `34 < val(ver:byte)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is  *)
(* stackpointer + 80; the callees are called with stackpointer + 16, and     *)
(* their outputs are the word at stackpointer + 76.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CURH_THS =
  ([VAL_EQ_0; WORD_SUB_0; WORD_ZX_ZX_32_64; S2N_CURH_ZX_WORD; S2N_CURH_HI9;
    S2N_CURH_HI33; S2N_CURH_HI32; S2N_CURH_HI29; S2N_CURH_HI1; NOT_LT],
   [S2N_CURH_VAL_ZX8; NOT_LT]);;

let S2N_CURH_VAL_WORD = prove
 (`!a:int32 k. val a = k ==> a = word k`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL]);;

let S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let common =
    ["pc",`pc:num`; "returnaddress",`read X30 s`;
     "stackpointer",`word_add stackpointer (word 16):int64`;
     "tga",`tga:int64`; "tlsb",`tlsb:int64`; "ea",`ea:int64`;
     "el",`el:num`; "ev",`ev:num`] in
  let hmac_tac k =
    S2N_CURH_WFACT_TAC 0 THEN
    W(fun (asl,w) ->
      let sv = rand w in
      let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                lhand(concl th) = list_mk_icomb "read" [`W0`; sv]) asl))) in
      S2N_CURH_SIM_TAC (lth, ex, S2N_CURH_SPEC_RULE ["alg", v]
                          S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
        (("out",`word_add stackpointer (word 76):int64`)::common) k) in
  let mt_tac = S2N_CURH_SIM_TAC (lth, ex,
    S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    ["conn",`conn:int64`; "sm",`sm:int32`; "htype",`htype:int32`;
     "mn",`mn:int32`; "hs12",`hs12:num`; "pc",`pc:num`;
     "returnaddress",`read X30 s`] in
  let auth_tac = S2N_CURH_SIM_TAC (lth, ex,
    S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    (["conn",`conn:int64`; "out",`word_add stackpointer (word 76):int64`;
      "cfg",`cfg:int64`; "cov",`cov:byte`; "ctype",`ctype:int32`;
      "mode",`mode:int32`; "fov",`fov:byte`; "ftype",`ftype:int32`] @
     common) in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hmac_hash_alg", hmac_tac;
     layout "s2n_conn_get_current_message_type", mt_tac;
     layout "s2n_connection_get_client_auth_type", auth_tac;
     layout "s2n_conn_update_required_handshake_hashes" + 0x28,
     (fun k -> S2N_CURH_BYTES_TAC THEN ARM_STEPS_TAC ex [k])]) in
  let aligned_tac =
    UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[] in
  let path =
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
      [aligned_tac; ALL_TAC]) THEN
    (SUBGOAL_THEN `~(word_add stackpointer (word 76):int64 = word 0)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC S2N_CURH_SP_NZ THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC NUM_REDUCE_CONV;
       ALL_TAC]) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_CURH_RUN_TAC run S2N_CURH_THS THEN S2N_CURH_BYTES_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY S2N_CURH_FRAME_TAC in
  let strip_tac =
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) in
  let subst_tac v =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v)) THEN
    RULE_ASSUM_TAC(CONV_RULE S2N_CURH_REDUCE_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_hmac_hash_algs_gcc13_O2]) THEN
    RULE_ASSUM_TAC(CONV_RULE S2N_CURH_REDUCE_CONV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    REWRITE_TAC[s2n_hmac_hash_algs_gcc13_O2] THEN
    CONV_TAC S2N_CURH_REDUCE_CONV THEN REWRITE_TAC[] THEN strip_tac in
  let facts_tac ts =
    MAP_EVERY (fun t ->
      SUBGOAL_THEN t ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC]) ts THEN
    W(fun (asl,w) ->
      let ths = map (fun (_,th) -> th)
                 (filter (fun (_,th) -> mem (concl th) ts) asl) in
      RULE_ASSUM_TAC(fun th -> if mem (concl th) ts then th
                               else REWRITE_RULE ths th) THEN
      REWRITE_TAC ths) THEN
    strip_tac in
  let prf_cases =
    ASM_CASES_TAC `8 < val(prf:int32)` THENL
     [ASM_REWRITE_TAC[] THEN path;
      SUBGOAL_THEN
       `val(prf:int32) = 0 \/ val prf = 1 \/ val prf = 2 \/ val prf = 3 \/
        val prf = 4 \/ val prf = 5 \/ val prf = 6 \/ val prf = 7 \/
        val prf = 8` MP_TAC THENL
       [UNDISCH_TAC `~(8 < val(prf:int32))` THEN ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CURH_VAL_WORD o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `val(prf:int32)`)) THEN
      DISCH_TAC THEN subst_tac `prf:int32` THEN
      path] in
  let tls12_cases cont =
    S2N_CURH_CASE_TAC `cfg:int64 = word 0` THENL
     [path;
      S2N_CURH_CASE_TAC
       `s2n_client_auth_type_gcc13_O2 cov ctype fov ftype mode = word 0`
      THENL
       [cont;
        S2N_CURH_CASE_TAC
         `val(word(s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
                     (val(mn:int32))):int32) <= 9` THENL
         [path; cont]]] in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `sec:int64`; `ver:byte`; `cs:int64`; `prf:int32`;
    `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `cfg:int64`;
    `cov:byte`; `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; WORD_ADD_0] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV THENC S2N_CURH_REDUCE_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  (* NULL pointers *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path; ALL_TAC] THEN
  ASM_CASES_TAC `sec:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The versions *)
  ASM_CASES_TAC `34 < val(ver:byte)` THENL
   [facts_tac [`~(val(ver:byte) <= 33)`; `~(val(ver:byte) <= 34)`;
               `~(val(ver:byte) <= 29)`] THEN
    ASSUME_TAC(MP (SPEC `ver:byte` S2N_CURH_VER_HI)
                  (ASSUME `34 < val(ver:byte)`)) THEN
    path;
    ALL_TAC] THEN
  ASM_CASES_TAC `ver:byte = word 34` THENL
   [subst_tac `ver:byte` THEN prf_cases; ALL_TAC] THEN
  ASM_CASES_TAC `ver:byte = word 33` THENL
   [subst_tac `ver:byte` THEN tls12_cases prf_cases; ALL_TAC] THEN
  SUBGOAL_THEN `val(ver:byte) <= 32` ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = t)))
     [`~(ver:byte = word 34)`; `~(ver:byte = word 33)`;
      `~(34 < val(ver:byte))`] THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `val(ver:byte) <= 29` THEN
  facts_tac [`val(ver:byte) <= 33`; `~(32 < val(ver:byte))`] THEN
  tls12_cases path);;
