(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The first segment of the call of s2n_read_full_record of the read driver  *)
(* s2n_handshake_read_io, shared by the proofs of its two parts (RD_SPECIAL  *)
(* and RD_TLS): from the state of the statements RD_TLS and RD_SPECIAL (the  *)
(* head invariant, +0x1fc) through the three instructions that set the       *)
(* arguments of the call and the call itself to the entry of the callee      *)
(* (s2n_read_full_record): X0 is the connection, X1 the address of the       *)
(* record type, X2 the address of the flag isSSLv2 (both zero on the stack   *)
(* of the caller), X30 the return address. The lemma S2N_RRS_ENTRY is for   *)
(* any boolean `extra` that is kept (the case conditions of the parts): the  *)
(* head invariant is carried through the segment by the blindness lemma      *)
(* S2N_RIO_BLIND_HEAD (an assumed statement of s2n_rio_stmts_spec.ml, the   *)
(* only hypothesis of the theorem).                                          *)
(*                                                                           *)
(* The file also has the tactics that the proofs of the parts share (the     *)
(* frame goals of the segments, the carrying of an invariant through a       *)
(* segment, the instance of a statement of the driver at its hypotheses).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_SEQ_TAC n q =
  W(fun (asl,w) ->
    let c = rand w in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE c in
    MATCH_MP_TAC S2N_RIO_SEQ_PTH THEN MAP_EVERY EXISTS_TAC [n;q] THEN
    BETA_TAC THEN CONJ_TAC THENL [ACCEPT_TAC idem; ALL_TAC]);;

(* the hypotheses of the statement among the assumptions *)

let s2n_rrs_h0 asl = snd(find (fun (_,th) -> concl th = s2n_rio_hyps) asl);;

let S2N_RRS_INST th extras asl =
  MP (SPECL (s2n_rio_vars @ extras) th) (s2n_rrs_h0 asl);;

let s2n_rrs_j_conjs = conjuncts s2n_rio_j_head;;

(* the frame of the segments that do not write the heap: the registers and   *)
(* the stack window of the function                                          *)

let s2n_rrs_c_stk =
 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
               SP] ,,
    MAYCHANGE [memory :> bytes(word_sub stackpointer (word (sk + 130832)),
                               sk + 130832)] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) ([]:(int64#num)list))`;;

(* carry the conjuncts jcs of the precondition and the postcondition (an     *)
(* invariant) through a segment whose frame is s2n_rrs_c_stk: the invariant  *)
(* is split off (ENSURES_PREPOSTCONDITION_THM), the segment is proved        *)
(* without it, and blind gives the blindness lemma instance for the frame    *)

let S2N_RRS_INV_TAC (jcs:term list) (extra:term list)
                    (blind:goal -> thm) (dtac:tactic) : tactic =
  fun (asl,w as g) ->
    let _,args = strip_comb w in
    let p = el 1 args and q = el 2 args in
    let sv,pb = dest_abs p and _,qb = dest_abs q in
    let rest b =
      list_mk_conj (filter (fun t -> not (mem t jcs)) (conjuncts b)) in
    let jj = list_mk_conj jcs in
    let pnew = mk_abs(sv,mk_conj(
                  (if extra = [] then rest pb
                   else mk_conj(rest pb,list_mk_conj extra)),jj))
    and qnew = mk_abs(sv,mk_conj(rest qb,jj)) in
    (MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
     EXISTS_TAC pnew THEN EXISTS_TAC qnew THEN
     REPEAT CONJ_TAC THENL
      [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
       REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; dtac];
       X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
        [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
         STRIP_TAC THEN (fun g' -> MATCH_MP_TAC(blind g') g') THEN
         ASM_REWRITE_TAC[CONTAINED_REFL];
         ALL_TAC]]) g;;

let s2n_rrs_blind_head (asl,w) =
  S2N_RRS_INST S2N_RIO_BLIND_HEAD
    [`word_sub stackpointer (word (sk + 130832)):int64`; `sk + 130832`;
     `s:armstate`; `s':armstate`] asl;;

let S2N_RRS_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_read_io"];;

(* the addresses of the frame of the function as word_sub stackpointer *)

let S2N_RRS_STACK_EQS =
  map (fun k ->
    let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `word_sub stackpointer (word 112):int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
    let b = mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,mk_small_numeral(112 - k))) in
    prove(mk_eq(a,b),CONV_TAC WORD_RULE)) [8;16;24;75;76];;

let S2N_RRS_STACK_NORM_TAC = RULE_ASSUM_TAC(REWRITE_RULE S2N_RRS_STACK_EQS);;

(* ------------------------------------------------------------------------- *)
(* ALLOC_CONTAINED_TAC with the addresses below the stack pointer of the     *)
(* function (the frame of the function itself): a = sp + d for d of either   *)
(* sign, in the window word_sub sp (word(sk + c)).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "S2N_RRS_CONTAINED_TAC: window") in
            let sk = rand wsk in
            let rec offset a =
              if a = sp then 0 else
              match a with
                Comb(Comb(Const("word_add",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' + dest_small_numeral j
              | Comb(Comb(Const("word_sub",_),a'),Comb(Const("word",_),j))
                  when is_numeral j -> offset a' - dest_small_numeral j
              | _ -> failwith "S2N_RRS_CONTAINED_TAC: address" in
            (match a with
               _ when a = sp -> sk
             | Comb(Comb(Const("word_sub",_),
                         Comb(Comb(Const("word_add",_),sp'),
                              Comb(Const("word",_),j))),wsk')
                 when sp' = sp && wsk' = wsk -> j
             | _ ->
               let d = offset a in
               (match sk with
                  Comb(Comb(Const("+",_),skv),c) when is_numeral c ->
                    let e = dest_small_numeral c + d in
                    if e < 0 then failwith "S2N_RRS_CONTAINED_TAC: below"
                    else mk_binop plus skv (mk_small_numeral e)
                | _ ->
                    if is_numeral sk && dest_small_numeral sk + d >= 0
                    then mk_small_numeral (dest_small_numeral sk + d)
                    else failwith "S2N_RRS_CONTAINED_TAC: window size")) in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_RRS_CONTAINED_TAC");;

let S2N_RRS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_RRS_CONTAINED_TAC) in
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

let S2N_RRS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RRS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_RRS_MONOTONE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; S2N_RRS_ALLOC_SUBSUMED_TAC idem_th]);;


let S2N_RRS_SUBSUMED_TAC =
  CONV_TAC(LAND_CONV(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID])) THEN
  W(fun (asl,w) ->
    S2N_RRS_ALLOC_SUBSUMED_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand w)));;

(* the frame goal C s s' from the frame assumption between s and s' *)

let S2N_RRS_FRAME_TAC =
  REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  W(fun (asl,w) ->
    S2N_RRS_MONOTONE_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rator(rator w))));;

(* ------------------------------------------------------------------------- *)
(* The statement: the precondition of RD_TLS and RD_SPECIAL (the state at    *)
(* +0x1fc with the head invariant) and a boolean extra, to the state at the  *)
(* entry of s2n_read_full_record.                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_pc_508 = `read PC s = word(pc + s2n_handshake_read_io + 508)`;;
let s2n_rrs_x30_28 = `read X30 s = word(pc + s2n_handshake_read_io + 28)`;;

(* the state at the entry of s2n_read_full_record: the registers set for     *)
(* the call, X30 the return address (the instruction after the bl)           *)

let s2n_rrs_mid_t =
  let cs = conjuncts s2n_rio_rd_pre_t in
  let cs' = flat(map (fun c ->
    if c = s2n_rrs_pc_508 then
      [`read PC s = word(pc + s2n_read_full_record)`]
    else if c = s2n_rrs_x30_28 then
      [`read X30 s = word(pc + s2n_handshake_read_io + 524)`;
       `read X0 s = conn`;
       `read X1 s = word_sub stackpointer (word 37)`;
       `read X2 s = word_sub stackpointer (word 36)`]
    else [c]) cs) in
  if length cs' <> length cs + 3 then failwith "s2n_rrs_mid_t" else
  list_mk_conj cs';;

let s2n_rrs_entry_stmt =
  s2n_rio_mk_stmt [`extra:bool`]
    (mk_conj(s2n_rio_rd_pre_t,`extra:bool`))
    (mk_conj(s2n_rrs_mid_t,`extra:bool`));;

let () = if frees s2n_rrs_entry_stmt <> [] then
  failwith "s2n_rrs_entry_stmt has frees";;

(* ------------------------------------------------------------------------- *)
(* The proof: the four instructions only change registers.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_ENTRY = prove(s2n_rrs_entry_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
                       MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rrs_c_stk THEN
  CONJ_TAC THENL [S2N_RRS_SUBSUMED_TAC; ALL_TAC] THEN
  S2N_RRS_INV_TAC s2n_rrs_j_conjs [] s2n_rrs_blind_head
    (FAIL_TAC "no extra facts") THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_RRS_EXEC (1--4) THEN
  S2N_RRS_STACK_NORM_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_RRS_FRAME_TAC);;
