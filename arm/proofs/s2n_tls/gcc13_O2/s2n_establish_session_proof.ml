(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_establish_session_spec.ml. The function has   *)
(* 33 instructions: the prologue (it saves x29, x30, x19 and x20 in a frame  *)
(* of 32 bytes), the test of the flag at conn + 2056, the call of            *)
(* s2n_client_hello_recv when the flag is clear, the exit with -1 for a      *)
(* negative result, the setting of the flag, and from the label 0x6521c on   *)
(* the calls of s2n_early_data_accept_or_reject, s2n_conn_set_handshake_type *)
(* and s2n_conn_update_required_handshake_hashes with their tests and the    *)
(* epilogue. The proof has these parts:                                      *)
(*                                                                           *)
(*  - corollaries of the theorems of the three callees with union frames     *)
(*    (their frames are conditional on their results, what the caller needs  *)
(*    is the union), and small lemmas;                                       *)
(*  - the theorem S2N_ES_TL for the tail from the label 0x6521c, for a       *)
(*    connection with the facts s2n_es_atoms_gcc13_O2, by simulation through *)
(*    the callees, with a case split on the chosen PSK (pointers that the    *)
(*    facts guard) and on the results of the callees;                        *)
(*  - the segments S2N_ES_SEG1 (the prologue and the test of the flag) and   *)
(*    S2N_ES_SEG2 (the exit with -1 for a negative result), the latter with  *)
(*    a predicate on the states that its frame keeps (S2N_ES_SEG2J);        *)
(*  - the theorem, by a case split on the flag: with the flag set the        *)
(*    segment and the tail; with the flag clear the segment, the contract    *)
(*    of s2n_client_hello_recv (the predicate P at the call from P at the    *)
(*    entry, as the frame keeps it), the split on its result (the exit, with *)
(*    Q kept, or the facts about the connection from Q, the update of the    *)
(*    flag and the tail).                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ESTABLISH_SESSION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_establish_session"];;

let S2N_ES_EX = S2N_ESTABLISH_SESSION_GCC13_O2_EXEC;;
let S2N_ES_STMT =
  S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement of the tail from the label 0x6521c: the antecedent of the   *)
(* statement, the precondition at the label (the frame of the function, the  *)
(* callee-saved registers, the facts of the statement about the library, the *)
(* flag byte flg with bit 0 set, and the facts s2n_es_atoms_gcc13_O2 about   *)
(* the connection) and the second case of the postcondition.                 *)
(* ------------------------------------------------------------------------- *)

let (s2n_es_vars, s2n_es_body) = strip_forall S2N_ES_STMT;;
let (s2n_es_pure, s2n_es_ens) = dest_imp s2n_es_body;;
let (s2n_es_pre, s2n_es_post, s2n_es_frame) =
  (match strip_comb s2n_es_ens with
     (_,[_;p;q;c]) -> (p,q,c) | _ -> failwith "s2n_es_ens");;
let s2n_es_s = `s:armstate`;;
let s2n_es_post_conjs = conjuncts(snd(dest_abs s2n_es_post));;
let s2n_es_B = snd(dest_disj (last s2n_es_post_conjs));;
let s2n_es_post_L =
  mk_abs(s2n_es_s, list_mk_conj (butlast s2n_es_post_conjs @ [s2n_es_B]));;
let s2n_es_atoms_s =
 `s2n_es_atoms_gcc13_O2 pc conn eds async secure psk widx mode cv sv ap scs
    maxed pv cs pdata psz pal fl cfg cb sm htype cov ctype fov ftype fflags
    prf hs12 fle s`;;
let s2n_es_pre_L_conjs =
 conjuncts `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
  read PC s = word(pc + 0x6521c) /\
  read SP s = word_sub stackpointer (word 32) /\
  read X19 s = conn /\ read X20 s = x20_init /\
  read X29 s = word_sub stackpointer (word 32) /\
  read (memory :> bytes64(word_sub stackpointer (word 32))) s = x29_init /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 8))) s = returnaddress /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 16))) s = x19_init /\
  read (memory :> bytes64(word_add (word_sub stackpointer (word 32))
                                   (word 24))) s = x20_init /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_strlen))) s = slf /\
  read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev /\
  read (memory :> bytes8(word_add conn (word 2056))) s = flg`;;
let s2n_es_pre_L =
  mk_abs(s2n_es_s, list_mk_conj (s2n_es_pre_L_conjs @ [s2n_es_atoms_s]));;

(* The statement is bound inside a closure, so that it is not printed. *)

let S2N_ES_TL_STMT_FN =
  let flg = `flg:byte` in
  let pure = list_mk_conj(conjuncts s2n_es_pure @ [`bit 0 (flg:byte)`]) in
  let t = list_mk_forall(s2n_es_vars @ [flg], mk_imp(pure,
    list_mk_comb(rator(rator(rator s2n_es_ens)),
                 [s2n_es_pre_L; s2n_es_post_L; s2n_es_frame]))) in
  fun () -> t;;

let () = assert (frees(S2N_ES_TL_STMT_FN()) = []);;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the theorems of the callees with a union frame. The frame  *)
(* of a callee depends on its results (it is conditional), and the union of  *)
(* the regions of its cases is what the caller needs. A corollary has the    *)
(* antecedent of the theorem of the callee and conn != 0.                    *)
(* ------------------------------------------------------------------------- *)

let s2n_es_mk_coro_stmt thm union_text =
  let (vs, body) = strip_forall(concl thm) in
  let (pure, ens) = dest_imp body in
  let (_,[arm;pre;post;frame]) = strip_comb ens in
  let union = parse_term union_text in
  let ens' = list_mk_comb(rator(rator(rator ens)), [pre; post; union]) in
  (vs, frame,
   list_mk_forall(vs, mk_imp(mk_conj(`~(conn:int64 = word 0)`, pure), ens')));;

let s2n_es_mk_coro thm union_text =
  let (vs, frame, stmt) = s2n_es_mk_coro_stmt thm union_text in
  prove(stmt,
   REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
   MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC frame THEN
   CONJ_TAC THENL
    [ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
     REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN SUBSUMED_MAYCHANGE_TAC;
     MP_TAC(SPECL vs thm) THEN ASM_REWRITE_TAC[]]);;

let s2n_es_ed_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_add conn \
               (word s2n_connection__early_data_state),4); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__early_data_async_state__conn),\
               8); \
             memory :> bytes(tlsb,libs2n_tls_size); \
             memory :> bytes(word_sub stackpointer (word 288),288)]";;

let s2n_es_sh_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__handshake_type),4); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__state_machine),4); \
             memory :> bytes(tlsb,libs2n_tls_size)]";;

let s2n_es_uh_union =
 "MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,, \
  MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80); \
             memory :> bytes(word_add conn \
               (word s2n_connection__handshake__required_hash_algs),9); \
             memory :> bytes(tlsb,libs2n_tls_size)]";;

let S2N_ES_ED_CORO = s2n_es_mk_coro
  S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_es_ed_union;;

let S2N_ES_SH_CORO = s2n_es_mk_coro
  S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_es_sh_union;;

let S2N_ES_UH_CORO = s2n_es_mk_coro
  S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  s2n_es_uh_union;;

(* ------------------------------------------------------------------------- *)
(* Lemmas. The result and the error of s2n_early_data_accept_or_reject in    *)
(* the form of s2n_es_ed_error_gcc13_O2; the low byte of a 32-bit load; the  *)
(* frame of the function (32 bytes below the stack pointer) is apart from    *)
(* the windows of the callees below it, and its four slots of 8 bytes are    *)
(* apart from what the frame is apart from; zero extensions of 8, 32 and 64  *)
(* bits.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ES_ED_COND = prove
 (`!(x0:int64) (errno:int32) (eds:int32) (async:int64) (ok:bool) (mode:int32)
    (fl:int32) (cb:int64) (r:int32) (e:int32).
    (if ~(eds = word 1) then x0 = word 0
     else if ~(async = word 0) then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_ASYNC_BLOCKED
     else if ~ok \/ mode = word S2N_CLIENT \/ ~bit 9 fl then x0 = word 0
     else if cb = word 0 then x0 = word 0
     else if bit 31 r then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_CANCELLED
     else if e = word 1 then
       x0 = word 0xffffffff /\ errno = word S2N_ERR_ASYNC_BLOCKED
     else x0 = word 0)
    <=> (if ~(s2n_es_ed_error_gcc13_O2 eds async ok mode fl cb r e = NONE)
         then x0 = word 0xffffffff /\
              errno = word(s2n_es_code_gcc13_O2
                            (s2n_es_ed_error_gcc13_O2 eds async ok mode fl
                              cb r e))
         else x0 = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_es_ed_error_gcc13_O2] THEN
  MAP_EVERY (fun c -> ASM_CASES_TAC c THEN
     ASM_REWRITE_TAC[distinctness "option"; injectivity "option";
                     s2n_es_code_gcc13_O2])
   [`eds:int32 = word 1`; `async:int64 = word 0`;
    `~(ok:bool) \/ (mode:int32) = word S2N_CLIENT \/ ~bit 9 (fl:int32)`;
    `cb:int64 = word 0`; `bit 31 (r:int32)`;
    `e:int32 = word 1`]);;

let S2N_ES_BYTE0_OF_32 = prove
 (`!(a:int64) (s:armstate).
     word_zx (read (memory :> bytes32 a) s):byte =
     read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_MEMORY_BYTESIZED_SPLIT] THEN
  CONV_TAC WORD_BLAST);;

let S2N_ES_FRAME_DISJOINT_GEN = prove
 (`!(sp:int64) n. n + 32 <= 2 EXP 64
     ==> nonoverlapping (word_sub sp (word 32),32)
                        (word_sub sp (word (n + 32)),n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_sub sp (word 32):int64`; `n:num`; `32`]
                ALLOC_STACK_DISJOINT) THEN
  ASM_REWRITE_TAC[ADD_SYM] THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 32)) (word n) =
                word_sub sp (word (n + 32))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_ES_FRAME_DISJOINT = prove
 (`!sp:int64.
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 320),288) /\
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 192),160) /\
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 112),80) /\
     nonoverlapping (word_sub sp (word 32),32) (word_sub sp (word 5008),4976)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`sp:int64`; `288`] S2N_ES_FRAME_DISJOINT_GEN) THEN
  MP_TAC(SPECL [`sp:int64`; `160`] S2N_ES_FRAME_DISJOINT_GEN) THEN
  MP_TAC(SPECL [`sp:int64`; `80`] S2N_ES_FRAME_DISJOINT_GEN) THEN
  MP_TAC(SPECL [`sp:int64`; `4976`] S2N_ES_FRAME_DISJOINT_GEN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th)) THEN ASM_REWRITE_TAC[]);;

let S2N_ES_SLOTS = prove
 (`!sp:int64 y. nonoverlapping y (word_sub sp (word 32),32)
     ==> nonoverlapping (word_sub sp (word 32),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 8),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 16),8) y /\
         nonoverlapping (word_add (word_sub sp (word 32)) (word 24),8) y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word 32):int64,32)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word k)) a = word k`;
              WORD_RULE `word_sub (a:int64) a = word 0`; VAL_WORD;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the facts for the four slots of the frame, for every assumption about the *)
(* frame of the function *)

let S2N_ES_SLOT_FACTS =
  W(fun (asl,w) ->
    let frame = `word_sub (stackpointer:int64) (word 32),32` in
    let sym th = PURE_ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) ->
          if b = frame then th
          else if a = frame then sym th
          else failwith "no"
      | _ -> failwith "no") asl in
    MAP_EVERY (fun th ->
      STRIP_ASSUME_TAC(MP (SPECL [`stackpointer:int64`;
                                  rand(rator(concl th))] S2N_ES_SLOTS) th))
     ths);;

let S2N_ES_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_ES_BITS = [S2N_ES_ZX_ZX; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
                   DIMINDEX_64; ARITH];;

(* ------------------------------------------------------------------------- *)
(* Tactics. The contracts of the library functions from the assumption about *)
(* tls_get_addr; the facts of the form p ==> q among the assumptions whose   *)
(* antecedent the assumptions give (the guards of the facts about the        *)
(* chosen PSK) are applied; the cases of the chosen PSK (substitute psk = 0, *)
(* or rewrite the guards with psk != 0 and split the conjunctions about the  *)
(* regions); the setup of the statement of the tail, the start of its        *)
(* simulation (the facts s2n_es_atoms_gcc13_O2 expanded, the facts about the *)
(* frame and the four slots); the instances of terms for the two cases of    *)
(* psk, the early data predicates, and a case split on a condition.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ES_CONTRACTS =
  FIRST_ASSUM(fun th ->
    if can (find_term (fun u -> u = `tls_get_addr_contract`)) (concl th) &&
       not(is_forall(concl th)) && not(is_imp(concl th))
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

let S2N_ES_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c =
      is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "S2N_ES_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;

let S2N_ES_UNGUARD = REPEAT S2N_ES_UNGUARD_ONCE;;

let s2n_es_psk0 = `psk:int64 = word 0`;;

let S2N_ES_PSK_CASE zero =
  if zero then
    FIRST_X_ASSUM(fun th ->
      if concl th = s2n_es_psk0 then SUBST_ALL_TAC th else NO_TAC)
  else
    FIRST_X_ASSUM(fun th ->
      if concl th = mk_neg s2n_es_psk0 then
        RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th]) THEN
        REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th THEN
        REPEAT(FIRST_X_ASSUM(fun t ->
          if is_conj(concl t) &&
             not(can (find_term (fun u ->
               u = `read:(armstate,int64)component->armstate->int64`))
               (concl t))
          then STRIP_ASSUME_TAC t else NO_TAC))
      else NO_TAC);;

let S2N_ES_SETUP =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              s2n_es_apart_gcc13_O2] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_ES_TL_INIT =
  S2N_ES_CONTRACTS THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun u -> u = `s2n_es_atoms_gcc13_O2`)) (concl th) &&
       not(is_imp(concl th))
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_es_atoms_gcc13_O2] th)
    else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ES_UNGUARD THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_ES_FRAME_DISJOINT) THEN STRIP_TAC THEN
  S2N_ES_SLOT_FACTS;;

let s2n_es_inst pskt t = vsubst [pskt,`psk:int64`] t;;

let s2n_es_ok_tm0 =
 `s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv
    (s2n_connection_protocol_version_gcc13_O2 (word S2N_TLS13) mode cv sv)
    cs scs ap psz pdata pal`;;

let s2n_es_edserr_tm0 =
  subst [s2n_es_ok_tm0,`OK:bool`]
  `s2n_es_ed_error_gcc13_O2 eds async OK mode fl cb (r:int32) (e:int32)`;;

let s2n_es_ed_eq pskt =
  s2n_es_inst pskt (mk_eq(s2n_es_edserr_tm0, `NONE:num option`));;

let s2n_es_case c =
  ASM_CASES_TAC c THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = c || concl th = mk_neg c then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The resolution of the PC fact by the assumptions and lemmas, without      *)
(* rewriting the rest of the goal; the simulation of a call of a callee      *)
(* (SUBROUTINE_SIM_TAC with a goal tactic that can deal with the guards of   *)
(* the preconditions) and the proof of what it leaves.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ES_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct then
        let others = map snd (filter (fun (_,t) -> concl t <> concl th) asl) in
        ASSUME_TAC(REWRITE_RULE (ths @ others) th)
      else NO_TAC));;

let rec S2N_ES_GOAL_TAC : tactic = fun g ->
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         NONOVERLAPPING_TAC;
         DISJ1_TAC THEN NONOVERLAPPING_TAC;
         DISJ2_TAC THEN NONOVERLAPPING_TAC;
         CONJ_TAC THENL [S2N_ES_GOAL_TAC; S2N_ES_GOAL_TAC];
         STRIP_TAC THEN S2N_ES_UNGUARD THEN S2N_ES_GOAL_TAC] g;;

let S2N_ES_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_ES_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      S2N_ES_GOAL_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_ES_SIM_TAC: could not discharge the precondition"));;

let S2N_ES_LEFTOVER =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),_) -> ALL_TAC
    | _ -> TRY(CONV_TAC(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
           TRY(REWRITE_TAC[ARITH]) THEN REPEAT CONJ_TAC THEN
           REPEAT STRIP_TAC THEN S2N_ES_UNGUARD THEN
           ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The tail from the label 0x6521c. The arguments of the theorems of the     *)
(* callees (for the two cases of psk), the removal of the NULL tests from    *)
(* the facts the callees leave, the splitting of the conjunctions of the     *)
(* postconditions about the states, the three calls with the steps between   *)
(* them, the final goals, and the proof by cases of psk.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_es_ilist_ed pskt = map (s2n_es_inst pskt)
 [`conn:int64`; `eds:int32`; `async:int64`; `secure:int64`; `psk:int64`;
  `widx:int16`; `word S2N_TLS13:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
  `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`; `pdata:int64`;
  `psz:int32`; `pal:(byte)list`; `fl:int32`; `cfg:int64`; `cb:int64`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`; `slf:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_es_eds1_tm0 =
  subst [s2n_es_ok_tm0,`OK:bool`]
  `s2n_early_data_aor_state_gcc13_O2 eds async OK mode fl cfg cb (e:int32)`;;

let s2n_es_ilist_sh pskt = map (s2n_es_inst pskt)
 [`conn:int64`; `secure:int64`; `sm:int32`; `htype:int32`; `psk:int64`;
  s2n_es_eds1_tm0; `mode:int32`; `cfg:int64`; `cov:byte`; `ctype:int32`;
  `fov:byte`; `ftype:int32`; `word_zx (fl:int32):byte`; `fflags:byte`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_es_ilist_uh pskt = map (s2n_es_inst pskt)
 [`conn:int64`; `secure:int64`; `word 34:byte`; `scs:int64`; `prf:int32`;
  `word 2:int32`; `word 0:int32`; `word 0:int32`; `hs12:num`; `cfg:int64`;
  `cov:byte`; `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`;
  `pc:num`; `read X30 s:int64`; `read SP s:int64`; `tga:int64`;
  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* the facts that a callee leaves, without the NULL tests that the facts of *)
(* the statement make true *)

let S2N_ES_NOT_NULLS =
  let nn = [`~(conn:int64 = word 0)`; `~(secure:int64 = word 0)`;
            `~(cfg:int64 = word 0)`] in
  W(fun (asl,w) ->
    let rws = map (fun t -> EQF_INTRO(ASSUME t)) nn in
    MAP_EVERY (fun (_,th) ->
      if mem (concl th) nn then ALL_TAC
      else FIRST_X_ASSUM(fun t ->
        if concl t = concl th then ASSUME_TAC(REWRITE_RULE rws t)
        else NO_TAC)) asl);;

(* split the conjunctions among the assumptions about states (the memory   *)
(* facts of a callee's postcondition must not be lost with the facts of X0) *)

let S2N_ES_SPLIT =
  W(fun (asl,w) ->
    let is_read t =
      match t with
        Comb(Comb(Const("read",_),_),Var(_,_)) -> true
      | _ -> false in
    let cs = filter (fun (_,th) -> is_conj(concl th) &&
                     can (find_term is_read) (concl th)) asl in
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t ->
        if concl t = concl th then STRIP_ASSUME_TAC t else NO_TAC)) cs);;

let S2N_ES_TL_ED pskt =
  ARM_STEPS_TAC S2N_ES_EX (1--2) THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 32):int64)`
    ASSUME_TAC THENL
   [CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_ES_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX,
                  S2N_ES_ED_CORO) (s2n_es_ilist_ed pskt) 3 THEN
  S2N_ES_LEFTOVER THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ES_ED_COND]) THEN
  s2n_es_case (s2n_es_ed_eq pskt) THEN S2N_ES_SPLIT;;

let S2N_ES_TL_SH pskt =
  ARM_STEPS_TAC S2N_ES_EX (4--7) THEN
  SUBGOAL_THEN `read (memory :> bytes8 conn) s7 = word_zx (fl:int32):byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM S2N_ES_BYTE0_OF_32] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_ES_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX,
                  S2N_ES_SH_CORO) (s2n_es_ilist_sh pskt) 8 THEN
  S2N_ES_LEFTOVER THEN S2N_ES_NOT_NULLS;;

let S2N_ES_TL_UH pskt =
  ARM_STEPS_TAC S2N_ES_EX (12--13) THEN
  S2N_ES_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX,
                  S2N_ES_UH_CORO) (s2n_es_ilist_uh pskt) 14 THEN
  S2N_ES_LEFTOVER THEN S2N_ES_NOT_NULLS;;

(* the facts that val (word 34) is rewritten in, for the hash algorithms *)

let S2N_ES_UH_POST =
  W(fun (asl,w) ->
    let is_read t =
      match t with
        Comb(Comb(Const("read",_),_),Var(_,_)) -> true
      | _ -> false in
    let cs = filter (fun (_,th) ->
      can (find_term (fun t -> t = `val (word 34:byte)`)) (concl th) &&
      can (find_term is_read) (concl th)) asl in
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t ->
        if concl t = concl th then
          ASSUME_TAC(REWRITE_RULE[ARITH]
            (CONV_RULE(DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) t))
        else NO_TAC)) cs);;

let s2n_es_8prf = `8 < val (prf:int32)`;;

(* the end of a path: the final state, the registers and the frame, and the *)
(* witnesses r and e of the postcondition *)

let S2N_ES_FIN2 =
  S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE;
         EXISTS_TAC `r:int32` THEN EXISTS_TAC `e:int32` THEN
         REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
         ASM_REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8; ARITH] THEN NO_TAC;
         ALL_TAC];;

let S2N_ES_TL_BODY pskt =
  S2N_ES_TL_INIT THEN
  S2N_ES_TL_ED pskt THENL
   [S2N_ES_TL_SH pskt THEN
    s2n_es_case `sm:int32 = word 1` THEN S2N_ES_SPLIT THENL
     [ARM_STEPS_TAC S2N_ES_EX (9--15) THEN S2N_ES_FIN2;
      ARM_STEPS_TAC S2N_ES_EX (9--11) THEN
      ASM_CASES_TAC `bit 5 (fle:byte)` THEN S2N_ES_PC_TAC S2N_ES_BITS THEN
      S2N_ES_SPLIT THENL
       [ARM_STEPS_TAC S2N_ES_EX (12--15) THEN S2N_ES_FIN2;
        S2N_ES_TL_UH pskt THEN S2N_ES_UH_POST THEN S2N_ES_SPLIT THEN
        s2n_es_case s2n_es_8prf THEN S2N_ES_SPLIT THENL
         [ARM_STEPS_TAC S2N_ES_EX (15--19) THEN S2N_ES_FIN2;
          ARM_STEPS_TAC S2N_ES_EX (15--19) THEN S2N_ES_FIN2]]];
    ARM_STEPS_TAC S2N_ES_EX (4--11) THEN S2N_ES_FIN2];;

let S2N_ES_TL = prove(S2N_ES_TL_STMT_FN(),
  S2N_ES_SETUP THEN ASM_CASES_TAC s2n_es_psk0 THENL
   [S2N_ES_PSK_CASE true THEN S2N_ES_TL_BODY `word 0:int64`;
    S2N_ES_PSK_CASE false THEN S2N_ES_TL_BODY `psk:int64`]);;

(* ------------------------------------------------------------------------- *)
(* The segments of the function around the call of s2n_client_hello_recv.   *)
(* SEG1: the prologue (the frame of 32 bytes, the saves of x29, x30, x19 and *)
(* x20), the load of the flag, and the test: the exit to the label 0x6521c   *)
(* if it is set, the call (the bl, to the entry of the callee) otherwise.    *)
(* SEG2: the exit with the result -1 when the result of the callee is        *)
(* negative (the test, w20 = -1, the epilogue); SEG2J is SEG2 with a         *)
(* predicate J on the states that the frame keeps, in its precondition and   *)
(* its postcondition (the postcondition Q of the contract).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ES_SEG1_STMT =
 `!pc returnaddress stackpointer conn fl56:byte x19_init x20_init x29_init.
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     nonoverlapping (word_add conn (word 2056),1)
                    (word_sub stackpointer (word 32),32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_establish_session) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes8(word_add conn (word 2056))) s = fl56)
          (\s. (if bit 0 fl56 then read PC s = word(pc + 0x6521c)
                 else read PC s = word(pc + s2n_client_hello_recv) /\
                      read X30 s = word(pc + 0x6520c)) /\
               read SP s = word_sub stackpointer (word 32) /\
               read X19 s = conn /\ read X20 s = x20_init /\
               read X29 s = word_sub stackpointer (word 32) /\
               read X0 s = conn /\
               read (memory :> bytes64(word_sub stackpointer (word 32))) s =
               x29_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 8))) s =
               returnaddress /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 16))) s =
               x19_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 24))) s =
               x20_init)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [SP; X19; X20; X29; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_ES_SEG1 = prove(S2N_ES_SEG1_STMT,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ES_EX (1--6) THEN
  ASM_CASES_TAC `bit 0 (fl56:byte)` THEN S2N_ES_PC_TAC S2N_ES_BITS THENL
   [S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ARM_STEPS_TAC S2N_ES_EX [7] THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE)]);;

let S2N_ES_SEG2_STMT =
 `!pc returnaddress stackpointer conn (x0:int64) x19_init x20_init x29_init.
     aligned 16 stackpointer /\ bit 31 (word_zx x0:int32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x6520c) /\
               read SP s = word_sub stackpointer (word 32) /\
               read X19 s = conn /\ read X20 s = x20_init /\
               read X29 s = word_sub stackpointer (word 32) /\
               read X0 s = x0 /\
               read (memory :> bytes64(word_sub stackpointer (word 32))) s =
               x29_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 8))) s =
               returnaddress /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 16))) s =
               x19_init /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 32)) (word 24))) s =
               x20_init)
          (\s. read PC s = returnaddress /\
               read SP s = stackpointer /\ read X30 s = returnaddress /\
               read X19 s = x19_init /\ read X20 s = x20_init /\
               read X29 s = x29_init /\ read X0 s = word 0xffffffff)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [SP; X19; X20; X29; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_ES_SEG2 = prove(S2N_ES_SEG2_STMT,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_ES_EX (1--7) THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;

(* SEG2 with the predicate J that the frame keeps *)

let s2n_es_addj_stmt stmt =
  let vars,body = strip_forall stmt in
  let ante,ens = dest_imp body in
  let p,q,c = (match snd(strip_comb ens) with
                 [_;p;q;c] -> p,q,c | _ -> failwith "s2n_es_addj_stmt") in
  let j = `J:armstate->bool` in
  let addj t = let v,b = dest_abs t in mk_abs(v,mk_conj(b,mk_comb(j,v))) in
  let ens' = list_mk_comb(rator(rator(rator ens)),[addj p; addj q; c]) in
  let ante' =
    mk_conj(ante,`s2n_es_kept_gcc13_O2 stackpointer (J:armstate->bool)`) in
  list_mk_forall(vars @ [j],mk_imp(ante',ens'));;

let S2N_ES_SEG2J = prove(s2n_es_addj_stmt S2N_ES_SEG2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
   [UNDISCH_TAC `s2n_es_kept_gcc13_O2 stackpointer (J:armstate->bool)` THEN
    REWRITE_TAC[s2n_es_kept_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI];
    MATCH_MP_TAC S2N_ES_SEG2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem. The simulation of a call of a theorem with extra rewrites    *)
(* (the definitions of the predicates that the preconditions use); the       *)
(* hypothesis that the predicate J is kept by the frame since the state sb   *)
(* gives J at sv from J at sb and the frame between them; the contract of    *)
(* s2n_client_hello_recv with its stack window written in terms of the stack *)
(* pointer of the function.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_es_ilist_tl = fst(strip_forall(concl S2N_ES_TL));;

let S2N_ES_SIM_TAC2 (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n extra ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_ES_SIM_TAC2: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC([C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] @ extra) THEN
    REWRITE_TAC([ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] @ extra) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      S2N_ES_GOAL_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC extra THEN
    ARM_BIGSTEP_TAC execth sname';;

let S2N_ES_KEPT_PTH = prove
 (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_ES_KEEP_TAC kth sb sv =
  let kth2 = SPECL [sb; sv] (REWRITE_RULE[s2n_es_kept_gcc13_O2] kth) in
  MP_TAC kth2 THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP S2N_ES_KEPT_PTH o
                  check (is_frame_between sb sv)) THEN
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ETA_AX] THEN
      SUBSUMED_MAYCHANGE_TAC];
    DISCH_TAC];;

let S2N_ES_SUBSUB = prove
 (`!x:int64 a b.
     word_sub (word_sub x (word a)) (word b) = word_sub x (word(a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_ES_CHR_COR cth =
  let th1 = REWRITE_RULE[s2n_es_chr_contract_gcc13_O2] cth in
  let th2 = SPECL [`returnaddress:int64`;
                   `word_sub stackpointer (word 32):int64`] th1 in
  let th3 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[S2N_ES_SUBSUB] th2) in
  GENL [`returnaddress:int64`; `stackpointer:int64`] th3;;

let S2N_ES_CHR_SIM_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_es_chr_contract_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    S2N_ES_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX,
                     S2N_ES_CHR_COR cth)
      [`read X30 s`; `stackpointer:int64`] 2 []);;

(* ------------------------------------------------------------------------- *)
(* The cases. The flag set: the 6 steps of the prologue and of the test, and *)
(* the tail. The flag clear: SEG1, P at the call, the call of the contract,  *)
(* the result named, and the cases of its sign: with the sign bit set SEG2J  *)
(* (Q kept) and the first case of the postcondition; otherwise the facts     *)
(* s2n_es_atoms_gcc13_O2 from Q, the 4 steps (the test, the load, the OR     *)
(* and the store of the flag), the tail.                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_es_b0 = `bit 0 (fl56:byte)`;;
let s2n_es_b31 = `bit 31 (word_zx (x0:int64):int32)`;;

let s2n_es_not_read_conj t =
  is_conj(concl t) &&
  not(can (find_term (fun u ->
        u = `read:(armstate,int64)component->armstate->int64`)) (concl t));;

let S2N_ES_CASE_A =
  FIRST_X_ASSUM(fun th ->
    if concl th = s2n_es_b0 then
      RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO th]) THEN
      REWRITE_TAC[EQT_INTRO th] THEN ASSUME_TAC th
    else NO_TAC);;

let S2N_ES_CASE_B =
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_neg s2n_es_b0 then
      RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th]) THEN
      REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th THEN
      REPEAT(FIRST_X_ASSUM(fun t ->
        if s2n_es_not_read_conj t then STRIP_ASSUME_TAC t else NO_TAC))
    else NO_TAC);;

let S2N_ES_INIT_COMMON =
  S2N_ES_CONTRACTS THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ES_UNGUARD THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_ES_FRAME_DISJOINT) THEN STRIP_TAC THEN
  S2N_ES_SLOT_FACTS;;

let S2N_ES_INITA =
  S2N_ES_CASE_A THEN S2N_ES_CONTRACTS THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun u -> u = `s2n_es_atoms_gcc13_O2`)) (concl th) &&
       not(is_imp(concl th))
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_es_atoms_gcc13_O2] th)
    else NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ES_UNGUARD THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_ES_FRAME_DISJOINT) THEN STRIP_TAC THEN
  S2N_ES_SLOT_FACTS;;

let S2N_ES_INITB = S2N_ES_CASE_B THEN S2N_ES_INIT_COMMON;;

let S2N_ES_TAIL pskt flgt n =
  S2N_ES_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX, S2N_ES_TL)
    (map (s2n_es_inst pskt) (butlast s2n_es_ilist_tl) @ [flgt]) n
    [s2n_es_atoms_gcc13_O2; s2n_es_apart_gcc13_O2] THEN
  S2N_ES_LEFTOVER;;

(* the final goal after the tail, with the witnesses r and e (disj: the   *)
(* postcondition has the case of the exit with -1 first)                     *)

let S2N_ES_FIN3 disj =
  S2N_FINAL_TAC THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t ->
         try (fst(dest_const(rator(rator t))) = "+") &&
             is_numeral(lhand t) && is_numeral(rand t)
         with Failure _ -> false)) (concl th)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th else th) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  (if disj then DISJ2_TAC else ALL_TAC) THEN
  EXISTS_TAC `r:int32` THEN EXISTS_TAC `e:int32` THEN
  ASM_REWRITE_TAC[];;

let S2N_ES_CASE_A_BODY pskt =
  S2N_ES_INITA THEN
  ARM_STEPS_TAC S2N_ES_EX (1--6) THEN S2N_ES_PC_TAC S2N_ES_BITS THEN
  S2N_ES_TAIL pskt `fl56:byte` 7 THEN S2N_ES_FIN3 false;;

let s2n_es_ilist_seg1 =
 [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
  `fl56:byte`; `x19_init:int64`; `x20_init:int64`; `x29_init:int64`];;

let s2n_es_ilist_seg2j =
 [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
  `x0:int64`; `x19_init:int64`; `x20_init:int64`; `x29_init:int64`;
  `(Q:int32->armstate->bool) (word_zx (x0:int64):int32)`];;

(* the result of the call as x0, with Q (word_zx x0) at the state s2 *)

let S2N_ES_W0_TAC =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Var("Q",_),_),s) when s = `s2:armstate` ->
        ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                                READ_ZEROTOP_32] th)
    | _ -> NO_TAC) THEN
  ABBREV_TAC `x0:int64 = read X0 s2`;;

(* the facts s2n_es_atoms_gcc13_O2 at s2 from Q, expanded *)

let S2N_ES_ATOMS_Q =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_forall(concl th) &&
      (let _,b = strip_forall(concl th) in
       is_imp b &&
       (match strip_comb(snd(dest_imp b)) with
          (Const("s2n_es_atoms_gcc13_O2",_),_) -> true
        | _ -> false))) asl) in
    let a = SPECL [`word_zx (x0:int64):int32`; `s2:armstate`] th in
    let qtm = `(Q:int32->armstate->bool) (word_zx (x0:int64):int32)
                (s2:armstate)`
    and ntm = `~bit 31 (word_zx (x0:int64):int32)` in
    STRIP_ASSUME_TAC(REWRITE_RULE[s2n_es_atoms_gcc13_O2]
      (MP a (CONJ (ASSUME qtm) (ASSUME ntm)))));;

(* the byte of the flag after the call, as a value fb *)

let S2N_ES_FLAG_BYTE =
  SUBGOAL_THEN
   `?b:byte. read (memory :> bytes8(word_add conn (word 2056))) s2 = b`
    (X_CHOOSE_TAC `fb:byte`) THENL
   [EXISTS_TAC `read (memory :> bytes8(word_add conn (word 2056))) s2` THEN
    REFL_TAC;
    ALL_TAC];;

(* the byte of the flag after its update (the term that the store leaves), *)
(* and the proof that its bit 0 is set                                       *)

let S2N_ES_FLAG_TERM =
  let l = `read (memory :> bytes8(word_add conn (word 2056))) s6` in
  fun asl ->
    rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = l) asl)));;

let S2N_ES_FLAG_BIT_TAC =
  W(fun (asl,w) ->
    let t = S2N_ES_FLAG_TERM asl in
    SUBGOAL_THEN (mk_icomb(`bit 0`,t)) ASSUME_TAC THENL
     [REWRITE_TAC[BIT_WORD_OR; BIT_WORD_ZX; BIT_WORD_1; DIMINDEX_8;
                  DIMINDEX_32; DIMINDEX_64; ARITH];
      ALL_TAC]);;

let S2N_ES_CASE_B_BODY pskt =
  S2N_ES_INITB THEN
  S2N_ES_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX, S2N_ES_SEG1)
    s2n_es_ilist_seg1 1 [] THEN S2N_ES_LEFTOVER THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 32):int64)`
    ASSUME_TAC THENL [ALIGNED_WORD_TAC; ALL_TAC] THEN
  S2N_ES_KEEP_TAC (ASSUME `s2n_es_kept_gcc13_O2 stackpointer P`)
    `s0:armstate` `s1:armstate` THEN
  S2N_ES_CHR_SIM_TAC THEN S2N_ES_LEFTOVER THEN
  S2N_ES_W0_TAC THEN
  ASM_CASES_TAC s2n_es_b31 THENL
   [S2N_ES_SIM_TAC2 (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ES_EX,
                     S2N_ES_SEG2J) s2n_es_ilist_seg2j 3 [] THEN
    S2N_ES_LEFTOVER THEN S2N_FINAL_TAC THEN
    DISJ1_TAC THEN EXISTS_TAC `word_zx (x0:int64):int32` THEN
    ASM_REWRITE_TAC[];
    S2N_ES_ATOMS_Q THEN S2N_ES_UNGUARD THEN S2N_ES_FLAG_BYTE THEN
    ARM_STEPS_TAC S2N_ES_EX (3--6) THEN S2N_ES_FLAG_BIT_TAC THEN
    W(fun (asl,w) -> S2N_ES_TAIL pskt (S2N_ES_FLAG_TERM asl) 7) THEN
    S2N_ES_FIN3 true];;

let S2N_ES_MAIN pskt =
  ASM_CASES_TAC s2n_es_b0 THENL
   [S2N_ES_CASE_A_BODY pskt; S2N_ES_CASE_B_BODY pskt];;

let S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ES_SETUP THEN ASM_CASES_TAC s2n_es_psk0 THENL
   [S2N_ES_PSK_CASE true THEN S2N_ES_MAIN `word 0:int64`;
    S2N_ES_PSK_CASE false THEN S2N_ES_MAIN `psk:int64`]);;
