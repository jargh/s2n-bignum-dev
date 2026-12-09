(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LOOP OF s2n_negotiate_impl: the proof of                              *)
(* S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT (s2n_negotiate_impl_spec.ml), by    *)
(* induction on the measure bound n.                                         *)
(*                                                                           *)
(* At the loop body (offset 84) the position of the connection in the        *)
(* tables decides (S2N_IMR_LOOP_CASES, a pure lemma):                        *)
(*  - the end of the messages (the entry is APPLICATION_DATA, nothing in     *)
(*    flight, the handshake is done): the branch of offset 124 goes to the   *)
(*    middle of the tail, S2N_IMR_TAIL336X, after the first 11 steps;        *)
(*  - an entry that this side writes: the write pass (the statement          *)
(*    S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2, assumed);                           *)
(*  - an entry that the peer writes, or the TLS 1.2 machine (in both         *)
(*    nothing is in flight): the read pass, S2N_IMR_READ.                    *)
(* The pass ends at the loop body again with a smaller measure (the          *)
(* induction hypothesis), at the end of the loop (the tail, S2N_IMR_TAILX)   *)
(* or in an outcome that ends the call. The postcondition of the loop for    *)
(* the ghost state at the start follows from that for the continuation g1    *)
(* that the pass reaches (tls_cont P cfg g g1): the lifts S2N_IMR_POST_LIFT, *)
(* S2N_DRV_ESCAPE_CONT, S2N_DRV_WFAIL_CONT and S2N_DRV_UFAIL_CONT.           *)
(*                                                                           *)
(* The measure is 32 * the bytes the callback has still to deliver + (32 -   *)
(* the message number): with the message number below 30 it is positive      *)
(* (the case n = 0 is impossible). The pure fact S2N_IMR_FLIGHT_SENDER (the  *)
(* entry at a message in flight is one that the server writes) is proved in  *)
(* s2n_negotiate_impl_flight_proof.ml.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_flight_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Pure facts.                                                               *)
(* ------------------------------------------------------------------------- *)

(* the classification of the position at the loop body: the end of the     *)
(* messages (nothing in flight, the handshake is done), an entry that this  *)
(* side writes, an entry that the peer writes (nothing in flight) and the   *)
(* TLS 1.2 machine (nothing in flight: the position after the entry would   *)
(* be the message number 0 + 1 of the TLS 1.2 tables)                      *)
let S2N_IMR_LOOP_CASES_STMT =
 `!P cfg (g:tls_ghost) (sm:int32) (ht:int32) (mn:int32).
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     s2n_rel_progress (val sm) (val ht) (val mn) (tls_g_tr g) /\
     (val sm = 2 ==> (val ht = 35 \/ val ht = 51) /\
                     val mn < LENGTH(tls13_handshake_gcc13_O2 (val ht))) /\
     (~(tls_g_fl g = [])
      ==> s2n_rel_progress (val sm) (val ht) (val mn + 1)
            (APPEND (tls_g_tr g) (tls_g_fl g)))
     ==> (val sm = 2 /\ tls_g_fl g = [] /\ tls_in_done P cfg g /\
          EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)) = 20) \/
         (val sm = 2 /\
          ~(EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)) = 20) /\
          tls13_sm_writer_gcc13_O2
            (EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht))) = 83) \/
         (val sm = 2 /\
          ~(EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)) = 20) /\
          tls13_sm_writer_gcc13_O2
            (EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht))) = 67 /\
          tls_g_fl g = []) \/
         (~(val sm = 2) /\ tls_g_fl g = [])`;;

let () = if frees S2N_IMR_LOOP_CASES_STMT <> []
         then failwith "S2N_IMR_LOOP_CASES_STMT: free variables";;

(* nothing is in flight unless the writer of the entry is this side: the    *)
(* assumed lemma S2N_IMR_FLIGHT_SENDER of the loop spec                     *)
let S2N_IMR_LOOP_FLNIL_TAC =
  ASM_CASES_TAC `tls_g_fl g = []` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(tls_g_fl g = [])` &&
    has_const_named "tls13_sm_writer_gcc13_O2" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_IMR_LOOP_CASES_TAC0 =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(sm:int32) = 2` THENL
   [FIRST_X_ASSUM(fun smeq ->
      if concl smeq = `val(sm:int32) = 2`
      then RULE_ASSUM_TAC(REWRITE_RULE[smeq]) THEN ASSUME_TAC smeq
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) && has_const_named "LENGTH" (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
    MP_TAC(SPECL [`val(ht:int32)`; `val(mn:int32)`]
                 S2N_IMR_ROW_WRITER_CASES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(tls_g_fl g = [])
      ==> tls13_sm_writer_gcc13_O2
            (EL (val(mn:int32))
                (tls13_handshake_row_gcc13_O2 (val(ht:int32)))) = 83`
     ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                    `val(ht:int32)`; `val(mn:int32)`]
                   S2N_IMR_FLIGHT_SENDER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_imp(concl th) && lhand(concl th) = `~(tls_g_fl g = [])` &&
          has_const_named "s2n_rel_progress" (concl th))) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    STRIP_TAC;
    ALL_TAC];;

let S2N_IMR_LOOP_CASES_TAC1 =
  S2N_IMR_LOOP_CASES_TAC0 THENL
   [(* the end of the messages *)
    SUBGOAL_THEN `tls_g_fl g = []` ASSUME_TAC THENL
     [S2N_IMR_LOOP_FLNIL_TAC; ALL_TAC] THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `val(ht:int32)`; `val(mn:int32)`] S2N_IMW_IN_DONE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP th (ASSUME
      `EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(ht:int32))) =
       20`)));
    (* this side writes *)
    DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    (* the peer writes *)
    SUBGOAL_THEN `tls_g_fl g = []` ASSUME_TAC THENL
     [S2N_IMR_LOOP_FLNIL_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[];
    (* TLS 1.2 *)
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `tls_g_fl g = []` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(tls_g_fl g = [])` &&
      has_const_named "s2n_rel_progress" (concl th))) THEN
    ASM_REWRITE_TAC[s2n_rel_progress; ADD_EQ_0; ARITH_EQ]];;

let S2N_IMR_LOOP_CASES =
  prove(S2N_IMR_LOOP_CASES_STMT, S2N_IMR_LOOP_CASES_TAC1);;

(* the predicates of the writer at the position (s2n_drv_self_writes,       *)
(* s2n_drv_peer_writes) from the entry of the tables and the writer of the  *)
(* entry (the converse of S2N_IMW_SW_FACTS and S2N_IMR_PW_FACTS)            *)
let S2N_IMR_SW_OF = prove
 (`!pc conn (s:armstate) mn32 ht32 sm32.
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes32 (word_add conn (word 2032))) s = mn32 /\
     read (memory :> bytes32 (word_add conn (word 2028))) s = ht32 /\
     read (memory :> bytes32 (word_add conn (word 2060))) s = sm32 /\
     val mn32 < 30 /\ val ht32 < 256 /\ sm32 = word 2 /\
     tls13_sm_writer_gcc13_O2
       (EL (val mn32) (tls13_handshake_row_gcc13_O2 (val ht32))) = 83
     ==> s2n_drv_self_writes pc conn s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_self_writes; s2n_drv_entry_byte] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`; `val(mn32:int32)`; `val(ht32:int32)`; `s:armstate`]
                S2N_IMW_ENTRY_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
    (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int32) = i` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `i:num`; `s:armstate`] S2N_IMW_SMBYTE_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMR_PW_OF = prove
 (`!pc conn (s:armstate) mn32 ht32 sm32.
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes32 (word_add conn (word 2032))) s = mn32 /\
     read (memory :> bytes32 (word_add conn (word 2028))) s = ht32 /\
     read (memory :> bytes32 (word_add conn (word 2060))) s = sm32 /\
     val mn32 < 30 /\ val ht32 < 256 /\
     (sm32 = word 2
      ==> tls13_sm_writer_gcc13_O2
            (EL (val mn32) (tls13_handshake_row_gcc13_O2 (val ht32))) = 67)
     ==> s2n_drv_peer_writes pc conn s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_peer_writes; s2n_drv_entry_byte] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `sm32 = word 2:int32`
    then MP_TAC(MP th (ASSUME `sm32 = word 2:int32`)) else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `val(mn32:int32)`; `val(ht32:int32)`; `s:armstate`]
                S2N_IMW_ENTRY_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
    (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int32) = i` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `i:num`; `s:armstate`] S2N_IMW_SMBYTE_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* the postcondition of the call for a continuation g1 of g is that for g  *)
let S2N_IMR_POST_LIFT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg fr fw conn recvf sendf rctx sctx blocked tlsb eloc io iol inpf
    outpf (heap_repr:H->armstate->bool) (live:H->(int64#num)list) (h':H)
    g g1 g' (oc:tls_oc) (s:armstate).
     tls_cont P cfg g g1 /\
     s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       fr fw conn recvf sendf rctx sctx blocked tlsb eloc io iol inpf outpf
       heap_repr live h' g1 g' oc s
     ==> s2n_drv_post pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg fr fw conn recvf sendf rctx sctx blocked tlsb eloc io iol inpf
       outpf heap_repr live h' g g' oc s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_post] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_CONT_STEP THEN
  EXISTS_TAC `g1:tls_ghost` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the induction.                                             *)
(* ------------------------------------------------------------------------- *)

(* the induction on n with the heap and the ghost state generalised: the     *)
(* induction hypothesis is an instance of the statement for a smaller bound *)
let S2N_IMR_LOOP_PRE_TAC =
  REPEAT GEN_TAC THEN
  MAP_EVERY SPEC_TAC [`g:tls_ghost`,`g:tls_ghost`; `h:H`,`h:H`;
                      `n:num`,`n:num`] THEN
  INDUCT_TAC;;

(* the start at the loop body: the environment, the ghosts of the fields     *)
(* that the code tests, the facts of the invariant (nothing in flight is not *)
(* assumed: the loop body is entered with a message in flight too)          *)
let S2N_IMR_LOOP_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN S2N_IMR_GHOSTS THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `word_zx(x7:int64):int32 = sm32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `read W7 s0 = sm32` then MP_TAC th
                          else NO_TAC) THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_IMW_RW_GHOSTS_TAC;;

(* the measure at s0 in the ghosts *)
let S2N_IMR_MEAS_EQ_TAC =
  SUBGOAL_THEN
   `s2n_drv_measure conn g s0 =
    32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32))`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

(* the case n = 0: the measure is positive (the message number is below 30) *)
let S2N_IMR_BASE_FALSE =
  ARITH_RULE `!m l x. m = 32 * l + (32 - x) /\ x < 30 /\ m <= 0 ==> F`;;

let S2N_IMR_LOOP_BASE_TAC =
  S2N_IMR_LOOP_START_TAC THEN S2N_IMR_MEAS_EQ_TAC THEN
  W(fun (asl,_) ->
    let get c = snd(find (fun (_,th) -> concl th = c) asl) in
    let eq = get `s2n_drv_measure conn g s0 =
                  32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32))`
    and lt = get `val(mn32:int32) < 30`
    and le = get `s2n_drv_measure conn g s0 <= 0` in
    CONTR_TAC(MATCH_MP S2N_IMR_BASE_FALSE (CONJ eq (CONJ lt le))));;

(* the classification of the position: four goals (the end of the messages, *)
(* this side writes, the peer writes, TLS 1.2)                              *)
let S2N_IMR_LOOP_CASES_ASM_TAC =
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`; `sm32:int32`;
                `ht32:int32`; `mn32:int32`] S2N_IMR_LOOP_CASES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> ACCEPT_TAC
          (MP th (ASSUME `val(sm32:int32) = 2`)) ORELSE NO_TAC);
        FIRST_ASSUM(fun th -> ACCEPT_TAC
          (CONJUNCT2(MP th (ASSUME `val(sm32:int32) = 2`))))];
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

let S2N_IMR_LOOP_SM2_TAC =
  SUBGOAL_THEN `sm32 = word 2:int32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `val(sm32:int32) = 2`
                then ACCEPT_TAC(EQ_MP (SPEC `sm32:int32` S2N_IMR_VAL2) th)
                else NO_TAC); ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The closers: the postcondition of the loop at the state sv from the       *)
(* outcomes of a pass, of the next iteration or of a tail, which are about   *)
(* g1 (a continuation of g: tls_cont P cfg g g1) or g itself.                *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_RET_CLOSE_TAC (g1:term option) (th:thm) : tactic =
  let cs = CONJUNCTS th in
  MAP_EVERY ASSUME_TAC (butlast cs) THEN
  X_CHOOSE_THEN `h2:H` (X_CHOOSE_THEN `g2:tls_ghost`
    (X_CHOOSE_THEN `oc2:tls_oc` STRIP_ASSUME_TAC)) (last cs) THEN
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `h2:H` THEN EXISTS_TAC `g2:tls_ghost` THEN
         EXISTS_TAC `oc2:tls_oc` THEN
         (match g1 with
            None -> FIRST_ASSUM ACCEPT_TAC
          | Some g1t ->
              MATCH_MP_TAC S2N_IMR_POST_LIFT THEN EXISTS_TAC g1t THEN
              CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)];;

let s2n_imr_is_cont g1t th =
  match concl th with
    Comb(Comb(Comb(Comb(Const("tls_cont",_),_),_),_),b) -> b = g1t
  | _ -> false;;

(* from the disjunction th0 of outcomes (the return, the escape, the        *)
(* failure of the write path, the failure of a callee) to the postcondition *)
let s2n_imr_closer (g1:term option) (th0:thm) : tactic =
  fun (asl,w as gl) ->
    let cont = match g1 with
        None -> None
      | Some g1t -> Some(snd(find (fun (_,th) -> s2n_imr_is_cont g1t th)
                               asl)) in
    let lift lemma th =
      match cont with None -> th | Some c -> MATCH_MP lemma (CONJ c th) in
    let rec go th =
      let c = concl th in
      if is_disj c then DISJ_CASES_THEN2 go go th
      else
        let hd = fst(strip_comb c) in
        let nm = if is_const hd then fst(dest_const hd) else "" in
        if nm = "s2n_drv_escape" then
          DISJ2_TAC THEN DISJ1_TAC THEN
          ACCEPT_TAC(lift S2N_DRV_ESCAPE_CONT th)
        else if nm = "s2n_drv_wfail" then
          DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
          ACCEPT_TAC(lift S2N_DRV_WFAIL_CONT th)
        else if nm = "s2n_drv_ufail" then
          DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
          ACCEPT_TAC(lift S2N_DRV_UFAIL_CONT th)
        else S2N_IMR_RET_CLOSE_TAC g1 th in
    go th0 gl;;

let s2n_imr_post_at (sv:term) asl =
  snd(find (fun (_,th) ->
    is_disj(concl th) && has_const_named "s2n_drv_ufail" (concl th) &&
    free_in sv (concl th)) asl);;

(* the end of the next iteration or of a tail: the frame and the closers *)
let S2N_IMR_END_TAC (g1:term option) (sv:term) : tactic =
  S2N_IMW_G_FINAL_TAC sv THEN
  (fun (asl,w as gl) -> s2n_imr_closer g1 (s2n_imr_post_at sv asl) gl);;

(* the postcondition of a pass at sv: the continuation (two goals: the loop  *)
(* body and the end of the loop, with h1, g1 chosen and the facts of the     *)
(* disjunct among the assumptions) or an outcome that ends the call          *)
let S2N_IMR_PASS_POST_TAC (cont84:tactic) (cont328:tactic) (sv:term) : tactic =
  fun (asl,w as gl) ->
    DISJ_CASES_THEN2
      (fun cth ->
         (X_CHOOSE_THEN `h1:H` (X_CHOOSE_THEN `g1:tls_ghost` STRIP_ASSUME_TAC)
           cth) THENL [cont84; cont328])
      (fun rest ->
         S2N_IMW_G_FINAL_TAC sv THEN s2n_imr_closer None rest)
      (s2n_imr_post_at sv asl) gl;;

(* ------------------------------------------------------------------------- *)
(* After a pass: the next iteration or the tail from the state s1.           *)
(* ------------------------------------------------------------------------- *)

let s2n_imr_is_ih th =
  let c = concl th in
  is_forall c &&
  (let b = snd(strip_forall c) in
   is_imp b &&
   (match fst(strip_comb(rand b)) with
      Const("ensures",_) -> true
    | _ -> false));;

let S2N_IMR_LOOP_HEADSPLIT_TAC (sn:string) =
  W(fun (asl,w) ->
    let sv = mk_var(sn,`:armstate`) in
    let head = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_head" (concl th) && rand(concl th) = sv) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_head] head)));;

let S2N_IMR_MEAS_LEMMA =
  ARITH_RULE `!m1 m m0 n. m1 < m /\ m0 = m /\ m0 <= SUC n ==> m1 <= n`;;

(* the facts of the state before a pass carried to the state after it, the  *)
(* old state forgotten (a call of the write or read pass is a call with the *)
(* frame of the loop)                                                       *)
let S2N_IMR_CARRY_TAC (sv:term) (sv':term) =
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  ALLOC_CALL_UPDATE_TAC ex sv sv' THEN
  DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* the next iteration: the induction hypothesis at the head of g1 (the      *)
(* measure of g1 at s1 is at most n: it is below the measure of g at s0,    *)
(* which is at most n + 1)                                                  *)
let S2N_IMR_LOOP_CONT84_TAC =
  S2N_IMR_LOOP_HEADSPLIT_TAC "s1" THEN
  SUBGOAL_THEN `s2n_drv_measure conn g1 s1 <= n` ASSUME_TAC THENL
   [W(fun (asl,_) ->
      let get c = snd(find (fun (_,th) -> concl th = c) asl) in
      let lt = snd(find (fun (_,th) ->
        match concl th with
          Comb(Comb(Const("<",_),
                    Comb(Comb(Comb(Const("s2n_drv_measure",_),_),_),_)),_) ->
            true
        | _ -> false) asl)
      and eq = get `s2n_drv_measure conn g s0 =
                    32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32))`
      and le = get `s2n_drv_measure conn g s0 <= SUC n` in
      ACCEPT_TAC(MATCH_MP S2N_IMR_MEAS_LEMMA (CONJ lt (CONJ eq le))));
    ALL_TAC] THEN
  S2N_IMR_CARRY_TAC `s0:armstate` `s1:armstate` THEN
  W(fun (asl,w) ->
    let ih = snd(find (fun (_,th) -> s2n_imr_is_ih th) asl) in
    S2N_IMR_T_CONT_TAC (ex,ih) [`h1:H`; `g1:tls_ghost`] 2) THEN
  S2N_IMR_END_TAC (Some `g1:tls_ghost`) `s2:armstate`;;

(* the end of the loop: the tail *)
let S2N_IMR_LOOP_CONT328_TAC =
  S2N_IMR_LOOP_HEADSPLIT_TAC "s1" THEN
  S2N_IMR_CARRY_TAC `s0:armstate` `s1:armstate` THEN
  S2N_IMR_T_CONT_TAC (ex,S2N_IMR_TAILX)
    (s2n_imw_ilist S2N_IMR_TAILX
       ["P",imwP; "g",`g1:tls_ghost`; "h",`h1:H`]) 2 THEN
  S2N_IMR_END_TAC (Some `g1:tls_ghost`) `s2:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The four cases.                                                           *)
(* ------------------------------------------------------------------------- *)

(* this side writes the entry: the write pass *)
let S2N_IMR_LOOP_SELF_TAC =
  S2N_IMR_LOOP_SM2_TAC THEN
  SUBGOAL_THEN `s2n_drv_self_writes pc conn s0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`; `mn32:int32`;
                  `ht32:int32`; `sm32:int32`] S2N_IMR_SW_OF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_IMR_T_CONT_TAC (ex,S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2)
    (s2n_imw_ilist S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2
       ["P",imwP;
        "n",`32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32))`]) 1 THEN
  S2N_IMR_PASS_POST_TAC S2N_IMR_LOOP_CONT84_TAC S2N_IMR_LOOP_CONT328_TAC
    `s1:armstate`;;

(* the peer writes the entry or the machine is TLS 1.2 (nothing in flight): *)
(* the read pass                                                            *)
let S2N_IMR_LOOP_PW_TAC (peer:bool) =
  SUBGOAL_THEN `s2n_drv_peer_writes pc conn s0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`; `mn32:int32`;
                  `ht32:int32`; `sm32:int32`] S2N_IMR_PW_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             DISCH_TAC THEN
             (if peer then FIRST_ASSUM ACCEPT_TAC
              else CONTR_TAC(MP (NOT_ELIM(ASSUME `~(val(sm32:int32) = 2)`))
                     (EQ_MP (SYM(SPEC `sm32:int32` S2N_IMR_VAL2))
                            (ASSUME `sm32 = word 2:int32`))))];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let S2N_IMR_LOOP_READ_CALL_TAC (peer:bool) =
  S2N_IMR_LOOP_PW_TAC peer THEN
  S2N_IMR_HEAD_AT2_TAC "s0" `g:tls_ghost` THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let fl = snd(find (fun (_,th) -> concl th = `tls_g_fl g = []`) asl) in
    ASSUME_TAC(MP (MATCH_MP S2N_IMR_INV_WIRE inv) fl)) THEN
  S2N_IMR_T_CONT_TAC (ex,S2N_IMR_READ)
    (s2n_imw_ilist S2N_IMR_READ
       ["P",imwP;
        "n",`32 * LENGTH(tls_g_inp g) + (32 - val(mn32:int32))`]) 1 THEN
  S2N_IMR_PASS_POST_TAC S2N_IMR_LOOP_CONT84_TAC S2N_IMR_LOOP_CONT328_TAC
    `s1:armstate`;;

let S2N_IMR_LOOP_PEER_TAC =
  S2N_IMR_LOOP_SM2_TAC THEN S2N_IMR_LOOP_READ_CALL_TAC true;;

let S2N_IMR_LOOP_T12_TAC = S2N_IMR_LOOP_READ_CALL_TAC false;;

(* the end of the messages: the first 11 steps of the loop body (the entry  *)
(* of the table is the end of the messages: the branch of offset 124 is     *)
(* taken) and the tail from offset 336                                      *)
let S2N_IMR_LP_PCNORM_TAC (sv:term) (regs:term list) =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && mem (lhand c) (map (fun r -> list_mk_icomb "read" [r;sv])
      regs)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th)
    else th);;

let S2N_IMR_LOOP_END_TAC =
  S2N_IMR_LOOP_SM2_TAC THEN
  S2N_IMW_HEAP_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  S2N_IMR_ENTRY_TAC THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                                         (val(ht32:int32)))` THEN
  SUBGOAL_THEN `word i:int32 = word 20` ASSUME_TAC THENL
   [AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--3) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [4] THEN S2N_IMR_LP_PCNORM_TAC `s4:armstate` [`X20`] THEN
  ARM_STEPS_TAC ex (5--11) THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s11:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s11:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s11" `g:tls_ghost` THEN
  S2N_IMR_T_CONT_TAC (ex,S2N_IMR_TAIL336X)
    (s2n_imw_ilist S2N_IMR_TAIL336X ["P",imwP]) 12 THEN
  S2N_IMR_END_TAC None `s12:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The loop.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_LOOP_TAC =
  S2N_IMR_LOOP_PRE_TAC THENL
   [S2N_IMR_LOOP_BASE_TAC;
    S2N_IMR_LOOP_START_TAC THEN S2N_IMR_MEAS_EQ_TAC THEN
    S2N_IMR_LOOP_CASES_ASM_TAC THENL
     [S2N_IMR_LOOP_END_TAC; S2N_IMR_LOOP_SELF_TAC;
      S2N_IMR_LOOP_PEER_TAC; S2N_IMR_LOOP_T12_TAC]];;

let S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2 =
  prove(S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2_STMT, S2N_IMR_LOOP_TAC);;
