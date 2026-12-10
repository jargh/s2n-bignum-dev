(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 9 of 10 of the tactics and the lemmas for the proofs of the paths of *)
(* the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_08.ml";;

(* ------------------------------------------------------------------------- *)
(* The configuration at the end of a path that fails (the failed outcome of  *)
(* the post of s2n_handshake_message_process has s2n_cfg_ok and the block of *)
(* the configuration live): from the invariant at the head of the pass and   *)
(* the regions that the callees write (the stack window, the TLS block and   *)
(* the stuffer area), with the bit 0 of the flags bytes of the stuffers kept.*)
(* ------------------------------------------------------------------------- *)

let S2N_MP_FAIL_CFG_STMT =
 `!pc imp hs12 sm12 sk w cbw stackpointer tlsb ea el ev ka kl conn blocked io
   iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
   (heap_repr:H->armstate->bool) live alloc free (h:H) mdr (mo:num->K) mds H
   HL aeadv blkv (cipv:num->int64->C option) (ao:num->L) aeads SEAL OPEN kv
   (kko:num->M) pub pt dh ptv kct kss pkv scv mpc ksz (sko:num->N) SIGN dps
   xv (xo:num->X) dhv (dho:num->D) (rko:num->R) (ro:num->Q) tl tt P cfg g
   (hb:byte list) (d:byte list) s s'.
    s2n_srv_env_hyp pc imp sk w cbw stackpointer tlsb ea el ev ka kl conn
      blocked io iol eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr
      regions align heap_repr live alloc free mdr mo mds H HL aeadv blkv cipv
      ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN
      dps xv xo dhv dho rko ro tl tt /\
    heap_repr h s /\
    s2n_drv_inv_mid pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
      cfg conn recvf sendf rctx sctx io iol inpf outpf live h g hb d s /\
    val conn + s2n_connection_size <= 2 EXP 64 /\
    ALL (nonoverlapping (conn,s2n_connection_size))
        [word_sub stackpointer (word(sk + w)),sk + w;
         tlsb,libs2n_tls_size;
         read (memory :> bytes64
           (word_add conn (word s2n_connection__in__blob__data))) s,
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__in__high_water_mark))) s);
         read (memory :> bytes64
           (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
         val(read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__io__blob__size)))
           s)] /\
    (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                SP] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       (APPEND (s2n_mp_wbuf conn s)
               [word_sub stackpointer (word(sk + w)),sk + w;
                tlsb,libs2n_tls_size]))) s s' /\
    s2n_mp_bits conn s s'
    ==> s2n_cfg_ok pc conn s' /\
        MEM (read (memory :> bytes64
               (word_add conn (word s2n_connection__config))) s',
             s2n_config_size) (live h)`;;

let S2N_MP_FAIL_CFG = prove
 (S2N_MP_FAIL_CFG_STMT,
  S2N_MP_OK_INTRO_TAC THEN
  S2N_MP_OK_APART_TAC THEN
  S2N_MP_OK_AGREE_TAC THEN
  S2N_MP_OK_KBL_TAC THEN
  S2N_MP_OK_KS_TAC THEN
  FIRST_ASSUM(fun th ->
    if s2n_mp_hd (concl th) = "s2n_mp_K" && rand(concl th) = `s':armstate`
    then MP_TAC(REWRITE_RULE[s2n_mp_K; s2n_mp_heap_k; LET_DEF; LET_END_DEF] th)
    else NO_TAC) THEN
  STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* the configuration facts at the final state se of a failing leaf as two    *)
(* assumptions (before the post is split)                                    *)

let S2N_MP_FAIL_CFG_FACTS_TAC se =
  W(fun (asl,_) ->
    let ghs = s2n_mp_gh_rules asl in
    let ok = SPECL (S2N_MP_OK_ARGS_D se) S2N_MP_FAIL_CFG in
    let ant,cn = dest_imp(concl ok) in
    let p11 = find (fun c ->
      match strip_comb c with
        Const("ALL",_),_ -> true | _ -> false) (conjuncts ant) in
    S2N_MP_WBUF_FRAME_TAC se THEN
    SUBGOAL_THEN p11 ASSUME_TAC THENL
     [REWRITE_TAC ghs THEN S2N_MP_P11_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(mk_comb(`s2n_mp_bits`,`conn:int64`),
                   `s0:armstate`),se)) ASSUME_TAC THENL
     [REWRITE_TAC[s2n_mp_bits] THEN REWRITE_TAC ghs THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN cn ASSUME_TAC THENL
     [MATCH_MP_TAC ok THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = cn then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
      else NO_TAC));;

(* the prelude of a failing leaf (as that of the exits): the stack addresses *)
(* in the form of the entry, the facts of the blob of handshake.io, and the *)
(* apartness of the connection from the stack window, the TLS block and the *)
(* blobs *)

let S2N_MP_APART1_TAC =
  W(fun (asl,_) ->
    if exists (fun (_,th) ->
         match concl th with
           Comb(Comb(Const("EX",_),Comb(Const("contained",_),c)),_) ->
             c = `(conn:int64,4280)`
         | _ -> false) asl
    then ALL_TAC else S2N_MP_APART_TAC);;

let S2N_MP_RW_FACTS1_TAC =
  W(fun (asl,_) ->
    if exists (fun (_,th) ->
         concl th = `(idata:int64) = word 0 ==> (ihwm:int32) = word 0`) asl
    then ALL_TAC else S2N_MP_RW_FACTS_TAC);;

let S2N_MP_FAIL_PRE_TAC =
  S2N_MP_APART1_TAC THEN S2N_MP_RW_FACTS1_TAC THEN
  S2N_MP_STACK_CANON_FROM "s0" THEN
  S2N_MP_HIOBLOB_FACT_TAC THEN S2N_MP_TAIL_REGIONS_TAC THEN
  S2N_MP_HIOBLOB_REGION_TAC;;

(* the post of a failing leaf (g' = g, the heap kept): w is the list of the *)
(* regions that the code wrote *)

let S2N_MP_FAIL_FINAL_TAC w =
  S2N_MP_FRAME_FACT_TAC w THEN
  W(fun (asl,g) ->
    let se = rand(lhand(fst(dest_conj(fst(dest_disj g))))) in
    SUBGOAL_THEN (s2n_mp_at se `(heap_repr:H->armstate->bool) h s9`)
      ASSUME_TAC THENL [S2N_MP_HEAP_KEEP_TAC; ALL_TAC] THEN
    S2N_MP_FAIL_CFG_FACTS_TAC se) THEN
  DISJ1_TAC THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  EXISTS_TAC `g:tls_ghost` THEN REWRITE_TAC[s2n_drv_mp_post] THEN
  EXISTS_TAC `h:H` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,g) ->
        let e = rand(rand g) in
        let th = snd(find (fun (_,th) ->
          is_eq(concl th) && lhand(concl th) = e) asl) in
        SUBST1_TAC th THEN MATCH_MP_TAC S2N_MP_NOT_BLOCKED THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);
      MATCH_MP_TAC S2N_MP_FAILED_STEP THEN
      EXISTS_TAC `APPEND (hb:byte list) (d:byte list)` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]];;

let S2N_MP_FAIL_LEAF w =
  S2N_MP_FAIL_PRE_TAC THEN S2N_MP_FINAL_TAC THEN S2N_MP_FAIL_FINAL_TAC w;;

(* T1a with the side goal of the copy of nothing (primed substitutions)      *)

let S2N_MP_T1A_TAC' =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPA') [] THEN
  S2N_MP_T1A_PC_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [];;

(* a failing leaf after the copies (the states of the paths of a complete    *)
(* message): as S2N_MP_FAIL_LEAF with the leaves of the frame in the region  *)
(* facts *)

let S2N_MP_FAIL_LEAF2 w =
  S2N_MP_FAIL_PRE_TAC THEN S2N_MP_FINAL2_TAC THEN S2N_MP_FAIL_FINAL_TAC w;;

let S2N_MP_M6_LEAF2 = S2N_MP_RUN0 THEN S2N_MP_FAIL_LEAF2 s2n_mp_hr_w;;

(* the pointer of the handler in the table is the handler of the entry: the  *)
(* fact about the slot gets the numeral of the case (offth)                  *)

let S2N_MP_HFACT_REWRITE_TAC =
  W(fun (asl,w) ->
    let offth = s2n_mp_asm_p asl (fun c -> is_eq c &&
      s2n_mp_hd (lhand c) = "tls13_sm_handler_offset_gcc13_O2" &&
      (rand c = mk_small_numeral (layout "s2n_establish_session") ||
       rand c = mk_small_numeral (layout "s2n_tls13_client_finished_recv"))) in
    let hfacts = filter (fun (_,th) ->
      let c = concl th in
      is_eq c && has_const_named "bytes64" c &&
      free_in `tls13_sm_handler_gcc13_O2` c) asl in
    MAP_EVERY (fun (_,th) ->
      FIRST_X_ASSUM(fun t ->
        if concl t = concl th then
          (let t' = REWRITE_RULE[tls13_sm_handler_gcc13_O2; offth; ARITH_EQ;
                                 COND_CLAUSES] t in
           (* the address in the form that the simulation computes: the      *)
           (* entry plus the mode (0) shifted, plus 8 *)
           let addr = rand(rand(rand(rator(lhand(concl t'))))) in
           let ent = lhand addr in
           let addr' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                         mk_comb(mk_comb(`word_add:int64->int64->int64`,ent),
                                 `word 0:int64`)),rand addr) in
           let eqth = REWRITE_CONV[WORD_ADD_0] addr' in
           MAP_EVERY ASSUME_TAC [t'; PURE_REWRITE_RULE[GSYM eqth] t'])
        else NO_TAC)) hfacts);;


(* the dispatch: the entry facts, the run to the load of the pointer of the *)
(* handler (the store of the argument at the offset 568 erases the memory *)
(* facts of the entry: they are derived again from the table at the state *)
(* before the load) and the run to the entry of the handler *)

let S2N_MP_DISPATCH3_TAC hname =
  S2N_MP_DISPATCH_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430308+12] THEN
  S2N_MP_T13_FLD_TAC THEN S2N_MP_HFACT_REWRITE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [layout hname];;

(* ------------------------------------------------------------------------- *)
(* The proof of the loop statement, by paths: helpers of the leaves.         *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_HI_CONST k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
            S2N_WORD_HI_LEMMA));;

let s2n_mp_rt_pc_tac =
  let rt13 = `tls13_sm_record_type_gcc13_O2 (EL (val (mn32:int32))
    (tls13_handshake_row_gcc13_O2 (val (ht32:int32))))` in
  let bnd = CONJUNCT1 (SPEC `EL (val (mn32:int32))
    (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))`
    TLS13_SM_BOUNDS_GCC13_O2) in
  S2N_PC_TAC[MP (SPECL [rt13; `23`] S2N_MP_CMP_BYTE) (CONJ bnd (ARITH_RULE `23
    < 256`))];;

let s2n_mp_hr_w = `[word_sub stackpointer (word (sk + 130720)),sk + 130720;
                    tlsb:int64,36; conn:int64,4280;
                    iodata:int64,val(iosz:int32)]`;;

let S2N_MP_M2_LEAF =
  S2N_MP_FAIL_LEAF `[tlsb:int64,36]`;;

(* from the record type test (TLS 1.3 or TLS 1.2) on *)

let S2N_MP_HEAD13_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_MP_T13_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [429880] THEN
  S2N_MP_T13_RT_TAC THEN S2N_MP_RUN0 THEN
  ASM_CASES_TAC
   `tls13_sm_record_type_gcc13_O2 (EL (val (mn32:int32))
      (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))) = 23` THENL
   [s2n_mp_rt_pc_tac THEN S2N_MP_RUN0 THEN S2N_MP_M2_LEAF;
    s2n_mp_rt_pc_tac THEN S2N_MP_RUN0];;

let S2N_MP_HEAD12_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_MP_T12_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [429880] THEN
  S2N_MP_T12_RT_TAC THEN S2N_MP_RUN0;;

(* the test of handshake.io: iorc = 0, header complete (T1) or not (T2) *)

let S2N_MP_HDRTEST_TAC =
  SUBGOAL_THEN `iorc:int32 = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `3 < val(iowc:int32)` THENL
   [S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_MP_HI_CONST 3];
    S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_MP_HI_CONST 3]];;

(* the header is complete in handshake.io: parse, check the length, copy the *)
(* bytes of `in` that the message needs *)

(* ------------------------------------------------------------------------- *)
(* The position of the connection after a receive handler (the first hello   *)
(* may switch the tables): ghosts for the three fields at the return of the  *)
(* handler, the facts from the invariant (s2n_srv_fields_in) and from the    *)
(* position of the message in flight (s2n_srv_fl_pos), and the facts about   *)
(* the entry of the table at that position (the name of the message, the     *)
(* conjuncts (b), (d) of the contract of s2n_finish_read).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_RP_SM2 = prove
 (`!sm t mn tr (e:tls_ev).
     s2n_rel_progress sm t (mn + 1) (APPEND tr [e]) ==> sm = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_ARITH_TAC);;

(* the entry of the table at the position of a message in flight:            *)
(* S2N_MP_POS_ENTRY of part54b.ml *)

let S2N_MP_VAL_IS2 = prove
 (`!x:int32. val x = 2 ==> x = word 2`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* tls_handshake (type, body) of the message u: the form in the contract of  *)
(* the handler is u itself                                                   *)

let s2n_mp_eq_hs asl =
  let complete = s2n_mp_asm asl `tls_hs_complete (APPEND (hb:byte list) d)` in
  let hdth = SYM(s2n_mp_asm_p asl (fun c ->
    is_eq c && lhand c = s2n_mp_hd_hh () &&
    (rand c = `word 1:byte` || rand c = `word 20:byte`))) in
  let hdapp = s2n_mp_hdapp asl in
  REWRITE_RULE[hdapp; SYM hdth]
    (MP (SPEC `APPEND (hb:byte list) d` S2N_MP_HS_OF_COMPLETE) complete);;

let s2n_mp_pos_ghosts =
  [2060, `smh:int32`; 2028, `hth:int32`; 2032, `mnh:int32`];;

(* the ghosts of the fields at the return of the handler (state sh), and the *)
(* facts about them: val smh = 2 (the message in flight is at a position of  *)
(* the TLS 1.3 tables), the bounds of the handshake type and of the message  *)
(* number, and the entry of the table at that position *)

(* the shape of the trace at a ClientHello, from the fields of the position  *)
(* (fiG: s2n_srv_fields_in conn (tls_g_tr g) sh), the old view of the        *)
(* message and the next event (hdd: HD (hb ++ d) = word 1 or word 20)        *)

let s2n_mp_shape_of asl fiG hdd =
  let view_old = s2n_mp_asm_p asl (fun c ->
    is_exists c && has_const_named "tls_view_mid" c &&
    free_in `APPEND (hb:byte list) d` c &&
    not (free_in `EvMsg T (APPEND (hb:byte list) d)` c)) in
  let nxt = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_next_event") in
  let nxtHD = REWRITE_RULE[SYM hdd] nxt in
  MATCH_MP S2N_MP_SHAPE_IMP (end_itlist CONJ [view_old; fiG; nxtHD]);;

let S2N_MP_POSGHOST_TAC =
  W(fun (asl,w) ->
    let sh = s2n_mp_cur_s w in
    MAP_EVERY (fun (k,v) ->
      SUBGOAL_THEN (mk_exists(v, mk_eq(s2n_mp_rd32 k sh, v)))
        (X_CHOOSE_THEN v ASSUME_TAC) THENL
       [EXISTS_TAC (s2n_mp_rd32 k sh) THEN REFL_TAC; ALL_TAC])
      s2n_mp_pos_ghosts) THEN
  W(fun (asl,w) ->
    let sh = s2n_mp_cur_s w in
    let ghs = map (fun (k,v) ->
      s2n_mp_asm asl (mk_eq(s2n_mp_rd32 k sh,v))) s2n_mp_pos_ghosts in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sh (concl th))
      asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let rest = REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] (el 1 split) in
    let fi = find (fun th -> s2n_mp_hd (concl th) = "s2n_srv_fields_in")
                  (CONJUNCTS rest) in
    let fi' = REWRITE_RULE (ghs @ S2N_MP_GHOST_FIELDS @
                [s2n_srv_fields_in; LET_DEF; LET_END_DEF]) fi in
    let cs = CONJUNCTS fi' in
    let t256 = el 2 cs and mn30 = el 3 cs and rp1 = el 4 cs
    and pos = el 5 cs in
    let flpos = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_fl_pos" && vfree_in sh (concl th)) asl)
        in
    let eq_hs = s2n_mp_eq_hs asl in
    let flpos' = REWRITE_RULE (ghs @ [s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF;
      LET_END_DEF;
                                      NOT_CONS_NIL; eq_hs]) flpos in
    let sm2 = MATCH_MP S2N_MP_RP_SM2 flpos' in
    let smw = MATCH_MP S2N_MP_VAL_IS2 sm2 in
    (* the entry of the table at the position: writer 'C', record type 22, *)
    (* the message type of u *)
    let hdth = s2n_mp_asm_p asl (fun c ->
      is_eq c && lhand c = s2n_mp_hd_hh () &&
      (rand c = `word 1:byte` || rand c = `word 20:byte`)) in
    let hdapp = s2n_mp_hdapp asl in
    let hdd = TRANS hdapp hdth in
    let hddisj =
      if rand(concl hdth) = `word 1:byte`
      then DISJ1 hdd `HD (APPEND (hb:byte list) d) = word 20`
      else DISJ2 `HD (APPEND (hb:byte list) d) = word 1` hdd in
    (* the shape of the trace at a ClientHello (for the wire of the new      *)
    (* trace: S2N_MP_SHAPE_IMP, with the position fields of the handler's *)
    (* post, the old view of the message and the next event) *)
    let shape = s2n_mp_shape_of asl (REWRITE_RULE S2N_MP_GHOST_FIELDS fi) hdd
      in
    let rp1' = REWRITE_RULE[sm2] rp1 and rp2' = REWRITE_RULE[sm2] flpos' in
    let posc = CONJUNCTS (MP pos sm2) in
    let entry = MP (SPECL [`tls_g_tr (g:tls_ghost)`; `APPEND (hb:byte list) d`;
                           `val(hth:int32)`; `val(mnh:int32)`]
                             S2N_MP_POS_ENTRY)
                   (end_itlist CONJ [s2n_mp_asm asl `tls_hs_complete (APPEND
                     (hb:byte list) d)`;
                                     rp1'; rp2'; el 0 posc; el 4 posc; hddisj])
                                       in
    MAP_EVERY ASSUME_TAC [t256; mn30; rp1; pos; flpos'; sm2; smw; shape] THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS entry));;

(* the entry of the table of handshakes and the name of the message, at the  *)
(* position of the ghosts                                                    *)

let S2N_MP_T13_FACTG_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    MP_TAC(SPECL [`pc:num`; `mnh:int32`; `hth:int32`; s] S2N_MP_T13_ENTRY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th ->
          if concl th = `val (mnh:int32) < 30` then MP_TAC th else NO_TAC) THEN
        ARITH_TAC];
      DISCH_THEN ASSUME_TAC]);;

(* the form of the address that the simulation computes for the load of the  *)
(* name (ldr x1,[x1,x3,lsl 3])                                               *)

let S2N_MP_NAMEADDR2 = prove
 (`!pc st. word_add (word_add (word pc:int64) (word 1022432))
                    (word_shl (word_zx (word st:int32):int64) 3) =
           word_add (word pc) (word (1022432 +
             8 * val (word_zx (word st:int32):int64)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!x:int64. word_shl x 3 = word (8 * val x)` ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let S2N_MP_NAMES_READ2 =
  GENL [`pc:num`; `s:armstate`; `st:num`]
    (REWRITE_RULE[S2N_MP_NAMEADDR2] (SPEC_ALL S2N_MP_NAMES_READ));;

let S2N_MP_NAME_READG_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    MP_TAC(SPECL [`pc:num`; s;
                  `EL (val(mnh:int32)) (tls13_handshake_row_gcc13_O2
                      (val(hth:int32)))`] S2N_MP_NAMES_READ2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mnh:int32) < 30` then MP_TAC th
          else NO_TAC) THEN ARITH_TAC];
      DISCH_THEN ASSUME_TAC]);;

let S2N_MP_NAME_NZG_TAC =
  W(fun (asl,w) ->
    let sck = s2n_mp_cur_s w in
    let x1 = mk_comb(`read X1:armstate->int64`,sck) in
    SUBGOAL_THEN (mk_neg(mk_eq(x1,`word 0:int64`))) ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = x1
        then REWRITE_TAC[th] else NO_TAC) THEN
      MATCH_MP_TAC S2N_MP_NAME_NZ THEN CONJ_TAC THENL
       [S2N_MP_ARITH_WITH [`pc + 1221912 <= 2 EXP 64`];
        MATCH_MP_TAC S2N_MP_ROW_BOUND THEN
        FIRST_ASSUM(fun th ->
          if concl th = `val (mnh:int32) < 30` then MP_TAC th
          else NO_TAC) THEN ARITH_TAC];
      ALL_TAC] THEN
    (* the same fact for the value of the register (the simulation rewrites  *)
    (* the argument of the callee with the value first) *)
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = x1 then
        W(fun (asl,_) ->
          let nz = snd(find (fun (_,t) ->
            concl t = mk_neg(mk_eq(x1,`word 0:int64`))) asl) in
          ASSUME_TAC(REWRITE_RULE[th] nz))
      else NO_TAC));;

(* after a receive handler that succeeded, at the state sh: the ghosts of    *)
(* the position, the blinding (a NULL guard), the lookup of the name of the  *)
(* message (not NULL), the checkpoint call *)

let S2N_MP_POST_HANDLER2_PRE_TAC =
  S2N_MP_POSGHOST_TAC THEN S2N_MP_ENV_AT_TAC THEN
  W(fun (asl,w) ->
    let sh = s2n_mp_cur_s w in
    S2N_MP_W0_ZERO_TAC sh THEN
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_POST) [] THEN
    S2N_PC_TAC[REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(conn:int64 = word 0)`)]
      THEN
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_POST) [430400] THEN
    S2N_MP_T13_FACTG_TAC THEN
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_POST) [430404] THEN
    S2N_MP_NAME_READG_TAC THEN
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_POST) [608736] THEN
    S2N_MP_NAME_NZG_TAC);;

(* the GOT slot of clock_gettime at the state of the call of the checkpoint, *)
(* from the environment of the invariant of the call (the statement of the   *)
(* callee needs it) *)

let S2N_MP_CK_GOT_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let sendin = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sc (concl th))
      asl) in
    let split = CONJUNCTS(REWRITE_RULE[S2N_HSL_INV_SPLIT] sendin) in
    let rest = REWRITE_RULE[s2n_hsl_rest; s2n_srv_mem_in] (el 1 split) in
    let env = find (fun th -> s2n_mp_hd (concl th) = "s2n_srv_env")
                   (CONJUNCTS rest) in
    ASSUME_TAC(MATCH_MP S2N_MP_ENV_GOT_CLOCK env));;

(* ------------------------------------------------------------------------- *)
(* The call of s2n_finish_read after a receive handler that succeeded, with *)
(* the contract of version 2 (s2n_hsl_finish_read2_spec.ml): the instance
   for *)
(* the message of the pass and the facts of its precondition at the state of *)
(* the call: the position (s2n_srv_fl_pos), the required hashes, the entry
   of *)
(* the table at the position. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_fr_contract2 =
  REWRITE_RULE[s2n_hs_finish_read_contract2]
    (MP (INST [`130624`,`n:num`] (SPEC_ALL S2N_HSL_FINISH_READ_CONTRACT2))
        (EQT_ELIM(NUM_REDUCE_CONV `2080 <= 130624`)));;

let s2n_mp_fr_ens2 asl sc =
  let hr = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Var("heap_repr",_),_),s) -> s = sc | _ -> false) asl) in
  let h' = rand(rator(concl hr)) in
  let m = `APPEND (hb:byte list) d` in
  let gF = `TlsGhost (tls_g_ss (g:tls_ghost)) (tls_g_tr g)
              [EvMsg T (APPEND (hb:byte list) d)] (tls_g_ri g) (tls_g_ro g)
              (tls_g_R g) (tls_g_rest g) (tls_g_S g) (tls_g_inp g)` in
  let ra = vsubst [sc,`s:armstate`] `read X30 s` in
  let sp' = `word_sub stackpointer (word 96):int64` in
  let inst = REWRITE_RULE S2N_MP_GHOST_FIELDS
    (SPECL [sp'; ra; h'; gF; m]
       (INST [s2n_mp_prims,`P:tls_prims`] s2n_mp_fr_contract2)) in
  let envsub =
    let th = INST [`130720`,`w:num`] (SPEC_ALL S2N_MP_ENV_SUB) in
    let get c =
      if c = `96 <= 130720` then EQT_ELIM(NUM_REDUCE_CONV c)
      else if c = `cbw <= 130720 - 96` then
        MP (SPEC `cbw:num` (ARITH_RULE `!c. c <= 120000 ==> c <= 130720 - 96`))
           (s2n_mp_asm asl `cbw <= 120000`)
      else if c = `96 <= val (stackpointer:int64)` then
        MP (SPECL [`sk:num`; `val (stackpointer:int64)`]
              (ARITH_RULE `!a b. a + 130720 <= b ==> 96 <= b`))
           (s2n_mp_asm asl `sk + 130720 <= val (stackpointer:int64)`)
      else s2n_mp_asm asl c in
    CONV_RULE(DEPTH_CONV NUM_SUB_CONV)
      (MP th (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl th)))))))
        in
  (* the event of the message: the first byte of u, as the entry of the
     table *)
  let hdth = s2n_mp_asm_p asl (fun c ->
    is_eq c && lhand c = s2n_mp_hd_hh () &&
    (rand c = `word 1:byte` || rand c = `word 20:byte`)) in
  let hdapp = s2n_mp_hdapp asl in
  let hdd = TRANS hdapp hdth in
  let nxt = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_next_event") in
  let nxt' = REWRITE_RULE[SYM hdd] nxt in
  let known = [envsub; nxt'] in
  let get c =
    try find (fun th -> concl th = c) known with Failure _ ->
    try s2n_mp_asm asl c with Failure _ ->
    if is_eq c && lhand c = rand c then REFL (lhand c) else
    failwith ("s2n_mp_fr_ens2: missing " ^ string_of_term c) in
  MP inst (end_itlist CONJ (map get (conjuncts(fst(dest_imp(concl inst))))));;

(* the facts of the precondition of the contract at the state sc: the        *)
(* position of the message (b), the required hashes (c) and the entry of the *)
(* table at the position (d) *)

let S2N_MP_FR_FACTS2_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ghs = map (fun (k,v) ->
      s2n_mp_asm asl (mk_eq(s2n_mp_rd32 k sc,v))) s2n_mp_pos_ghosts in
    let eq_hs = s2n_mp_eq_hs asl in
    (* (b) *)
    let flpos_tm = vsubst [sc,`s:armstate`]
      `s2n_srv_fl_pos conn (tls_g_tr (g:tls_ghost)) [EvMsg T (APPEND (hb:byte
        list) d)] s` in
    let rp2 = s2n_mp_asm asl
      `s2n_rel_progress (val(smh:int32)) (val(hth:int32)) (val(mnh:int32) + 1)
         (APPEND (tls_g_tr (g:tls_ghost)) [EvMsg T (APPEND (hb:byte list) d)])`
           in
    SUBGOAL_THEN flpos_tm ASSUME_TAC THENL
     [REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF;
                  NOT_CONS_NIL] THEN
      REWRITE_TAC ghs THEN ACCEPT_TAC rp2;
      ALL_TAC] THEN
    (* (c) *)
    W(fun (asl,w) ->
      let sendin = snd(find (fun (_,th) ->
        s2n_mp_hd (concl th) = "s2n_srv_inv_send_in" && vfree_in sc (concl th))
        asl) in
      let unf = CONJUNCTS(REWRITE_RULE[s2n_srv_inv_send_in; s2n_srv_int_core;
                s2n_srv_heap; S2N_MP_INT_HEAP_SPLIT; s2n_mp_heap_k; LET_DEF;
                LET_END_DEF] sendin) in
      let hsh = find (fun th -> s2n_mp_hd (concl th) = "s2n_int_hashes") unf in
      let hs' = REWRITE_RULE (S2N_MP_GHOST_FIELDS @ [eq_hs; s2n_int_hashes;
                  LET_DEF; LET_END_DEF; tls_ev_msgs; APPEND_EQ_NIL;
                  NOT_CONS_NIL; NOT_CONS_NIL]) hsh in
      let all7 = find (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),_),_) -> true | _ -> false)
        (CONJUNCTS hs') in
      ASSUME_TAC all7 THEN
      (* (d) the entry at the position of the connection *)
      W(fun (asl,w) ->
        let ens = s2n_mp_fr_ens2 asl sc in
        let (_,args) = strip_comb(concl ens) in
        let (sv,body) = dest_abs(el 1 args) in
        let rec flat tm = if is_conj tm then flat (lhand tm) @ flat (rand tm)
                          else [tm] in
        let let_tm = find (fun c -> s2n_mp_hd c = "LET") (flat (vsubst [sc,sv]
          body)) in
        let ne = s2n_mp_ne_u asl in
        let wr = s2n_mp_asm_p asl (fun c -> is_eq c &&
          s2n_mp_hd (lhand c) = "tls13_sm_writer_gcc13_O2" && rand c = `67`) in
        let rt = s2n_mp_asm_p asl (fun c -> is_eq c &&
          s2n_mp_hd (lhand c) = "tls13_sm_record_type_gcc13_O2" &&
          rand c = `22`) in
        let mt = s2n_mp_asm_p asl (fun c -> is_eq c &&
          rand c = `HD (APPEND (hb:byte list) d)` &&
          (match lhand c with Comb(Const("word",_),_) -> true | _ -> false)) in
        SUBGOAL_THEN let_tm ASSUME_TAC THENL
         [REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REWRITE_TAC ghs THEN
          REPEAT CONJ_TAC THENL
           [REWRITE_TAC[APPEND_EQ_NIL; ne];
            ACCEPT_TAC wr; ACCEPT_TAC rt; ACCEPT_TAC (SYM mt)];
          ALL_TAC])));;

(* the call of s2n_finish_read with the contract of version 2 *)

let S2N_MP_FR_RUN2 k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ens = s2n_mp_fr_ens2 asl sc in
    S2N_MP_DROP_WST_TAC THEN S2N_MP_UNMAP_FRAMES_TAC THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;

(* success facts (the rewrite of the ghost fields in the abstract facts) *)

let S2N_MP_SUCC_FACTS2_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let inv = s2n_mp_inv_mid_gF asl sc in
    let split = CONJUNCTS(REWRITE_RULE (S2N_MP_MID_SPLIT ::
      S2N_MP_GHOST_FIELDS)
                            inv) in
    let view = REWRITE_RULE[APPEND_NIL]
                 (find (fun th -> is_exists(concl th)) split) in
    let inrec = find (fun th -> s2n_mp_hd (concl th) = "s2n_drv_in_rec")
                     split in
    let eq = MATCH_MP S2N_MP_INREC_EQ inrec in
    let get tm = s2n_mp_asm asl tm in
    (* the type of the message: HD hb is 1 or 20, and HD (hb ++ d) = HD hb *)
    let hdth = s2n_mp_asm_p asl (fun c ->
      is_eq c && lhand c = s2n_mp_hd_hh () &&
      (rand c = `word 1:byte` || rand c = `word 20:byte`)) in
    let hdapp = s2n_mp_hdapp asl in
    let hdd =
      let e = REWRITE_RULE[GSYM hdapp] hdth in
      if rand(concl hdth) = `word 1:byte`
      then DISJ1 e `HD (APPEND (hb:byte list) d) = word 20`
      else DISJ2 `HD (APPEND (hb:byte list) d) = word 1` e in
    let shape =
      let c1 = `HD (APPEND (hb:byte list) d) = word 1` in
      let th = s2n_mp_asm_p asl (fun c -> (is_imp c || is_conj c) &&
                 has_const_named "S2N_HCP_TR_SHAPE" c) in
      if is_imp (concl th) then th else DISCH c1 th in
    let nxt' =
      let nxt = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_next_event")
        in
      let hdth0 = s2n_mp_asm_p asl (fun c ->
        is_eq c && lhand c = s2n_mp_hd_hh () &&
        (rand c = `word 1:byte` || rand c = `word 20:byte`)) in
      let hdapp0 = s2n_mp_hdapp asl in
      REWRITE_RULE[SYM (TRANS hdapp0 hdth0)] nxt in
    let prem = [
      s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads");
      get `tls_g_S (g:tls_ghost) = tls_g_wire (s2n_prims_of H SEAL OPEN pub pt
        dh ptv SIGN dps) g`;
      get `tls_g_ri (g:tls_ghost) = APPEND (ri':tls_rec list) [TlsRec (word 22)
        d p]`;
      get `tls_g_fl (g:tls_ghost) = []`;
      get `tls_g_rest (g:tls_ghost) = []`;
      get `tls_hs_incomplete (hb:byte list)`;
      s2n_mp_asm_p asl (fun c -> is_exists c && has_const_named "tls_view_mid"
        c
                                 && free_in `APPEND (hb:byte list) d` c
                                 && not (free_in `EvMsg T (APPEND (hb:byte
                                   list) d)` c));
      get `tls_hs_complete (APPEND (hb:byte list) d)`;
      hdd;
      shape; nxt';
      view] in
    let th = MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`;
                        `hb:byte list`; `d:byte list`; `ri':tls_rec list`;
                        `p:bool`] S2N_MP_SUCC_ABS)
                (end_itlist CONJ prem) in
    MAP_EVERY ASSUME_TAC
      (eq :: map (REWRITE_RULE S2N_MP_GHOST_FIELDS) (CONJUNCTS th)));;

let S2N_MP_FR_SUCC2_TAC =
  S2N_MP_SUCC_FACTS2_TAC THEN S2N_MP_TAIL_RUN S2N_MP_TAIL680 THEN
  W(fun (asl,w) -> S2N_MP_SUCC_POST_TAC (s2n_mp_cur_s w));;

(* the tail of a handler that succeeded: the checkpoint and s2n_finish_read  *)
(* (S2N_MP_POST_HANDLER2_PRE_TAC gave the checkpoint call)                   *)

let S2N_MP_POST_HANDLER2_TAC =
  W(fun (asl,w) ->
    let sh = s2n_mp_cur_s w in
    let base = fst(dest_var sh) in
    S2N_MP_POST_HANDLER2_PRE_TAC THEN
    S2N_MP_POSTFR_TAC base THEN S2N_MP_KEEPV_AT_TAC base THEN
    S2N_MP_CK_FACTS_TAC THEN S2N_MP_CK_CFG_TAC THEN S2N_MP_CFG_NZ_TAC THEN
    S2N_MP_CK_GOT_TAC THEN
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CK) [429568] THEN
    S2N_MP_POSTFR_TAC base THEN S2N_MP_KEEPV_AT_TAC base THEN
    S2N_MP_FR_PREP_TAC THEN S2N_MP_FR_FACTS2_TAC THEN
    S2N_MP_STACK_CANON_FROM base THEN
    W(fun (asl,w) ->
      S2N_MP_FR_RUN2 (s2n_mp_snum(s2n_mp_cur_s w) + 1)) THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 680);
      S2N_MP_FR_SUCC2_TAC]);;


(* the whole path of the handler i (0: the ClientHello, 1: the Finished of *)
(* the client) from the dispatch of the entry of the table to the return *)

let S2N_MP_HANDLER2_TAC i =
  S2N_MP_DISPATCH3_TAC (if i = 0 then "s2n_establish_session"
                        else "s2n_tls13_client_finished_recv") THEN
  S2N_MP_HPREP_TAC THEN
  W(fun (asl,w) ->
    let k = s2n_mp_snum(s2n_mp_cur_s w) + 1 in
    S2N_MP_HCALL_RUN2 i k THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 584);
      S2N_MP_POST_HANDLER2_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tree of the proof of the loop statement: the leaves and the paths.    *)
(* ------------------------------------------------------------------------- *)

(* T1a: nothing is left in `in`: the copy of nothing, the wipe, the return *)

let S2N_MP_T1A_LEAF =
  S2N_MP_T1A_TAC' THEN S2N_MP_EXIT_TAC S2N_MP_T1A_HIO_TAC;;

(* the message of handshake.io stays incomplete after the copy: the reread, *)
(* the wipe of the record, the return                                        *)

let S2N_MP_INC_LEAF =
  S2N_MP_INC_INCOMPLETE_TAC THEN S2N_MP_HIO_APART2_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [layout "s2n_record_wipe"] THEN
  S2N_MP_RW_FACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_EXIT_TAC S2N_MP_INC_HIO_TAC;;

(* the message is a HelloRequest (type 0): the error *)

let S2N_MP_HRQ_LEAF =
  S2N_MP_HR_TAC THEN S2N_MP_FAIL_LEAF2 s2n_mp_hr_w;;

(* the complete message: the checks of the record type, the message type and *)
(* the writer of the entry of the table (the failures: the error report)     *)

let S2N_MP_M6_PREFIX_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_M6_FACTS_TAC THEN S2N_MP_M6_FACTS2_TAC THEN
  S2N_MP_RUN0 THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430228] THEN
  S2N_MP_T13_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430244] THEN
  S2N_MP_T13_FLD_TAC THEN S2N_MP_T13_RT_TAC THEN S2N_MP_RUN0;;

let S2N_MP_M6_LEAF2 = S2N_MP_RUN0 THEN S2N_MP_FAIL_LEAF2 s2n_mp_hr_w;;

let S2N_MP_M6_CHECKS_TAC k =
  S2N_MP_M6A_GEN S2N_MP_M6_LEAF2 k;;

(* the handlers: the ClientHello (0) and the client's Finished (1) *)

let S2N_MP_M6_HANDLERS_TAC =
  S2N_MP_ENTRY_TAC THENL [S2N_MP_HANDLER2_TAC 0; S2N_MP_HANDLER2_TAC 1];;

let S2N_MP_M6_TREE =
  S2N_MP_M6_PREFIX_TAC THEN S2N_MP_M6_CHECKS_TAC S2N_MP_M6_HANDLERS_TAC;;

(* T1: the header is complete in handshake.io *)

let S2N_MP_T1_TREE =
  S2N_MP_T1_TO_COPY THENL
   [S2N_MP_T1A_LEAF;
    S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPB) [] THEN
    S2N_MP_T1B_SPLIT_TAC THENL
     [ASM_CASES_TAC `HD (hb:byte list) = word 0` THENL
       [S2N_MP_HRQ_LEAF; S2N_MP_M6_TREE];
      S2N_MP_INC_LEAF]];;

(* ------------------------------------------------------------------------- *)
(* The table entry of the dispatch (the premise of the receive contracts:
   the *)
(* writer of the entry is the client, its record type is that of a handshake *)
(* message, and its message type is that of the handler): proved at the
   state *)
(* of the call from the facts of the checks of S2N_MP_ENTRY_TAC. *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_wr67 asl =
  let e = s2n_mp_e in
  let rt22 = s2n_mp_asm asl
    `tls13_sm_record_type_gcc13_O2
       (EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2
                                 (val (ht32:int32)))) = 22` in
  let e21 = s2n_mp_asm asl
    `EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))
     < 21` in
  let wr = `tls13_sm_writer_gcc13_O2
              (EL (val (mn32:int32)) (tls13_handshake_row_gcc13_O2
                                        (val (ht32:int32))))` in
  let n83 = s2n_mp_asm asl (mk_neg(mk_eq(wr,`83`))) in
  let d = MP (CONJUNCT2 (MP (SPEC e S2N_MP_T13_SM_FACTS) e21)) rt22 in
  DISJ_CASES d (ASSUME (mk_eq(wr,`67`)))
    (CONTR (mk_eq(wr,`67`)) (MP (NOT_ELIM n83) (ASSUME (mk_eq(wr,`83`)))));;

let S2N_MP_HENTRY_TAC i =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ens,_,_ = s2n_mp_hcall_ens i asl sc in
    let (_,args) = strip_comb(concl ens) in
    let (sv,body) = dest_abs(el 1 args) in
    let rec flat tm = if is_conj tm then flat (lhand tm) @ flat (rand tm)
                      else [tm] in
    match filter (fun c -> s2n_mp_hd c = "LET") (flat (vsubst [sc,sv] body))
      with
      [let_tm] ->
        SUBGOAL_THEN let_tm ASSUME_TAC THENL
         [ASSUME_TAC (s2n_mp_wr67 asl) THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[];
          ALL_TAC]
    | _ -> ALL_TAC);;

(* the call of the handler with the premise of the table entry *)

let S2N_MP_HCALL_RUN2 i k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let mtv = if i = 0 then `word 1:byte` else `word 20:byte` in
    let ens,ft,pend_in = s2n_mp_hcall_ens i asl sc in
    let hdth = s2n_mp_asm asl (mk_eq(mtv,s2n_mp_hd_hh ())) in
    S2N_MP_HENTRY_TAC i THEN
    FIRST_X_ASSUM(fun th -> if concl th = concl hdth
                            then ASSUME_TAC (SYM hdth) else NO_TAC) THEN
    S2N_MP_HIO_F2_TAC sc THEN
    MAP_EVERY ASSUME_TAC [ft; pend_in] THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN
    S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;

let S2N_MP_HANDLER2_TAC i =
  S2N_MP_DISPATCH3_TAC (if i = 0 then "s2n_establish_session"
                        else "s2n_tls13_client_finished_recv") THEN
  S2N_MP_HPREP_TAC THEN
  W(fun (asl,w) ->
    let k = s2n_mp_snum(s2n_mp_cur_s w) + 1 in
    S2N_MP_HCALL_RUN2 i k THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 584);
      S2N_MP_POST_HANDLER2_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Renaming of free variables of a goal (the justification is INST with the  *)
(* inverse substitution): pairs of (new variable, old variable).             *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_RENAME_TAC (pairs:(term*term) list) : tactic =
  fun (asl,w) ->
    let sub tm = vsubst pairs tm in
    let inv = map (fun (nw,ol) -> (ol,nw)) pairs in
    let asl' = map (fun (nm,th) -> (nm, ASSUME (sub (concl th)))) asl in
    (([],null_inst),[(asl',sub w)],
     (fun i [th] -> INST inv th));;

(* ------------------------------------------------------------------------- *)
(* T2b: the message is complete after the second copy: the facts of the      *)
(* state at the offset 428 in the forms of the path of a complete message    *)
(* (S2N_MP_M6_FACTS_TAC), for the header bytes hh = hb ++ d1 (s2n_mp_hh).    *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_ID1 = prove
 (`!(iowc:int32) (iwc:int32) (irc:int32).
     irc = word 0
     ==> word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)) =
         word_add iowc (word_sub iwc irc) /\
         word_add (word_sub (word 4) iowc)
                  (word_sub iwc (word_sub (word 4) iowc)) =
         word_add irc (word_sub iwc irc)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN CONJ_TAC THEN CONV_TAC WORD_RULE);;

(* the hwm after the two copies: iwc >= 4 - iowc >= 1 *)

let S2N_MP_T2B_HWM = prove
 (`!(iowc:int32) (iwc:int32) (iohwm:int32).
     val iowc <= 3 /\ 4 - val iowc <= val iwc /\
     val iohwm = val iowc /\ val iowc + val iwc < 2 EXP 32
     ==> (if val (word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)))
             <= val (word 4:int32)
          then word 4 else
          word_add (word 4) (word_sub iwc (word_sub (word 4) iowc))) =
         (if val (word_add iowc (word_sub iwc (word 0))) <= val iowc
          then iohwm else word_add iowc (word_sub iwc (word 0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word 4:int32) (word_sub iwc (word_sub (word 4) iowc))
                = word_add iowc iwc` ASSUME_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `val (word_add (iowc:int32) (iwc:int32)) = val (iowc:int32) +
    val (iwc:int32)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_MP_VAL_ADD32 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val (iowc:int32) + val (iwc:int32) <= val (iowc:int32))`
    ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`val (iowc:int32) <= 3`;
                       `4 - val (iowc:int32) <= val (iwc:int32)`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_SUB_0; S2N_MP_VAL_WORD4] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `val (iowc:int32) + val (iwc:int32) = 4` ASSUME_TAC THENL
     [S2N_MP_ARITH_WITH [`val (iowc:int32) + val (iwc:int32) <= 4`;
                         `4 - val (iowc:int32) <= val (iwc:int32)`;
                         `val (iowc:int32) <= 3`];
      ALL_TAC] THEN
    SUBGOAL_THEN `word_add (iowc:int32) (iwc:int32) = word 4` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_REWRITE_TAC[S2N_MP_VAL_WORD4]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REFL_TAC]);;

(* the facts of the state at the offset 428 of T2b in the forms of T1 *)

let S2N_MP_T2B_M6_FACTS_TAC =
  S2N_MP_T2B_POS_TAC THEN
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let at tm = vsubst [s,`s0:armstate`] tm in
    let get tm = s2n_mp_asm asl tm in
    let irc0 = get `irc:int32 = word 0` in
    let id1 = MP (SPECL [`iowc:int32`; `iwc:int32`; `irc:int32`]
                        S2N_MP_T2B_ID1) irc0 in
    let f1900 = get (at `read (memory :> bytes32 (word_add conn (word 1900)))
       s0 = word_add (word 4) (word_sub iwc (word_sub (word 4) iowc))`) in
    let f1736 = get (at `read (memory :> bytes32 (word_add conn (word 1736)))
       s0 = word_add (word_sub (word 4) iowc)
                     (word_sub iwc (word_sub (word 4) iowc))`) in
    let f1904 = get (at `read (memory :> bytes32 (word_add conn (word 1904)))
       s0 = (if val (word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)))
                <= val (word 4:int32)
             then word 4 else
             word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)))`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900))) s0 =
                      word_add iowc (word_sub iwc irc)`) ASSUME_TAC THENL
     [REWRITE_TAC[f1900; CONJUNCT1 id1]; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1736))) s0 =
                      word_add irc (word_sub iwc irc)`) ASSUME_TAC THENL
     [REWRITE_TAC[f1736; CONJUNCT2 id1]; ALL_TAC] THEN
    SUBGOAL_THEN `val(iowc:int32) + val(iwc:int32) < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      S2N_MP_ARITH_WITH
        [`4 + (val(iwc:int32) - (4 - val(iowc:int32))) <= val(iosz:int32)`;
         `4 - val(iowc:int32) <= val(iwc:int32) - 0`;
         `~(3 < val(iowc:int32))`];
      ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904))) s0 =
        (if val (word_add iowc (word_sub iwc irc)) <= val iowc
         then iohwm else word_add iowc (word_sub iwc irc))`) ASSUME_TAC THENL
     [REWRITE_TAC[f1904; irc0] THEN
      MATCH_MP_TAC S2N_MP_T2B_HWM THEN
      REPEAT CONJ_TAC THENL
       [S2N_MP_ARITH_WITH [`~(3 < val(iowc:int32))`];
        S2N_MP_ARITH_WITH [`4 - val(iowc:int32) <= val(iwc:int32) - 0`];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* the two pieces of the bytes copied into handshake.io join *)

let S2N_MP_BYTES_JOIN = prove
 (`!(a:int64) (d1:byte list) (d2:byte list) (s:armstate).
     read (memory :> bytes(a,LENGTH d1)) s = num_of_bytelist d1 /\
     read (memory :> bytes(word_add a (word(LENGTH d1)),LENGTH d2)) s =
     num_of_bytelist d2
     ==> read (memory :> bytes(a,LENGTH(APPEND d1 d2))) s =
         num_of_bytelist (APPEND d1 d2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `d1:byte list`; `d2:byte list`; `s:armstate`]
               S2N_MP_BYTELIST_APPEND) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN
  MESON_TAC[]);;

(* the number of the complete message: 4 <= iowc + av instead of 4 <= iowc *)

let S2N_MP_COMPLETE_NUM2 = prove
 (`!(iowc:int32) (av:int32) (n:num).
     word_sub (word_add iowc av) (word 4) = word n /\
     n < 2 EXP 24 /\ 4 <= val iowc + val av /\ val iowc + val av < 2 EXP 32
     ==> val iowc + val av = 4 + n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`iowc:int32`; `av:int32`] S2N_MP_VAL_ADD32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`word_add (iowc:int32) av`; `word 4:int32`] S2N_MP_VAL_SUB32)
    THEN
  REWRITE_TAC[S2N_MP_VAL_WORD4] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPEC `n:num` S2N_MP_VAL_WORD32) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int32->num` o check (fun th ->
    try lhand(concl th) = `word_sub (word_add iowc av) (word 4:int32)`
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_MP_T2B_ID2 = prove
 (`!(iowc:int32) (iwc:int32).
     word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)) =
     word_add iowc iwc`,
  CONV_TAC WORD_RULE);;

(* the outputs of S2N_MP_M6_FACTS_TAC and S2N_MP_M6_FACTS2_TAC of T1
   (part19) *)

let S2N_MP_T2B_M6_FACTS2_TAC =
  SUBGOAL_THEN `val(word_sub (iwc:int32) (irc:int32)) = val iwc - val irc`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `irc:int32 = word 0`
      then REWRITE_TAC[th; WORD_SUB_0; VAL_WORD_0; SUB_0] else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) + val(word_sub (iwc:int32) (irc:int32)) <
                2 EXP 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `irc:int32 = word 0`
      then REWRITE_TAC[th; WORD_SUB_0] else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    `word_sub (word_add (iowc:int32) (word_sub (iwc:int32) (irc:int32)))
              (word 4) = word(tls_num [EL 1 (APPEND (hb:byte list) d1);
                                       EL 2 (APPEND hb d1);
                                       EL 3 (APPEND hb d1)])`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `irc:int32 = word 0`
      then REWRITE_TAC[th; WORD_SUB_0] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `word_sub (word_add (word 4:int32) (word_sub (iwc:int32)
              (word_sub (word 4:int32) (iowc:int32)))) (word 4) =
         word(tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                       EL 3 (APPEND hb d1)])`
      then ACCEPT_TAC(REWRITE_RULE[S2N_MP_T2B_ID2] th) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) =
                4 + tls_num [EL 1 (APPEND (hb:byte list) d1);
                             EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)]`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `irc:int32 = word 0`
      then REWRITE_TAC[th; VAL_WORD_0; SUB_0] else NO_TAC) THEN
    MATCH_MP_TAC S2N_MP_COMPLETE_NUM2 THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `word_sub (word_add (word 4:int32) (word_sub (iwc:int32)
              (word_sub (word 4:int32) (iowc:int32)))) (word 4) =
         word(tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                       EL 3 (APPEND hb d1)])`
        then ACCEPT_TAC(REWRITE_RULE[S2N_MP_T2B_ID2] th) else NO_TAC);
      FIRST_ASSUM(fun th ->
        if concl th = `tls_num [EL 1 (APPEND (hb:byte list) d1);
              EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)] < 2 EXP 24`
        then ACCEPT_TAC th else NO_TAC);
      S2N_MP_ARITH_WITH
        [`4 - val(iowc:int32) <= val(iwc:int32) - 0`;
         `~(3 < val(iowc:int32))`];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* the content of handshake.io: hb ++ d, the header bytes and the length *)

let S2N_MP_T2B_ADD4 = prove
 (`!(iodata:int64) (iowc:int32).
     val iowc <= 3
     ==> word_add (word_add iodata (word(val iowc))) (word(4 - val iowc)) =
         word_add iodata (word 4)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val (iowc:int32) + (4 - val iowc) = 4` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]);;

let S2N_MP_T2B_F3A =
  SUBGOAL_THEN `LENGTH (d:byte list) = val(iwc:int32) - 0` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`LENGTH (d:byte list) = val(iwc:int32) -
     val(irc:int32)`;
                       `val(irc:int32) = 0`]; ALL_TAC];;

let S2N_MP_T2B_F3B =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let at tm = vsubst [s,`s0:armstate`] tm in
    let get tm = s2n_mp_asm asl tm in
    let l1 = get `LENGTH (d1:byte list) = 4 - val(iowc:int32)` in
    let l2 = get `LENGTH (d2:byte list) = val(iwc:int32) - (4 -
      val(iowc:int32))` in
    let dsplit = get `APPEND (d1:byte list) d2 = d` in
    let ld0 = get `LENGTH (d:byte list) = val(iwc:int32) - 0` in
    let p1 = get (at `read (memory :> bytes (word_add (iodata:int64)
                        (word(val(iowc:int32))),4 - val iowc)) s0 =
                      num_of_bytelist (d1:byte list)`) in
    let p2 = get (at `read (memory :> bytes (word_add (iodata:int64)
                        (word(val(word 4:int32))),val(iwc:int32) - (4 -
                          val(iowc:int32)))) s0 =
                      num_of_bytelist (d2:byte list)`) in
    let le3 = get `val(iowc:int32) <= 3` in
    let add4 = MP (SPECL [`iodata:int64`; `iowc:int32`] S2N_MP_T2B_ADD4) le3 in
    SUBGOAL_THEN (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(iowc:int32))),val(iwc:int32) - 0)) s0 =
                      num_of_bytelist (d:byte list)`) ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add (iodata:int64) (word(val(iowc:int32)))`;
                    `d1:byte list`; `d2:byte list`; s] S2N_MP_BYTES_JOIN) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[l1] THEN ACCEPT_TAC p1;
          REWRITE_TAC[l1; l2; add4] THEN
          ACCEPT_TAC (REWRITE_RULE[S2N_MP_VAL_WORD4] p2)];
        REWRITE_TAC[dsplit; ld0]];
      ALL_TAC]);;

let S2N_MP_T2B_F3C =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let at tm = vsubst [s,`s0:armstate`] tm in
    let get tm = s2n_mp_asm asl tm in
    let hbf = get (at `read (memory :> bytelist (word_add (iodata:int64) (word
      0),
                         val(iowc:int32) - 0)) s0 = hb`) in
    let dbf = get (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(iowc:int32))),val(iwc:int32) - 0)) s0 =
                       num_of_bytelist (d:byte list)`) in
    let ld0 = get `LENGTH (d:byte list) = val(iwc:int32) - 0` in
    MP_TAC(ISPECL [`iodata:int64`; `iowc:int32`; `hb:byte list`; `d:byte list`;
                   s; `num_of_bytelist (d:byte list)`] S2N_MP_HIO_CONTENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ACCEPT_TAC hbf; REFL_TAC;
        REWRITE_TAC[ld0] THEN ACCEPT_TAC dbf];
      DISCH_TAC]);;

let S2N_MP_T2B_F3D =
  SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) =
                4 + tls_num [EL 1 (APPEND hb d1); EL 2 (APPEND hb d1);
                             EL 3 (APPEND hb d1)]` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN
    S2N_MP_ARITH_WITH
      [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
       `val(iorc:int32) = 0`;
       `LENGTH (d:byte list) = val(iwc:int32) - 0`;
       `val(iowc:int32) + (val(iwc:int32) - val(irc:int32)) =
        4 + tls_num [EL 1 (APPEND (hb:byte list) d1); EL 2 (APPEND hb d1);
                     EL 3 (APPEND hb d1)]`;
       `val(irc:int32) = 0`];
    ALL_TAC];;

let S2N_MP_T2B_F3E =
  SUBGOAL_THEN `tls_hs_complete (APPEND (hb:byte list) d)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_hs_complete] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `EL 1 (APPEND (hb:byte list) d) = EL 1 (APPEND hb d1)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `EL 2 (APPEND (hb:byte list) d) = EL 2 (APPEND hb d1)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `EL 3 (APPEND (hb:byte list) d) = EL 3 (APPEND hb d1)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (APPEND (hb:byte list) d) =
                     4 + tls_num [EL 1 (APPEND hb d1); EL 2 (APPEND hb d1);
                                  EL 3 (APPEND hb d1)]`
      then REWRITE_TAC[th] else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_MP_T2B_M6_FACTS3_TAC =
  S2N_MP_T2B_F3A THEN S2N_MP_T2B_F3B THEN S2N_MP_T2B_F3C THEN
  S2N_MP_T2B_F3D THEN S2N_MP_T2B_F3E;;

(* after the facts: the equations that would rewrite the forms of the path *)
(* of T1 are dropped (irc = 0 is val irc = 0, and u = hb ++ d is a name) *)

let S2N_MP_T2B_DROP_TAC =
  MAP_EVERY (fun tm ->
    FIRST_X_ASSUM(fun th -> if concl th = tm then ALL_TAC else NO_TAC))
    [`irc:int32 = word 0`;
     `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2`];;

let S2N_MP_T2B_M6_PREFIX_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_T2B_M6_FACTS_TAC THEN S2N_MP_T2B_M6_FACTS2_TAC THEN
  S2N_MP_T2B_M6_FACTS3_TAC THEN S2N_MP_T2B_DROP_TAC THEN
  S2N_MP_RUN0 THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430228] THEN
  S2N_MP_T13_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430244] THEN
  S2N_MP_T13_FLD_TAC THEN S2N_MP_T13_RT_TAC THEN S2N_MP_RUN0;;

(* ------------------------------------------------------------------------- *)
(* T2b: the failing leaves. The accumulated frame and the region facts of *)
(* T2b have val (word 4:int32) (the address of the bytes of the second copy, *)
(* the frame of its call): S2N_MP_T2B_NORM4_TAC (val (word 4) = 4 in every   *)
(* assumption) must run before the end of a failing path, otherwise the
   final *)
(* frame tactic fails with "MATCH_MP_TAC: No match". Verified on ckpt *)
(* a180_t06, GOAL 0: HR_TAC 5 min, NORM4 + FAIL_LEAF2 2.5 min. *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_HRQ_LEAF =
  S2N_MP_HR_TAC THEN S2N_MP_T2B_NORM4_TAC THEN
  S2N_MP_FAIL_LEAF2 s2n_mp_hr_w;;

(* the failure leaves of the checks of M6 in T2b (each is open just after    *)
(* the branch that fails, before the error report)                           *)

let S2N_MP_T2B_M6_LEAF2 =
  S2N_MP_RUN0 THEN S2N_MP_T2B_NORM4_TAC THEN
  S2N_MP_FAIL_LEAF2 s2n_mp_hr_w;;

let S2N_MP_T2B_M6_CHECKS_TAC k =
  S2N_MP_M6A_GEN S2N_MP_T2B_M6_LEAF2 k;;
