(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 10 of 10 of the tactics and the lemmas for the proofs of the paths   *)
(* of the loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_09.ml";;

(* ------------------------------------------------------------------------- *)
(* The chain of a receive handler (the ClientHello i = 0, the client's       *)
(* Finished i = 1) from the dispatch of the entry of the table to the        *)
(* return, for the paths T1 (the header of the message is complete in        *)
(* handshake.io: s2n_mp_hh = hb) and T2b (the header is completed by the     *)
(* first bytes d1 of `in`: s2n_mp_hh = hb ++ d1; it reads !s2n_mp_hh when    *)
(* it runs).                                                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Pure facts with a natural subtraction (LENGTH d2 = val iwc - (4 - val     *)
(* iowc), ...) make the arithmetic of the disjointness rule of a store 25    *)
(* times slower (480 s for the store at the offset 568 in T2b, 19 s without  *)
(* them): they are hidden (T ==> fact) around the steps of the simulation.   *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_is_mem2 tm =
  can (find_term (fun t -> match t with
        Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
      | _ -> false)) tm;;

let s2n_mp_hideable2 tm =
  s2n_mp_has_nsub tm && s2n_mp_no_state tm && not (maychange_term tm) &&
  not (is_forall tm) && not (s2n_mp_is_mem2 tm);;

let S2N_MP_HIDE2_TAC =
  RULE_ASSUM_TAC(fun th ->
    if s2n_mp_hideable2 (concl th) then DISCH `T` th else th);;

let S2N_MP_UNHIDE2_TAC =
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),Const("T",_)),_) -> MP th TRUTH
    | _ -> th);;

let S2N_MP_HID2 (tac:tactic) : tactic =
  S2N_MP_HIDE2_TAC THEN tac THEN S2N_MP_UNHIDE2_TAC;;

(* ------------------------------------------------------------------------- *)
(* The call of a contract with the regions of the allocator in its frame     *)
(* (S2N_MP_CALL_HEAP2 of the loop proof) with the pure numeric facts that    *)
(* have a natural subtraction hidden while the facts are carried across the  *)
(* frame of the callee: the handler call takes 227 s instead of 2698 s in    *)
(* T2b, the call of s2n_finish_read 270 s instead of 5023 s, and the same    *)
(* facts are kept.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_mp_hideable_num2 tm =
  s2n_mp_is_numrel tm && s2n_mp_has_nsub tm && s2n_mp_no_state tm;;

let S2N_MP_HIDE_NUM2_TAC =
  RULE_ASSUM_TAC(fun th ->
    if s2n_mp_hideable_num2 (concl th) then DISCH `T` th else th);;

let S2N_MP_CALL_HEAP3 execth ens k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int k,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  W(fun (asl,w) ->
    let rws = filter (fun th -> vfree_in sv (concl th) &&
                                not(maychange_term(concl th)))
                     (map snd asl) in
    MP_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
            (REWRITE_RULE(rws @
               [C_ARGUMENTS; C_RETURN; SOME_FLAGS; FST; SND;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                MODIFIABLE_UPPER_SIMD_REGS; fst execth]) ens)) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC rws THEN
      FAIL_TAC "S2N_MP_CALL_HEAP3: could not prove the precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_MP_HIDE_NUM2_TAC THEN
    W(fun (asl,_) ->
      let cth = snd(find (fun (_,th) -> is_frame_between sv sv' th) asl) in
      MAP_EVERY ASSUME_TAC
        (mapfilter (s2n_mp_carry asl sv sv' cth) (map snd asl))) THEN
    TRY(S2N_MP_KEEPV_FACTS_TAC sv sv') THEN
    TRY(S2N_MP_HIOPTR_FACTS_TAC sv sv') THEN
    RULE_ASSUM_TAC(fun th ->
      if is_frame_between sv sv' th
      then PURE_REWRITE_RULE[s2n_mp_window_eq] th
      else th) THEN
    S2N_MP_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
    S2N_MP_UNHIDE2_TAC);;

(* ------------------------------------------------------------------------- *)
(* The dispatch: the entry facts, the run to the load of the pointer of the  *)
(* handler (the store of the argument at the offset 568 erases the memory    *)
(* facts of the entry: they are derived again from the table at the state    *)
(* before the load) and the run to the entry of the handler. As              *)
(* S2N_MP_DISPATCH3_TAC, which is a closure of the DISPATCH_TAC of the time  *)
(* of its definition, with the hiding.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_DISPATCH4_REST hname =
  S2N_MP_HID2 (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430308+12]) THEN
  S2N_MP_T13_FLD_TAC THEN S2N_MP_HFACT_REWRITE_TAC THEN
  S2N_MP_HID2 (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [layout hname]);;

let S2N_MP_DISPATCH4_TAC hname =
  S2N_MP_DISPATCH_TAC THEN S2N_MP_DISPATCH4_REST hname;;

(* ------------------------------------------------------------------------- *)
(* The preparation of the call of the handler (as S2N_MP_HPREP_TAC): the     *)
(* room of the copies into handshake.io (T1: one copy of d, T2b: the copy of *)
(* d1 and then that of d2), the frames, the heap, the facts of s2n_mp_call.  *)
(* val (word 4:int32) = 4 in every fact first (T2b: the address of the bytes *)
(* of the second copy), else the facts EX (contained leaf) regions are not   *)
(* derived for the leaves of the second copy and the rebase of the frame     *)
(* at the call fails.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The facts of s2n_mp_call for T2b: the cursors of the connection after the *)
(* two copies (the first copy completes the header to 4 bytes, the second    *)
(* copies the rest of `in`) are those of the call, by S2N_MP_T2B_CALL_ARITH  *)
(* (S2N_MP_CALL_FACTS_TAC has the lemma of T1).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_CALL_ARITH = prove
 (`!(iowc:int32) (iwc:int32) (hb:byte list) (d:byte list).
     LENGTH hb = val iowc /\ LENGTH d = val iwc /\
     val iowc + val iwc < 2 EXP 32 /\ 4 <= LENGTH (APPEND hb d)
     ==> word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)) =
         word (LENGTH (APPEND hb d)) /\
         (if val (word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)))
             <= 4
          then word 4
          else word_add (word 4) (word_sub iwc (word_sub (word 4) iowc))) =
         word (LENGTH (APPEND hb d)) /\
         word_add (word_sub (word 4) iowc)
                  (word_sub iwc (word_sub (word 4) iowc)) = iwc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_add (word 4) (word_sub iwc (word_sub (word 4) iowc)) =
                word (LENGTH (APPEND (hb:byte list) d)):int32` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THENL
     [ALL_TAC; REFL_TAC] THEN
    SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) = 4` SUBST1_TAC THENL
     [UNDISCH_TAC
        `val (word (LENGTH (APPEND (hb:byte list) d)):int32) <= 4` THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      SUBGOAL_THEN `LENGTH (APPEND (hb:byte list) d) MOD 2 EXP 32 =
                    LENGTH (APPEND hb d)` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[LENGTH_APPEND] THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_ARITH_TAC;
      REFL_TAC];
    CONV_TAC WORD_RULE]);;

let S2N_MP_T2B_CALL_FACTS_TAC =
  SUBGOAL_THEN `LENGTH (hb:byte list) = val(iowc:int32)` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH
      [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
       `~(4 < val(iorc:int32) + 4)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (d:byte list) = val(iwc:int32)` ASSUME_TAC THENL
   [S2N_MP_ARITH_WITH [`LENGTH (d:byte list) = val(iwc:int32) - 0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(iowc:int32) + val(iwc:int32) < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    S2N_MP_ARITH_WITH
      [`4 + val(iwc:int32) - (4 - val(iowc:int32)) <= val(iosz:int32)`;
       `~(3 < val(iowc:int32))`];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let f1896 = s2n_mp_fact_of asl (s2n_mp_rd32 1896 sc)
    and f1900 = s2n_mp_fact_of asl (s2n_mp_rd32 1900 sc)
    and f1904 = s2n_mp_fact_of asl (s2n_mp_rd32 1904 sc)
    and f1736 = s2n_mp_fact_of asl (s2n_mp_rd32 1736 sc) in
    let fcont = s2n_mp_asm asl
      (vsubst [sc,`s:armstate`]
        `read (memory :> bytelist
                 (iodata:int64,LENGTH (APPEND (hb:byte list) d))) s =
         APPEND hb d`) in
    let ghr = s2n_mp_gh_rules asl in
    let arith = MP (SPECL [`iowc:int32`; `iwc:int32`; `hb:byte list`;
                           `d:byte list`] S2N_MP_T2B_CALL_ARITH)
      (end_itlist CONJ
        (map (s2n_mp_asm asl)
         [`LENGTH (hb:byte list) = val (iowc:int32)`;
          `LENGTH (d:byte list) = val (iwc:int32)`;
          `val (iowc:int32) + val (iwc:int32) < 2 EXP 32`;
          `4 <= LENGTH (APPEND (hb:byte list) d)`])) in
    let tm = vsubst [sc,`s':armstate`; `s0:armstate`,`s:armstate`]
      `s2n_mp_call conn (APPEND (hb:byte list) d) s s'` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[s2n_mp_call] THEN
      REWRITE_TAC ghr THEN
      REWRITE_TAC(fcont :: f1896 :: f1900 :: f1904 :: f1736 ::
                  CONJUNCTS arith) THEN
      REWRITE_TAC[WORD_ADD_0];
      ALL_TAC]);;

let S2N_MP_CALL_FACTS_CHK_TAC : tactic = fun g ->
  let (m,gs,j) = S2N_MP_CALL_FACTS_TAC g in
  if length gs = 1 then (m,gs,j)
  else failwith "S2N_MP_CALL_FACTS_CHK_TAC: a side goal is left";;

let S2N_MP_CALL_FACTS2_TAC =
  FIRST [S2N_MP_CALL_FACTS_CHK_TAC; S2N_MP_T2B_CALL_FACTS_TAC];;

let S2N_MP_ROOM2_T1_TAC =
  SUBGOAL_THEN `val (iowc:int32) + (val (iwc:int32) - 0) <= val (iosz:int32)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `~(val (iosz:int32) < val (iowc:int32) +
                   val (word_sub (iwc:int32) (irc:int32)))` THEN
    UNDISCH_TAC `val (word_sub (iwc:int32) (irc:int32)) =
                 val iwc - val irc` THEN
    UNDISCH_TAC `val (irc:int32) = 0` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_MP_ROOM2_T2B_TAC =
  SUBGOAL_THEN `val (iowc:int32) + (val (iwc:int32) - 0) <= val (iosz:int32)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `4 + val (iwc:int32) - (4 - val (iowc:int32)) <=
                 val (iosz:int32)` THEN
    UNDISCH_TAC `4 - val (iowc:int32) <= val (iwc:int32) - 0` THEN
    UNDISCH_TAC `~(3 < val (iowc:int32))` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_MP_HPREP2_REST =
  S2N_MP_STACK_CANON_TAC THEN S2N_MP_LEAVES_EX_TAC THEN
  S2N_MP_FRAME_MID_TAC s2n_mp_hr_w THEN
  W(fun (asl,g) ->
    let sc = s2n_mp_cur_s g in
    SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,`h:H`),sc))
      ASSUME_TAC THENL [S2N_MP_HEAP_KEEP_TAC; ALL_TAC]) THEN
  S2N_MP_IOV_TAC THEN
  S2N_MP_DROP_FRAME_TAC s2n_mp_hr_w THEN
  S2N_MP_FRAME_MID_TAC s2n_mp_wcall_w THEN
  S2N_MP_CALL_FACTS2_TAC THEN S2N_MP_PEND_TAC THEN S2N_MP_HIO_F1_TAC THEN
  S2N_MP_DROP_FRAME_TAC s2n_mp_wcall_w;;

let S2N_MP_HPREP2_TAC =
  S2N_MP_T2B_NORM4_TAC THEN
  (fun g -> (if !s2n_mp_hh = `hb:byte list` then S2N_MP_ROOM2_T1_TAC
             else S2N_MP_ROOM2_T2B_TAC) g) THEN
  S2N_MP_HPREP2_REST;;

(* ------------------------------------------------------------------------- *)
(* The call of the handler i (0: ClientHello, 1: Finished of the client) at  *)
(* the state sc that is the entry state of the handler, state number k - 1.  *)
(* The theorem of the call (the premise of the table entry of the contract,  *)
(* S2N_MP_HENTRY_TAC) is built before the orientation of the fact about the  *)
(* type of the message is flipped.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_HCALL_RUN3 i k =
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
    S2N_MP_CALL_HEAP3 S2N_MP_EXEC ens k);;

(* the call of s2n_finish_read with the contract of version 2, and the call *)
(* of the tail lemma of the success exit, with the hidden carry              *)

let S2N_MP_FR_RUN3 k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ens = s2n_mp_fr_ens2 asl sc in
    S2N_MP_DROP_WST_TAC THEN S2N_MP_UNMAP_FRAMES_TAC THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN S2N_MP_CALL_HEAP3 S2N_MP_EXEC ens k);;

let S2N_MP_TAIL_RUN3 th =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let k = int_of_string(String.sub (fst(dest_var sc)) 1
              (String.length(fst(dest_var sc)) - 1)) + 1 in
    let ens = s2n_mp_tail_ens th asl sc in
    S2N_MP_DROP_WST_TAC THEN S2N_MP_UNMAP_FRAMES_TAC THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN S2N_MP_CALL_HEAP3 S2N_MP_EXEC ens k);;

(* ------------------------------------------------------------------------- *)
(* After the handler and s2n_finish_read succeeded. T2b: the unprocessed     *)
(* bytes u = hb ++ d of the pass level appear in the post of the goal as     *)
(* (hb ++ d1) ++ d2 (the split d1 ++ d2 = d): they are rewritten back        *)
(* before the exit.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_UNORM_TAC =
  fun g ->
    if !s2n_mp_hh = `hb:byte list` then ALL_TAC g else
    W(fun (asl,_) ->
      let dsplit = s2n_mp_asm asl `APPEND (d1:byte list) d2 = d` in
      let th = REWRITE_CONV[GSYM APPEND_ASSOC; dsplit]
                 `APPEND (APPEND (hb:byte list) d1) d2` in
      REWRITE_TAC[th]) g;;

let S2N_MP_FR_SUCC3_TAC =
  S2N_MP_SUCC_FACTS2_TAC THEN S2N_MP_TAIL_RUN3 S2N_MP_TAIL680 THEN
  S2N_MP_UNORM_TAC THEN
  W(fun (asl,w) -> S2N_MP_SUCC_POST_TAC (s2n_mp_cur_s w));;

(* the tail of a handler that succeeded: the checkpoint and s2n_finish_read  *)

let S2N_MP_POST_HANDLER3_TAC =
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
      S2N_MP_FR_RUN3 (s2n_mp_snum(s2n_mp_cur_s w) + 1)) THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 680);
      S2N_MP_FR_SUCC3_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The whole path of the handler i from the dispatch of the entry of the     *)
(* table to the return: the two leaves are the failures of the handler (at   *)
(* the offset 584) and of s2n_finish_read (680).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_HANDLER3_REST_TAC i =
  S2N_MP_DISPATCH4_REST (if i = 0 then "s2n_establish_session"
                         else "s2n_tls13_client_finished_recv") THEN
  S2N_MP_HPREP2_TAC THEN
  W(fun (asl,w) ->
    let k = s2n_mp_snum(s2n_mp_cur_s w) + 1 in
    S2N_MP_HCALL_RUN3 i k THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 584);
      S2N_MP_POST_HANDLER3_TAC]);;

let S2N_MP_HANDLER3_TAC i =
  S2N_MP_DISPATCH_TAC THEN S2N_MP_HANDLER3_REST_TAC i;;

(* ------------------------------------------------------------------------- *)
(* The proofs of the paths (the statements of the parts spec file): the tree *)
(* of the proof of the loop with each case split of a condition of the path *)
(* decided by the assumption that the path states (a case split on a term c *)
(* when neither c nor its negation is assumed, so that the same tactics
   prove *)
(* the whole statement). *)
(* ------------------------------------------------------------------------- *)

(* The list-level conditions of a path (d = [], tls_hs_complete (hb ++ d), *)
(* HD (hb ++ d) = ...) are taken out of the assumptions after the
   introduction *)
(* (the simulation rewrites the goal with equations such as d = []) and kept *)
(* in s2n_mp_stash; the case splits of the tree consult both. *)

let s2n_mp_stash : thm list ref = ref [];;

let S2N_MP_HAS asl tm =
  exists (fun (_,th) -> concl th = tm) asl ||
  exists (fun th -> concl th = tm) !s2n_mp_stash;;

let s2n_mp_get asl tm =
  try snd(find (fun (_,th) -> concl th = tm) asl)
  with Failure _ -> find (fun th -> concl th = tm) !s2n_mp_stash;;

let s2n_mp_is_list_cond (c:term) : bool =
  let has_hd tm = can (find_term (fun t -> t = `HD (APPEND (hb:byte list) d)`))
    tm in
  c = `d:byte list = []` || c = `~(d:byte list = [])` ||
  c = `tls_hs_complete (APPEND (hb:byte list) d)` ||
  c = `~tls_hs_complete (APPEND (hb:byte list) d)` ||
  (has_hd c && not (can (find_term (fun t -> try fst(dest_const t) =
    "s2n_drv_mp_post" with Failure _ -> false)) c));;

let S2N_MP_STASH_TAC : tactic = fun (asl,w) ->
  let drop,keep = partition (fun (_,th) -> s2n_mp_is_list_cond (concl th)) asl
    in
  s2n_mp_stash := map snd drop;
  (([],null_inst),[(keep,w)],(fun _ [th] -> th));;

let S2N_MP_BRANCH (c:term) (yes:tactic) (no:tactic) : tactic =
  fun g ->
    let asl = fst g in
    let nc = mk_neg c in
    let inasl t = exists (fun (_,th) -> concl th = t) asl in
    let instash t = try Some(find (fun th -> concl th = t) !s2n_mp_stash)
                    with Failure _ -> None in
    if inasl c then yes g
    else if inasl nc then no g
    else match instash c with
      Some th -> (ASSUME_TAC th THEN yes) g
    | None ->
      match instash nc with
        Some th -> (ASSUME_TAC th THEN no) g
      | None -> (ASM_CASES_TAC c THENL [yes; no]) g;;

let S2N_MP_STASH_ACCEPT_TAC : tactic = fun (asl,w) ->
  ACCEPT_TAC (find (fun th -> concl th = w) !s2n_mp_stash) (asl,w);;

(* the statement of a path: the introduction, the facts, the first steps *)

let S2N_MP_PART_INTRO_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_MP_ENV_TAC THEN S2N_MP_GHOSTS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_MP_FRAME_CACHE_TAC THEN
  S2N_MP_STASH_TAC THEN
  S2N_MP_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_MP_FACTS3_TAC THEN S2N_MP_APART1_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [429844; 429852];;

(* d = [] and the registers of the cursors of `in` *)

let S2N_MP_DE_IFF = prove
 (`!(iwc:int32) (irc:int32) (d:byte list).
     val irc <= val iwc /\ LENGTH d = val iwc - val irc
     ==> (d = [] <=> word_sub iwc irc = word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL; GSYM VAL_EQ_0] THEN
  MP_TAC(ISPECL [`iwc:int32`; `irc:int32`] S2N_MP_VAL_SUB32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_MP_NIFF = TAUT `!p q. (p <=> q) ==> (~p <=> ~q)`;;

let S2N_MP_DE_BRIDGE_TAC =
  W(fun (asl,w) ->
    let de = `d:byte list = []` in
    let tgt = `word_sub (iwc:int32) (irc:int32) = word 0` in
    let iff = MP (ISPECL [`iwc:int32`; `irc:int32`; `d:byte list`]
      S2N_MP_DE_IFF)
      (CONJ (s2n_mp_asm asl `val(irc:int32) <= val(iwc:int32)`)
            (s2n_mp_asm asl `LENGTH (d:byte list) = val(iwc:int32) -
              val(irc:int32)`)) in
    if S2N_MP_HAS asl de then ASSUME_TAC (EQ_MP iff (s2n_mp_get asl de))
    else if S2N_MP_HAS asl (mk_neg de) then
      ASSUME_TAC (EQ_MP (MP (SPECL [de;tgt] S2N_MP_NIFF) iff)
                        (s2n_mp_get asl (mk_neg de)))
    else ALL_TAC);;

(* the head of the loop with the TLS 1.3 tables: the test of the record type *)
(* of the entry (the error BAD_MESSAGE), then the continuation k *)

let S2N_MP_HEAD13P_TAC (k:tactic) =
  TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]) THEN
  S2N_MP_T13_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [429880] THEN
  S2N_MP_T13_RT_TAC THEN S2N_MP_RUN0 THEN
  S2N_MP_BRANCH
   `tls13_sm_record_type_gcc13_O2 (EL (val (mn32:int32))
      (tls13_handshake_row_gcc13_O2 (val (ht32:int32)))) = 23`
   (s2n_mp_rt_pc_tac THEN S2N_MP_RUN0 THEN S2N_MP_M2_LEAF)
   (s2n_mp_rt_pc_tac THEN S2N_MP_RUN0 THEN k);;

let S2N_MP_HEAD12P_TAC (k:tactic) =
  TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]) THEN
  S2N_MP_T12_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [429880] THEN
  S2N_MP_T12_RT_TAC THEN S2N_MP_RUN0 THEN k;;

(* the test of handshake.io: header complete (T1, k1) or not (T2, k2) *)

let S2N_MP_HDRTESTP_TAC (k1:tactic) (k2:tactic) =
  SUBGOAL_THEN `iorc:int32 = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
  S2N_MP_BRANCH `3 < val(iowc:int32)`
   (S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_MP_HI_CONST 3] THEN k1)
   (S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_MP_HI_CONST 3] THEN k2);;

let S2N_MP_T1_NONNULL_TAC =
    SUBGOAL_THEN `~((idata:int64) = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `isize:int32 = word 0` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          if concl th = `(idata:int64) = word 0 ==> (isize:int32) = word 0`
          then MATCH_MP_TAC th else NO_TAC) THEN
        FIRST_ASSUM(fun th ->
          if concl th = `(idata:int64) = word 0` then ACCEPT_TAC th
          else NO_TAC);
        ALL_TAC] THEN
      SUBGOAL_THEN `val(isize:int32) = 0` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          if concl th = `(isize:int32) = word 0` then
            REWRITE_TAC[th; VAL_WORD_0]
          else NO_TAC);
        ALL_TAC] THEN
      SUBGOAL_THEN `val(iwc:int32) = 0 /\ val(irc:int32) = 0` MP_TAC THENL
       [S2N_MP_ARITH_WITH
          [`val(isize:int32) = 0`; `val(ihwm:int32) <= val(isize:int32)`;
           `val(iwc:int32) <= val(ihwm:int32)`;
           `val(irc:int32) <= val(iwc:int32)`];
        ALL_TAC] THEN
      REWRITE_TAC[VAL_EQ_0] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_neg(concl th) && is_eq(dest_neg(concl th)) &&
           (try lhand(dest_neg(concl th)) = `word_sub (iwc:int32) (irc:int32)`
            with Failure _ -> false)
        then MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[WORD_SUB_REFL];
      ALL_TAC];;

let S2N_MP_T1_TO_COPY0 =
  S2N_MP_HB_LEN_TAC THEN S2N_MP_HDR4_TAC THEN S2N_MP_APART_TAC THEN
  S2N_MP_PH_PRE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_OK) [] THEN
  S2N_MP_ROOM_HB_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_HI_CONST 65536] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_OK) [layout "s2n_stuffer_copy"]
    THEN
  S2N_MP_T1_NUM_TAC THEN S2N_MP_T1_INC_TAC THEN S2N_MP_T1_CASE_TAC THEN
  S2N_MP_T1_CPFACTS_TAC;;

(* the split on whether `in` has bytes left, decided by d = [] *)

let S2N_MP_T1_SPLITP_TAC (k1:tactic) (k2:tactic) =
  S2N_MP_DE_BRIDGE_TAC THEN
  S2N_MP_BRANCH `word_sub (iwc:int32) (irc:int32) = word 0`
   k1
   (S2N_MP_T1_NONNULL_TAC THEN k2);;

(* ------------------------------------------------------------------------- *)
(* The test of the completeness of the message after the copy: the equation  *)
(* of the registers (the case of the code) from tls_hs_complete (hb ++ d). *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_COMPLETE_IFF = prove
 (`!(iowc:int32) (av:int32) (n:num).
     n < 2 EXP 24 /\ 4 <= val iowc /\ val iowc + val av < 2 EXP 32
     ==> (word_sub (word_add iowc av) (word 4) = word n <=>
          val iowc + val av = 4 + n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPECL [`iowc:int32`; `av:int32`; `n:num`]
                                 S2N_MP_COMPLETE_NUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `word_add (iowc:int32) av = word(val iowc + val av)`
      ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `4 + n = n + 4`] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let S2N_MP_T1_COMPLETE_IFF = prove
 (`!(hb:byte list) (d:byte list) (iowc:int32) (av:int32).
     4 <= LENGTH hb /\ LENGTH hb = val iowc /\ LENGTH d = val av /\
     val iowc + val av < 2 EXP 32 /\
     tls_num [EL 1 hb; EL 2 hb; EL 3 hb] < 2 EXP 24
     ==> (tls_hs_complete (APPEND hb d) <=>
          word_sub (word_add iowc av) (word 4) =
          word(tls_num [EL 1 hb; EL 2 hb; EL 3 hb]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`iowc:int32`; `av:int32`;
                 `tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb]`]
                S2N_MP_COMPLETE_IFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`hb:byte list`; `d:byte list`] S2N_MP_EL_APPEND4) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_hs_complete; LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let S2N_MP_T1B_BRIDGE_TAC =
  W(fun (asl,w) ->
    let cp = `tls_hs_complete (APPEND (hb:byte list) d)` in
    if not (S2N_MP_HAS asl cp || S2N_MP_HAS asl (mk_neg cp)) then ALL_TAC else
    let get = s2n_mp_asm asl in
    let vsub = MP (ISPECL [`iwc:int32`; `irc:int32`] S2N_MP_VAL_SUB32)
                  (get `val(irc:int32) <= val(iwc:int32)`) in
    let ceq = `word_sub (word_add (iowc:int32) (word_sub (iwc:int32)
                  (irc:int32))) (word 4) =
               word(tls_num [EL 1 (hb:byte list); EL 2 hb; EL 3 hb])` in
    SUBGOAL_THEN `val(iowc:int32) + val(word_sub (iwc:int32) (irc:int32)) <
                  2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `iosz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      MP_TAC vsub THEN
      S2N_MP_ARITH_WITH
        [`val(iowc:int32) + val(iwc:int32) <= val(iosz:int32)`;
         `val(irc:int32) = 0`];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (hb:byte list) = val(iowc:int32)` ASSUME_TAC THENL
     [S2N_MP_ARITH_WITH
        [`LENGTH (hb:byte list) = val(iowc:int32) - val(iorc:int32)`;
         `val(iorc:int32) = 0`];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (d:byte list) = val(word_sub (iwc:int32) (irc:int32))`
      ASSUME_TAC THENL
     [MP_TAC vsub THEN
      S2N_MP_ARITH_WITH
        [`LENGTH (d:byte list) = val(iwc:int32) - val(irc:int32)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`hb:byte list`; `d:byte list`; `iowc:int32`;
                   `word_sub (iwc:int32) (irc:int32)`] S2N_MP_T1_COMPLETE_IFF)
                     THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun iff ->
      if S2N_MP_HAS asl cp then ASSUME_TAC (EQ_MP iff (s2n_mp_get asl cp))
      else ASSUME_TAC (EQ_MP (MP (SPECL [cp;ceq] S2N_MP_NIFF) iff)
                             (s2n_mp_get asl (mk_neg cp)))));;

let S2N_MP_T1B_SPLITP_TAC (kc:tactic) (ki:tactic) =
  S2N_MP_T1B_BRIDGE_TAC THEN
  S2N_MP_BRANCH s2n_mp_complete_eq
   (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN kc)
   (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN ki);;

(* HD (hb ++ d) in the assumptions of the path as HD hh (T1: hb, T2b: hb ++
   d1) *)

let S2N_MP_HD_BRIDGE_TAC =
  W(fun (asl,_) ->
    let hdap = s2n_mp_hdapp asl in
    let hdm = filter (fun th -> not(concl th = concl hdap) &&
                                can (find_term (fun t -> t = `HD (APPEND
                                  (hb:byte list) d)`)) (concl th))
                     !s2n_mp_stash in
    let ns = map (REWRITE_RULE[hdap]) hdm in
    s2n_mp_stash := ns @ (filter (fun th -> not(mem th hdm)) !s2n_mp_stash);
    ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tree of the paths of TLS 1.3 (state_machine = 2) that have no table *)
(* test beyond the head: T1 (the header of the message is complete in *)
(* handshake.io) and T2a (the bytes of `in` do not complete it).             *)
(* ------------------------------------------------------------------------- *)

(* 4 - iowc <= iwc: the test of T2, in the form of the code (- 0) *)

let S2N_MP_LK_BRIDGE_TAC =
  W(fun (asl,w) ->
    let lk = `4 - val(iowc:int32) <= val(iwc:int32)` in
    let lk0 = `4 - val(iowc:int32) <= val(iwc:int32) - 0` in
    if S2N_MP_HAS asl lk then
      ASSUME_TAC (MP (ARITH_RULE (mk_imp(lk,lk0))) (s2n_mp_get asl lk))
    else if S2N_MP_HAS asl (mk_neg lk) then
      ASSUME_TAC (MP (ARITH_RULE (mk_imp(mk_neg lk,mk_neg lk0)))
                     (s2n_mp_get asl (mk_neg lk)))
    else ALL_TAC);;

let S2N_MP_T2SPLITP_TAC (kb:tactic) (ka:tactic) =
  S2N_MP_LK_BRIDGE_TAC THEN
  S2N_MP_BRANCH `4 - val(iowc:int32) <= val(iwc:int32) - 0`
   (S2N_PC_TAC[NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64] THEN kb)
   (S2N_PC_TAC[NOCARRY_WORD_SUB; WORD_ZX_ZX_32_64] THEN ka);;

(* T1: complete header. m6: the tree of a complete message that is not a   *)
(* HelloRequest. *)

let S2N_MP_T1P_TREE (m6:tactic) =
  S2N_MP_T1_TO_COPY0 THEN
  S2N_MP_T1_SPLITP_TAC
   S2N_MP_T1A_LEAF
   (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPB) [] THEN
    S2N_MP_T1B_SPLITP_TAC
     (S2N_MP_HD_BRIDGE_TAC THEN
      S2N_MP_BRANCH `HD (hb:byte list) = word 0` S2N_MP_HRQ_LEAF m6)
     S2N_MP_INC_LEAF);;

(* T2: the header is not complete: the copy of the bytes of `in` (T2b, kb) *)
(* or not enough bytes (T2a)                                                 *)

let S2N_MP_T2A_TREE =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPB) [layout "s2n_stuffer_copy"] THEN
  S2N_MP_T2A_CPFACTS_TAC THEN S2N_MP_T2A_INCOMPLETE_TAC THEN
  S2N_MP_T1_SPLITP_TAC S2N_MP_T2A0_TAC S2N_MP_T2A1_TAC;;

let S2N_MP_T2P_TREE (kb:tactic) =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPA') [] THEN
  S2N_MP_T2_PRE_TAC THEN
  S2N_MP_T2SPLITP_TAC kb S2N_MP_T2A_TREE;;

(* the whole path: TLS 1.3 *)

let S2N_MP_PART13_TREE (m6:tactic) (t2b:tactic) =
  S2N_MP_PART_INTRO_TAC THEN
  S2N_MP_BRANCH `sm32:int32 = word 2`
   (S2N_MP_HEAD13P_TAC
     (S2N_MP_HDRTESTP_TAC (S2N_MP_T1P_TREE m6) (S2N_MP_T2P_TREE t2b)))
   ALL_TAC;;

(* the whole path: TLS 1.2 (state_machine <> 2; m6: the tree of a complete  *)
(* message that is not a HelloRequest; t2b: the tree of T2b)                 *)

let S2N_MP_PART12_TREE (m6:tactic) (t2b:tactic) =
  S2N_MP_PART_INTRO_TAC THEN
  S2N_MP_BRANCH `sm32:int32 = word 2`
   ALL_TAC
   (S2N_MP_HEAD12P_TAC
     (S2N_MP_HDRTESTP_TAC (S2N_MP_T1P_TREE m6) (S2N_MP_T2P_TREE t2b)));;

(* the trees of T2b (the header completed by the bytes of `in`) are defined *)
(* by the files that follow; until then a path that reaches them fails     *)

let S2N_MP_T2BP_TREE = FAIL_TAC "S2N_MP_T2BP_TREE is not defined yet";;
let S2N_MP_T2BP12_TREE = FAIL_TAC "S2N_MP_T2BP12_TREE is not defined yet";;

(* ------------------------------------------------------------------------- *)
(* The checks of the table entry (offsets 428 to 580) with the cases decided *)
(* by the conditions of the path; the contradictions that close the branches *)
(* that the path excludes.                                                   *)
(* ------------------------------------------------------------------------- *)

(* a branch that the conditions of the path exclude: an assumption and its   *)
(* negation (an equation also reversed), or two equations to different       *)
(* words (the type bytes 1 and 20)                                           *)

let S2N_MP_CONTRA_TAC : tactic = fun (asl,w) ->
  let ths = map snd asl @ !s2n_mp_stash in
  let sym th = if is_eq (concl th) then [th; SYM th] else [th] in
  let all = List.concat (map sym ths) in
  let negs = filter (fun th -> is_neg (concl th)) all in
  let pair = tryfind (fun nth ->
      let p = dest_neg (concl nth) in
      (nth, find (fun th -> concl th = p) all)) negs in
  CONTR_TAC (MP (NOT_ELIM (fst pair)) (snd pair)) (asl,w);;

let S2N_MP_WORDS_CONTRA_TAC : tactic = fun (asl,w) ->
  let ths = map snd asl @ !s2n_mp_stash in
  let eqs = List.concat (map (fun th -> if is_eq (concl th)
                      then [th; SYM th] else []) ths) in
  let is_wlit t = try (let (f,a) = dest_comb t in
                       fst(dest_const f) = "word" && is_numeral a)
                  with Failure _ -> false in
  let pair = tryfind (fun e1 ->
      if not (is_wlit (lhs (concl e1))) then failwith "no" else
      tryfind (fun e2 ->
        if lhs (concl e2) = rhs (concl e1) && is_wlit (rhs (concl e2))
           && not (rhs (concl e2) = lhs (concl e1))
        then (e1,e2) else failwith "no") eqs) eqs in
  let th = TRANS (fst pair) (snd pair) in
  let f = EQ_MP (WORD_REDUCE_CONV (concl th)) th in
  CONTR_TAC f (asl,w);;

let S2N_MP_EXCLUDED_TAC = FIRST [S2N_MP_CONTRA_TAC; S2N_MP_WORDS_CONTRA_TAC];;

(* the pass of the checks excluded by ~pass (the failing paths): the four *)
(* facts of the pass are assumptions in the success branch *)

let S2N_MP_NPASS_CONTRA_TAC =
  S2N_MP_HD_BRIDGE_TAC THEN
  W(fun (asl,w) ->
    let nth = find (fun th -> let c = concl th in
        is_neg c && is_conj (dest_neg c) &&
        can (find_term (fun t -> try fst(dest_const t) =
                          "tls13_sm_writer_gcc13_O2" with Failure _ -> false))
                            c)
        (map snd asl @ !s2n_mp_stash) in
    let cj = dest_neg (concl nth) in
    SUBGOAL_THEN cj (fun th -> CONTR_TAC (MP (NOT_ELIM nth) th)) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_MP_STASH_ACCEPT_TAC]);;

(* M6A_GEN of part20.ml with the case splits as S2N_MP_BRANCH *)

let S2N_MP_M6AP_GEN (leaf:tactic) (success:tactic) =
  S2N_MP_E21_TAC THEN
  S2N_MP_BRANCH (mk_eq(mk_comb(s2n_mp_fld_mt,s2n_mp_e),`13`))
   (S2N_MP_WR83_TAC THEN
    s2n_mp_field_pc_tac s2n_mp_fld_mt 13 THEN S2N_MP_RUN0 THEN
    S2N_MP_BRANCH (mk_eq(s2n_mp_hd_hh (),`word 13:byte`))
     (s2n_mp_wire_pc_tac 13 THEN S2N_MP_RUN0 THEN
      S2N_MP_BRANCH (mk_eq(mk_comb(s2n_mp_fld_rt,s2n_mp_e),`22`))
       (s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf)
       (s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf))
     (s2n_mp_wire_pc_tac 13 THEN leaf))
   (s2n_mp_field_pc_tac s2n_mp_fld_mt 13 THEN S2N_MP_RUN0 THEN
    S2N_MP_BRANCH (mk_eq(mk_comb(s2n_mp_fld_rt,s2n_mp_e),`22`))
     (s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN S2N_MP_RUN0 THEN
      S2N_MP_BRANCH (s2n_mp_mt_eq_wire ())
       (s2n_mp_mt_wire_pc_tac () THEN
        S2N_MP_RUN0 THEN
        S2N_MP_BRANCH (mk_eq(mk_comb(s2n_mp_fld_wr,s2n_mp_e),`83`))
         (s2n_mp_field_pc_tac s2n_mp_fld_wr 83 THEN leaf)
         (s2n_mp_field_pc_tac s2n_mp_fld_wr 83 THEN success))
       (s2n_mp_mt_wire_pc_tac () THEN leaf))
     (s2n_mp_field_pc_tac s2n_mp_fld_rt 22 THEN leaf));;

(* the dispatch of the entry to the handler of the message type: the case    *)
(* that the conditions of the path exclude is closed by the contradiction    *)

let S2N_MP_ENTRYP_TAC =
  S2N_MP_ENTRY_TAC THENL
   [S2N_MP_HD_BRIDGE_TAC THEN S2N_MP_DISPATCH_TAC THEN
    FIRST [S2N_MP_EXCLUDED_TAC; S2N_MP_HANDLER3_REST_TAC 0];
    S2N_MP_HD_BRIDGE_TAC THEN S2N_MP_DISPATCH_TAC THEN
    FIRST [S2N_MP_EXCLUDED_TAC; S2N_MP_HANDLER3_REST_TAC 1]];;

(* the complete message that is not a HelloRequest in TLS 1.3 (T1): the     *)
(* checks (the failing leaves) and the handlers (the success)                *)

let S2N_MP_M6P_TREE =
  S2N_MP_M6_PREFIX_TAC THEN
  S2N_MP_HD_BRIDGE_TAC THEN
  S2N_MP_M6AP_GEN (FIRST [S2N_MP_EXCLUDED_TAC; S2N_MP_M6_LEAF2])
                  (FIRST [S2N_MP_NPASS_CONTRA_TAC; S2N_MP_ENTRYP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ClientHello at the first position of TLS 1.2                         *)
(* (state_machine <> 2) in s2n_handshake_message_process.                    *)
(*                                                                           *)
(* The entry of the table of message types of TLS 1.2 at the position (the   *)
(* handshake type t, the message number 0) is the first entry of the table:  *)
(* the invariant says that the first entry of every row of the table of      *)
(* handshakes is 0 and that the entry 0 of the table of message types has    *)
(* the record type 22, the message type 1 and the writer 67 (s2n_drv_t12).   *)
(* The checks of the code (offsets 428 to 580) therefore pass iff the type   *)
(* of the message is 1; their failure is the error of the message type.      *)
(* The handler is the pointer of the first entry for the server: the         *)
(* relocated slot at pc + 1140752, which is s2n_establish_session (the       *)
(* handler of the ClientHello of TLS 1.3); after the call the position is    *)
(* that of TLS 1.3 and the rest of the path is the one of TLS 1.3.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The bytes of the first entry of the table of TLS 1.2 (504 bytes at        *)
(* pc + 1140744, the ghost sm12): from sm12 MOD 2 EXP 24 the record type,    *)
(* the message type and the writer, and from the relocated slot of the       *)
(* environment the pointer of the handler for the server.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_BYTE_OF_MOD = prove
 (`!x. x MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67
       ==> x MOD 256 = 22 /\ (x DIV 256) MOD 256 = 1 /\
           (x DIV 65536) MOD 256 = 67`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x MOD 65536 = 278 /\ x MOD 256 = 22` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`x:num`; `2`; `24`; `16`] MOD_MOD_EXP_MIN);
      MP_TAC(SPECL [`x:num`; `2`; `24`; `8`] MOD_MOD_EXP_MIN)] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_MP_T12_BYTE = prove
 (`!(s:armstate) b d k.
     read (memory :> bytes(b,504)) s = d /\ k + 1 <= 504
     ==> read (memory :> bytes8 (word_add b (word k))) s =
         word((d DIV 2 EXP (8 * k)) MOD 2 EXP 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BYTES8_WBYTES] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `b:int64`;
                 `504`; `d:num`; `k:num`; `s:armstate`]
                (INST_TYPE [`:8`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8]);;

let S2N_MP_T12_WORD = prove
 (`!(s:armstate) b d k.
     read (memory :> bytes(b,504)) s = d /\ k + 8 <= 504
     ==> read (memory :> bytes64 (word_add b (word k))) s =
         word((d DIV 2 EXP (8 * k)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BYTES64_WBYTES] THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `b:int64`;
                 `504`; `d:num`; `k:num`; `s:armstate`]
                (INST_TYPE [`:64`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8]);;

let S2N_MP_T12_FLD = prove
 (`!pc (s:armstate) sm12.
     read (memory :> bytes(word(pc + 1140744),504)) s = sm12 /\
     sm12 MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67 /\
     (sm12 DIV 2 EXP 64) MOD 2 EXP 64 = pc + 414192
     ==> read (memory :> bytes8
                 (word_add (word(pc + 1140744)) (word 1))) s = word 1 /\
         read (memory :> bytes8
                 (word_add (word(pc + 1140744)) (word 2))) s = word 67 /\
         read (memory :> bytes64
                 (word_add (word(pc + 1140744)) (word 8))) s =
         word(pc + 414192)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP S2N_MP_BYTE_OF_MOD
    (ASSUME `sm12 MOD 2 EXP 24 = 22 + 256 * 1 + 65536 * 67`)) THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:armstate`; `word(pc + 1140744):int64`; `sm12:num`;
                   `1`] S2N_MP_T12_BYTE) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `2 EXP (8 * 1) = 256`;
                ARITH_RULE `2 EXP 8 = 256`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`s:armstate`; `word(pc + 1140744):int64`; `sm12:num`;
                   `2`] S2N_MP_T12_BYTE) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `2 EXP (8 * 2) = 65536`;
                ARITH_RULE `2 EXP 8 = 256`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`s:armstate`; `word(pc + 1140744):int64`; `sm12:num`;
                   `8`] S2N_MP_T12_WORD) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
    ASM_REWRITE_TAC[]]);;

(* the first handler of the first entry, from the relocated slot of the     *)
(* environment (the slot at pc + 0x116810 holds pc + 414192, the address of  *)
(* s2n_establish_session): the bytes 8 to 15 of the table as a number        *)

let S2N_MP_ENV_T12_SLOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s /\ pc + 1221912 <= 2 EXP 64
     ==> (sm12 DIV 2 EXP 64) MOD 2 EXP 64 = pc + 414192`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0x116810]) th))
    else NO_TAC) THEN
  MP_TAC(ISPECL [`s:armstate`; `word(pc + 1140744):int64`; `sm12:num`;
                 `8`] S2N_MP_T12_WORD) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word(pc + 1140744):int64) (word 8) =
                word_add (word pc) (word 1140752)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sm12 DIV 2 EXP 64) MOD 2 EXP 64 MOD 2 EXP 64 =
                (sm12 DIV 2 EXP 64) MOD 2 EXP 64` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + 414192) MOD 2 EXP 64 = pc + 414192` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first entry of every row of the table of TLS 1.3 is the ClientHello   *)
(* (entry 0 of tls13_state_machine: record type 22, message type 1, writer   *)
(* 67): the premise of the receive contract, a statement about the tables of *)
(* TLS 1.3 at the position of the connection, holds at the first position of *)
(* TLS 1.2 (the message number is 0, whatever the handshake type).           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ROW0 = prove
 (`!t. EL 0 (tls13_handshake_row_gcc13_O2 t) = 0`,
  GEN_TAC THEN
  ASM_CASES_TAC `MEM t (MAP FST tls13_handshake_types_gcc13_O2)` THENL
   [UNDISCH_TAC `MEM t (MAP FST tls13_handshake_types_gcc13_O2)` THEN
    REWRITE_TAC[TLS13_HANDSHAKE_KEYS_GCC13_O2; MEM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV(RAND_CONV TLS13_HANDSHAKE_ROW_CONV_GCC13_O2)) THEN
    CONV_TAC(LAND_CONV EL_CONV) THEN
    REFL_TAC;
    MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_DEFAULT_GCC13_O2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EL; ARITH_RULE `32 = SUC 31`; REPLICATE; HD]]);;

let S2N_MP_SM0 = prove
 (`tls13_sm_writer_gcc13_O2 0 = 67 /\
   tls13_sm_record_type_gcc13_O2 0 = TLS_HANDSHAKE /\
   tls13_sm_message_type_gcc13_O2 0 = 1`,
  CONV_TAC TLS13_TABLES_CONV_GCC13_O2);;

(* ------------------------------------------------------------------------- *)
(* The event of the ClientHello can come next after the empty trace: the     *)
(* entry 0 of the row 35 of TLS 1.3 is the ClientHello, and S2N_MP_ENTRY_    *)
(* EVENT (the lemma of the entries of the client) gives the event.           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T12_NEXT = prove
 (`!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost).
     tls_in_wait P cfg g /\ tls_g_tr g = []
     ==> tls_srv_next_event (tls_g_tr g) (s2n_hsl_recv_ev (word 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `35`; `0`]
                S2N_MP_ENTRY_EVENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_MP_ROW0; S2N_MP_SM0] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC TLS13_TABLES_CONV_GCC13_O2 THEN REWRITE_TAC[NOT_CONS_NIL];
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_ODD];
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_ODD];
      CONV_TAC TLS13_TABLES_CONV_GCC13_O2;
      REWRITE_TAC[s2n_rel_progress; SUB_LIST_CLAUSES;
                  tls13_rfc_records_of_gcc13_O2; tls_opt_all; MAP;
                  tls_no_rccs; FILTER] THEN CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[S2N_MP_ROW0; S2N_MP_SM0] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[]]);;

(* the comparison of the type of the entry (1) with the type of the message *)

let S2N_MP_CMP_BYTE1 = prove
 (`!b:byte. val(word_sub (word 1:int32)
                 (word_zx (word_zx (word_zx b:int32):int64):int32)) = 0 <=>
            b = word 1`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tactics. At the state of the checks (offset 428, a complete message   *)
(* that is not a HelloRequest, state_machine <> 2) the facts about the first *)
(* entry of the table are added where the code loads them.                   *)
(* ------------------------------------------------------------------------- *)

(* the pointer of the handler of the first entry, as a fact about the ghost *)
(* sm12 (from the environment of the entry state)                            *)

let S2N_MP_T12_SLOT_TAC =
  W(fun (asl,w) ->
    let env = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_srv_env") asl) in
    ASSUME_TAC (MATCH_MP S2N_MP_ENV_T12_SLOT
      (CONJ env (s2n_mp_asm asl `pc + 1221912 <= 2 EXP 64`))));;

(* the facts about the first entry at the current state: its message type,   *)
(* its writer and the pointer of the handler of the server                   *)

let S2N_MP_T12_FLD_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let t12 = snd(find (fun (_,th) ->
      s2n_mp_hd (concl th) = "s2n_drv_t12") asl) in
    let t12th = REWRITE_RULE[s2n_drv_t12] t12 in
    MP_TAC(SPECL [`pc:num`; s; `sm12:num`] S2N_MP_T12_FLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ACCEPT_TAC(CONJUNCT2 t12th);
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))]);;

(* the pointer of the handler also in the form with the mode (0) shifted     *)
(* added to the entry, as the simulation computes the address of the load    *)

let S2N_MP_T12_HFACT_TAC =
  S2N_MP_T12_FLD_TAC THEN
  W(fun (asl,w) ->
    let s = rand w in
    let tm = vsubst [s,`s:armstate`]
      `read (memory :> bytes64
               (word_add (word_add (word(pc + 1140744)) (word 0))
                         (word 8))) s = word(pc + 414192)` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[WORD_ADD_0] THEN
      FIRST_ASSUM(fun th ->
        if concl th = vsubst [s,`s:armstate`]
          `read (memory :> bytes64
                   (word_add (word(pc + 1140744)) (word 8))) s =
           word(pc + 414192)` then ACCEPT_TAC th else NO_TAC);
      ALL_TAC]);;

(* the facts of the entry for the call of the handler of the ClientHello:    *)
(* the next event (from the empty trace of the first position) and the type  *)
(* of the message as word 1 = HD hh                                          *)

let S2N_MP_ENTRY12_TAC =
  W(fun (asl,w) ->
    let reads = s2n_mp_asm_p asl (fun c -> s2n_mp_hd c = "tls_srv_reads") in
    let in_wait = CONJUNCT1(CONJUNCT2(REWRITE_RULE[tls_srv_reads] reads)) in
    let prog = s2n_mp_asm_p asl (fun c ->
      s2n_mp_hd c = "s2n_rel_progress") in
    let pth = MATCH_MP S2N_MP_PROGRESS12
      (CONJ (s2n_mp_asm asl `~(sm32:int32 = word 2)`) prog) in
    let nxt = MP (SPECL [s2n_mp_prims; `cfg:tls_cfg`; `g:tls_ghost`]
                        S2N_MP_T12_NEXT)
                 (CONJ in_wait (CONJUNCT2 pth)) in
    ASSUME_TAC nxt THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = mk_eq(s2n_mp_hd_hh (),`word 1:byte`)
      then ASSUME_TAC (SYM th) else NO_TAC));;

(* the table-entry premise of the receive contract at the first position of *)
(* TLS 1.2: the message number is 0 and the first entry of every row of the  *)
(* table of TLS 1.3 is the ClientHello (writer 67, record type 22, type 1)  *)

let S2N_MP_HENTRY12_TAC =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let ens,_,_ = s2n_mp_hcall_ens 0 asl sc in
    let (_,args) = strip_comb(concl ens) in
    let (sv,body) = dest_abs(el 1 args) in
    let rec flat tm = if is_conj tm then flat (lhand tm) @ flat (rand tm)
                      else [tm] in
    match filter (fun c -> s2n_mp_hd c = "LET")
                 (flat (vsubst [sc,sv] body)) with
      [let_tm] ->
        let prog = s2n_mp_asm_p asl (fun c ->
          s2n_mp_hd c = "s2n_rel_progress") in
        let pth = MATCH_MP S2N_MP_PROGRESS12
          (CONJ (s2n_mp_asm asl `~(sm32:int32 = word 2)`) prog) in
        SUBGOAL_THEN let_tm ASSUME_TAC THENL
         [ASSUME_TAC (CONJUNCT1 pth) THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[S2N_MP_ROW0; S2N_MP_SM0];
          ALL_TAC]
    | _ -> ALL_TAC);;

(* the call of the handler of the ClientHello at the first position of TLS   *)
(* 1.2: S2N_MP_HCALL_RUN2 0 with the premise of the entry of the table       *)

let S2N_MP_HCALL_RUN12 k =
  W(fun (asl,w) ->
    let sc = s2n_mp_cur_s w in
    let mtv = `word 1:byte` in
    let ens,ft,pend_in = s2n_mp_hcall_ens 0 asl sc in
    let hdth = s2n_mp_asm asl (mk_eq(mtv,s2n_mp_hd_hh ())) in
    S2N_MP_HENTRY12_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th = concl hdth
                            then ASSUME_TAC (SYM hdth) else NO_TAC) THEN
    S2N_MP_HIO_F2_TAC sc THEN
    MAP_EVERY ASSUME_TAC [ft; pend_in] THEN
    S2N_MP_PRECALL_CLEAN_TAC THEN
    S2N_MP_CALL_HEAP2 S2N_MP_EXEC ens k);;

(* the path of the handler from the state at offset 532 (the checks of the  *)
(* record type, the message type and the writer passed): the pointer of the *)
(* first entry, the call of s2n_establish_session, and the rest as for TLS   *)
(* 1.3 (the position after the handler is that of TLS 1.3)                   *)

let S2N_MP_HANDLER12_TAC =
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430320] THEN
  S2N_MP_T12_HFACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS)
    [layout "s2n_establish_session"] THEN
  S2N_MP_ENTRY12_TAC THEN
  S2N_MP_HPREP_TAC THEN
  W(fun (asl,w) ->
    let k = s2n_mp_snum(s2n_mp_cur_s w) + 1 in
    S2N_MP_HCALL_RUN12 k THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 584);
      S2N_MP_POST_HANDLER2_TAC]);;

(* the lookups of the first entry of the table, from the state at offset 428 *)
(* (a complete message whose type is not 0, the facts of the lengths and the *)
(* contents of handshake.io done) to the test of the type of the message of  *)
(* the entry (1) against that of the message                                 *)

let S2N_MP_M6_TAIL12_TAC =
  S2N_MP_RUN0 THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN0 THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430228] THEN
  S2N_MP_T12_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430244] THEN
  S2N_MP_T12_SLOT_TAC THEN S2N_MP_T12_FLD_TAC THEN S2N_MP_RUN0;;

(* the test of the type of the message: it is that of the first entry (1)   *)
(* and the handler of the ClientHello is called, or it is not and the code  *)
(* reports the error of the message type (leaf). The case is decided by the *)
(* conditions of the part (BRANCH) and the type is that of hh (hb in T1,    *)
(* hb ++ d1 in T2b: s2n_mp_hh at the time the tactic is built)              *)

let s2n_mp_ch12_pc_tac () =
  S2N_PC_TAC[ISPEC (s2n_mp_hd_hh ()) S2N_MP_CMP_BYTE1];;

let S2N_MP_M6P12_GEN (handler:tactic) (leaf:tactic) =
  S2N_MP_HD_BRIDGE_TAC THEN
  S2N_MP_BRANCH (mk_eq(s2n_mp_hd_hh (),`word 1:byte`))
   (s2n_mp_ch12_pc_tac () THEN handler)
   (s2n_mp_ch12_pc_tac () THEN leaf);;

(* the complete message that is not a HelloRequest at the first position of  *)
(* TLS 1.2 in T1 (the header is complete in handshake.io): the m6 slot of    *)
(* S2N_MP_PART12_TREE m6 t2b                                                 *)

let S2N_MP_M6P12_TREE : tactic = fun g ->
  s2n_mp_hh := `hb:byte list`;
  (S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
   S2N_MP_M6_FACTS_TAC THEN S2N_MP_M6_FACTS2_TAC THEN
   S2N_MP_M6_TAIL12_TAC THEN
   S2N_MP_M6P12_GEN S2N_MP_HANDLER12_TAC S2N_MP_M6_LEAF2) g;;
