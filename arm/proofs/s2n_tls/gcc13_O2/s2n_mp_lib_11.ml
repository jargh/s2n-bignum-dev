(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Part 11 of the tactics and the lemmas for the proofs of the paths of the  *)
(* loop of s2n_handshake_message_process (see s2n_mp_lib_01.ml): the paths   *)
(* with the header of the message completed by the first bytes of `in` (T2b) *)
(* and the tree of their proofs.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_10.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1 (T2B-A) of the proof of s2n_handshake_message_process: the T2b     *)
(* slot of the unified tree of the parts (S2N_MP_PART13_TREE m6 t2b of       *)
(* part66.ml). T2b: the header of the message is completed by the first d1   *)
(* bytes of `in` (d = d1 ++ d2), parsed, then d2 is copied (nothing, or      *)
(* what is there up to the length of the message).                          *)
(*                                                                           *)
(* Load after part66b.ml (the order of asm/build_lib.py). The tree is        *)
(* S2N_MP_T2BP_GEN m6: m6 is the tactic of the complete message that is not  *)
(* a HelloRequest, at the offset 428, with the facts of S2N_MP_T2B_M6_FACTS_ *)
(* TAC done and s2n_mp_hh = APPEND hb d1.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The test of the completeness of the message after the second copy: the    *)
(* equation of the registers (the case of the code) from the condition of    *)
(* the path tls_hs_complete (hb ++ d), as for T1 (part65b.ml).               *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_COMPLETE_IFF = prove
 (`!(u:byte list) (h4:byte list) (av:int32).
     LENGTH u = 4 + val av /\ 4 + val av < 2 EXP 32 /\
     tls_num [EL 1 h4; EL 2 h4; EL 3 h4] < 2 EXP 24 /\
     EL 1 u = EL 1 h4 /\ EL 2 u = EL 2 h4 /\ EL 3 u = EL 3 h4
     ==> (tls_hs_complete u <=>
          word_sub (word_add (word 4:int32) av) (word 4) =
          word(tls_num [EL 1 h4; EL 2 h4; EL 3 h4]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word 4:int32`; `av:int32`;
                 `tls_num [EL 1 (h4:byte list); EL 2 h4; EL 3 h4]`]
                S2N_MP_COMPLETE_IFF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_MP_VAL_WORD4] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[tls_hs_complete; S2N_MP_VAL_WORD4] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let s2n_mp_t2b_av =
  `word_sub (iwc:int32) (word_sub (word 4:int32) (iowc:int32))`;;

let S2N_MP_T2B_BRIDGE_TAC =
  W(fun (asl,w) ->
    let cp = `tls_hs_complete (APPEND (hb:byte list) d)` in
    if not (S2N_MP_HAS asl cp || S2N_MP_HAS asl (mk_neg cp)) then ALL_TAC else
    let get = s2n_mp_asm asl in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = get `LENGTH (APPEND (hb:byte list) d1) = 4` in
    let l2 = get `LENGTH (d2:byte list) =
                  val(iwc:int32) - (4 - val(iowc:int32))` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                            (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    let bnd = get `tls_num [EL 1 (APPEND (hb:byte list) d1);
                            EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)] <
                   2 EXP 24` in
    let el1 = get `EL 1 (APPEND (hb:byte list) d) = EL 1 (APPEND hb d1)` in
    let el2 = get `EL 2 (APPEND (hb:byte list) d) = EL 2 (APPEND hb d1)` in
    let el3 = get `EL 3 (APPEND (hb:byte list) d) = EL 3 (APPEND hb d1)` in
    let room = get `4 + (val(iwc:int32) - (4 - val(iowc:int32))) <=
                    val(iosz:int32)` in
    let vb = REWRITE_RULE[DIMINDEX_32] (ISPEC `iosz:int32` VAL_BOUND) in
    let len4' = REWRITE_RULE[LENGTH_APPEND] len4 in
    let ulen = TAC_PROOF((asl,`LENGTH (APPEND (hb:byte list) d) =
                 4 + val(word_sub (iwc:int32)
                                  (word_sub (word 4:int32) (iowc:int32)))`),
      REWRITE_TAC[apeq] THEN REWRITE_TAC[LENGTH_APPEND] THEN
      MAP_EVERY MP_TAC [len4'; l2; va] THEN ARITH_TAC) in
    let nov = TAC_PROOF((asl,`4 + val(word_sub (iwc:int32)
                                 (word_sub (word 4:int32) (iowc:int32))) <
                              2 EXP 32`),
      REWRITE_TAC[va] THEN MAP_EVERY MP_TAC [room; vb] THEN ARITH_TAC) in
    let iff = MP (ISPECL [`APPEND (hb:byte list) d`;
                          `APPEND (hb:byte list) d1`; s2n_mp_t2b_av]
                         S2N_MP_T2B_COMPLETE_IFF)
                 (end_itlist CONJ [ulen; nov; bnd; el1; el2; el3]) in
    if S2N_MP_HAS asl cp then ASSUME_TAC (EQ_MP iff (s2n_mp_get asl cp))
    else ASSUME_TAC
           (EQ_MP (MP (SPECL [cp; s2n_mp_complete_eq_t2b] S2N_MP_NIFF) iff)
                  (s2n_mp_get asl (mk_neg cp))));;

(* ------------------------------------------------------------------------- *)
(* T2b with d2 = [] (the second copy has nothing to copy).                   *)
(* ------------------------------------------------------------------------- *)

(* the side goal of the copy of nothing: the bytes read are those of d2,     *)
(* which is empty (its length is val iwc - (4 - val iowc) = 0)               *)

let S2N_MP_T2B_SIDE0_TAC =
  SUBGOAL_THEN `LENGTH (d2:byte list) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `LENGTH (d2:byte list) =
                     val(iwc:int32) - (4 - val(iowc:int32))`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                               (iowc:int32))) =
                     val iwc - (4 - val iowc)`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `word_sub (iwc:int32) (word_sub (word 4:int32)
                                           (iowc:int32)) = word 0`
      then REWRITE_TAC[th; VAL_WORD_0] else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH (d2:byte list) = 0`
    then ASSUME_TAC(REWRITE_RULE[LENGTH_EQ_NIL] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `d2:byte list = []` then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_TRIVIAL; num_of_bytelist];;

let S2N_MP_CP_T2B2A' k =
  S2N_MP_CP_T2B2A k THENL [S2N_MP_T2B_SIDE0_TAC; ALL_TAC];;

let S2N_MP_SUBS_CPT2B2A =
  S2N_MP_SUBS_PH_T2B @ [layout "s2n_stuffer_copy", S2N_MP_CP_T2B2A'];;

(* after the copy of nothing: the cursors of the connection and the bytes    *)
(* copied, in the forms of the state after a copy of d2 (the case equation   *)
(* word_sub iwc (word_sub (word 4) iowc) = word 0 gives the zero forms of    *)
(* the callee's post)                                                        *)

let S2N_MP_T2B0_RESTATE_TAC =
  W(fun (asl,w) ->
    let s = s2n_mp_cur_s w in
    let at tm = vsubst [s,`s0:armstate`] tm in
    let get tm = s2n_mp_asm asl tm in
    let z = get `word_sub (iwc:int32) (word_sub (word 4:int32)
                                       (iowc:int32)) = word 0` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                            (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    let l0 = SYM(REWRITE_RULE[z; VAL_WORD_0] va) in
    let f1900 = get (at `read (memory :> bytes32 (word_add conn (word 1900)))
                              s0 = word_add (word 4:int32) (word 0)`) in
    let f1904 = get (at `read (memory :> bytes32 (word_add conn (word 1904)))
        s0 = (if val (word_add (word 4:int32) (word 0)) <= val (word 4:int32)
              then word 4 else word_add (word 4:int32) (word 0))`) in
    let f1736 = get (at `read (memory :> bytes32 (word_add conn (word 1736)))
        s0 = word_add (word_sub (word 4:int32) (iowc:int32)) (word 0)`) in
    let fb = get (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(word 4:int32))),0)) s0 =
                      num_of_bytelist (d2:byte list)`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900)))
        s0 = word_add (word 4:int32) (word_sub (iwc:int32)
                         (word_sub (word 4:int32) (iowc:int32)))`)
      ASSUME_TAC THENL
     [REWRITE_TAC[z] THEN ACCEPT_TAC f1900; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904)))
        s0 = (if val (word_add (word 4:int32) (word_sub (iwc:int32)
                         (word_sub (word 4:int32) (iowc:int32))))
                 <= val (word 4:int32)
              then word 4
              else word_add (word 4:int32) (word_sub iwc
                         (word_sub (word 4:int32) iowc)))`)
      ASSUME_TAC THENL
     [REWRITE_TAC[z] THEN ACCEPT_TAC f1904; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1736)))
        s0 = word_add (word_sub (word 4:int32) (iowc:int32))
                      (word_sub (iwc:int32) (word_sub (word 4:int32) iowc))`)
      ASSUME_TAC THENL
     [REWRITE_TAC[z] THEN ACCEPT_TAC f1736; ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes (word_add (iodata:int64)
                         (word(val(word 4:int32))),
                         val(iwc:int32) - (4 - val(iowc:int32)))) s0 =
                      num_of_bytelist (d2:byte list)`) ASSUME_TAC THENL
     [REWRITE_TAC[l0] THEN ACCEPT_TAC fb; ALL_TAC] THEN
    MAP_EVERY (fun th -> FIRST_X_ASSUM(fun x ->
        if concl x = concl th then ALL_TAC else NO_TAC))
      [f1900; f1904; f1736; fb]);;

(* the completeness test of the second copy of nothing: the message is       *)
(* complete iff its length is 0 (the registers hold 0 against the length)    *)

let s2n_mp_t2b0_eq =
  `word 0:int32 = word(tls_num [EL 1 (APPEND (hb:byte list) d1);
                               EL 2 (APPEND hb d1); EL 3 (APPEND hb d1)])`;;

(* the case of the test in the form of the code of the copy of nothing from  *)
(* the form after a copy of d2 (when the path decides it)                    *)

let S2N_MP_T2B0_ZFORM_TAC =
  W(fun (asl,w) ->
    let pos = s2n_mp_complete_eq_t2b in
    let neg = mk_neg pos in
    let get tm = s2n_mp_asm asl tm in
    let has tm = exists (fun (_,th) -> concl th = tm) asl in
    if not (has pos || has neg) then ALL_TAC else
    let z = get `word_sub (iwc:int32) (word_sub (word 4:int32)
                                       (iowc:int32)) = word 0` in
    let conv th = REWRITE_RULE[z; WORD_ADD_0; WORD_SUB_REFL] th in
    if has pos then ASSUME_TAC (conv (get pos))
    else ASSUME_TAC (conv (get neg)));;

(* the case in the form of the test after a copy of d2 from the case in the  *)
(* form of the copy of nothing (if the former is not an assumption yet); the *)
(* zero form is dropped (the equation would rewrite every word 0)            *)

let S2N_MP_T2B0_CMP_TAC (pos:bool) =
  let src = if pos then s2n_mp_t2b0_eq else mk_neg s2n_mp_t2b0_eq
  and tgt = if pos then s2n_mp_complete_eq_t2b
            else mk_neg s2n_mp_complete_eq_t2b in
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let z = get `word_sub (iwc:int32) (word_sub (word 4:int32)
                                       (iowc:int32)) = word 0` in
    let c = get src in
    (if exists (fun (_,th) -> concl th = tgt) asl then ALL_TAC else
     SUBGOAL_THEN tgt ASSUME_TAC THENL
      [REWRITE_TAC[z; WORD_ADD_0; WORD_SUB_REFL] THEN ACCEPT_TAC c;
       ALL_TAC]) THEN
    FIRST_X_ASSUM(fun th -> if concl th = src then ALL_TAC else NO_TAC));;

(* the case equation of the copy of nothing is dropped once the facts that   *)
(* it gave are in the forms of the other paths: it would rewrite the forms   *)
(* of the length of the second copy in the callee instances                  *)

let S2N_MP_T2B0_DROPZ_TAC =
  FIRST_X_ASSUM(fun th ->
    if concl th = `word_sub (iwc:int32) (word_sub (word 4:int32)
                                         (iowc:int32)) = word 0`
    then ALL_TAC else NO_TAC);;

(* the incomplete message after the copy of nothing: the length of d2 is 0,  *)
(* kept as an inequality (an equation would rewrite its other occurrences)   *)

let S2N_MP_T2B0_LE0_TAC =
  W(fun (asl,w) ->
    let get tm = s2n_mp_asm asl tm in
    let z = get `word_sub (iwc:int32) (word_sub (word 4:int32)
                                       (iowc:int32)) = word 0` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                            (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    SUBGOAL_THEN `val(iwc:int32) - (4 - val(iowc:int32)) <= 0` ASSUME_TAC THENL
     [MP_TAC va THEN REWRITE_TAC[z; VAL_WORD_0] THEN ARITH_TAC; ALL_TAC]);;

(* the facts about handshake.io at the end state se of the path INC2 after   *)
(* the copy of nothing: the cursors 4, 4 and the bytes hb ++ d1 = hb ++ d    *)

let S2N_MP_T2B_INC0_HIO_TAC se =
  let at = s2n_mp_at se in
  W(fun (asl,_) ->
    let get tm = s2n_mp_asm asl tm in
    let apeq = get `APPEND (hb:byte list) d = APPEND (APPEND hb d1) d2` in
    let len4 = get `LENGTH (APPEND (hb:byte list) d1) = 4` in
    let l2 = get `LENGTH (d2:byte list) =
                  val(iwc:int32) - (4 - val(iowc:int32))` in
    let le0 = get `val(iwc:int32) - (4 - val(iowc:int32)) <= 0` in
    let va = get `val(word_sub (iwc:int32) (word_sub (word 4:int32)
                                            (iowc:int32))) =
                  val iwc - (4 - val iowc)` in
    let d2nil = TAC_PROOF((asl,`d2:byte list = []`),
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN MP_TAC l2 THEN MP_TAC le0 THEN
      ARITH_TAC) in
    let uu = TAC_PROOF((asl,`APPEND (hb:byte list) d = APPEND hb d1`),
      REWRITE_TAC[apeq; d2nil; APPEND_NIL]) in
    let ulen = TAC_PROOF((asl,`LENGTH (APPEND (hb:byte list) d) = 4`),
      REWRITE_TAC[uu] THEN ACCEPT_TAC len4) in
    let z0 = TAC_PROOF((asl,`word_sub (iwc:int32) (word_sub (word 4:int32)
                                       (iowc:int32)) = word 0`),
      REWRITE_TAC[GSYM VAL_EQ_0; va] THEN MP_TAC le0 THEN ARITH_TAC) in
    let wc = get (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word_add (word 4:int32) (word_sub (iwc:int32)
                               (word_sub (word 4:int32) (iowc:int32)))`) in
    let hw = get (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
        (if val(word_add (word 4:int32) (word_sub (iwc:int32)
                      (word_sub (word 4:int32) (iowc:int32)))) <= 4
         then word 4
         else word_add (word 4:int32) (word_sub iwc
                      (word_sub (word 4:int32) iowc))):int32`) in
    let hq_f = get (at `read (memory :> bytelist (word_add (iodata:int64)
                  (word 0),LENGTH (APPEND (hb:byte list) d1))) s9 =
                  APPEND hb d1`) in
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1900))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[ulen] THEN MP_TAC wc THEN REWRITE_TAC[z0; WORD_ADD_0];
      ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytes32 (word_add conn (word 1904))) s9 =
                      word(LENGTH (APPEND (hb:byte list) d))`) ASSUME_TAC THENL
     [REWRITE_TAC[ulen] THEN MP_TAC hw THEN
      REWRITE_TAC[z0; WORD_ADD_0; S2N_MP_VAL_WORD4; LE_REFL; COND_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN (at `read (memory :> bytelist (iodata:int64,
                         LENGTH (APPEND (hb:byte list) d))) s9 = APPEND hb d`)
      ASSUME_TAC THENL
     [REWRITE_TAC[uu] THEN MP_TAC hq_f THEN REWRITE_TAC[WORD_ADD_0];
      ALL_TAC]);;

(* the incomplete message after the copy of nothing (the tail of the path    *)
(* as S2N_MP_T2B_INC_TAC of part50.ml/part52b.ml)                            *)

let S2N_MP_T2B_INC0_TAC =
  S2N_MP_T2B_INC_INCOMPLETE_TAC THEN S2N_MP_T2B_POS_TAC THEN
  S2N_MP_T2B_NORM4_TAC THEN
  S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [layout "s2n_record_wipe"] THEN
  S2N_MP_UNHIDE_TAC THEN S2N_MP_RW_FACTS_TAC THEN S2N_MP_HIDE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_T1A') [] THEN
  S2N_MP_UNHIDE_TAC THEN
  S2N_MP_EXIT_TAC S2N_MP_T2B_INC0_HIO_TAC;;

(* ------------------------------------------------------------------------- *)
(* The complete message after the second copy: the facts of the state at the *)
(* offset 428 in the forms of the other paths (part62.ml), the bytes hh =    *)
(* hb ++ d1 that start the message, the conditions of the path on HD (hb ++  *)
(* d) as conditions on HD hh, the HelloRequest (its leaf) and m6.            *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_COMPLETE_TAC (m6:tactic) : tactic = fun g ->
  (S2N_MP_T2B_M6_FACTS_TAC THEN S2N_MP_T2B_M6_FACTS2_TAC THEN
   S2N_MP_T2B_M6_FACTS3_TAC THEN S2N_MP_T2B_DROP_TAC THEN
   S2N_MP_HD_BRIDGE_TAC THEN
   S2N_MP_BRANCH (mk_eq(s2n_mp_hd_hh (),`word 0:byte`))
     S2N_MP_T2B_HRQ_LEAF m6) g;;

(* the lookups of the entry of the table (the tail of the prefix of M6)      *)

let S2N_MP_T2B_M6_TAIL_TAC =
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN0 THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_ZX_BYTE_EQ0] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430228] THEN
  S2N_MP_T13_FACT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430244] THEN
  S2N_MP_T13_FLD_TAC THEN S2N_MP_T13_RT_TAC THEN S2N_MP_RUN0;;

(* Copies of S2N_MP_CONTRA_TAC, S2N_MP_NPASS_CONTRA_TAC and                  *)
(* S2N_MP_ENTRYP_TAC of part66b.ml with the negation eliminated before MP    *)
(* (MP on ~p fails with Failure "dest_binary", and FIRST hides it).          *)

let S2N_MP_T2B_CONTRA_TAC : tactic = fun (asl,w) ->
  let ths = map snd asl @ !s2n_mp_stash in
  let sym th = if is_eq (concl th) then [th; SYM th] else [th] in
  let all = List.concat (map sym ths) in
  let negs = filter (fun th -> is_neg (concl th)) all in
  let pair = tryfind (fun nth ->
      let p = dest_neg (concl nth) in
      (nth, find (fun th -> concl th = p) all)) negs in
  CONTR_TAC (MP (NOT_ELIM (fst pair)) (snd pair)) (asl,w);;

let S2N_MP_T2B_EXCLUDED_TAC =
  FIRST [S2N_MP_T2B_CONTRA_TAC; S2N_MP_WORDS_CONTRA_TAC];;

let S2N_MP_T2B_NPASS_CONTRA_TAC =
  S2N_MP_HD_BRIDGE_TAC THEN
  W(fun (asl,w) ->
    let has_writer c =
      can (find_term (fun t -> try fst(dest_const t) =
                  "tls13_sm_writer_gcc13_O2" with Failure _ -> false)) c in
    let nth = find (fun th -> let c = concl th in
        is_neg c && is_conj (dest_neg c) && has_writer c)
        (map snd asl @ !s2n_mp_stash) in
    let cj = dest_neg (concl nth) in
    SUBGOAL_THEN cj (fun th -> CONTR_TAC (MP (NOT_ELIM nth) th)) THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_MP_STASH_ACCEPT_TAC]);;

(* h i is the chain of the handler i (0: the ClientHello, 1: the Finished of *)
(* the client) after S2N_MP_DISPATCH_TAC (S2N_MP_HANDLER3_REST_TAC of        *)
(* part64c.ml). The dispatch comes first: the facts word k = HD hh that the  *)
(* contradiction of an excluded entry needs exist only after it.             *)

let S2N_MP_T2B_ENTRYP_GEN (h:int -> tactic) =
  S2N_MP_ENTRY_TAC THENL
   [S2N_MP_HD_BRIDGE_TAC THEN S2N_MP_DISPATCH_TAC THEN
    FIRST [S2N_MP_T2B_EXCLUDED_TAC; h 0];
    S2N_MP_HD_BRIDGE_TAC THEN S2N_MP_DISPATCH_TAC THEN
    FIRST [S2N_MP_T2B_EXCLUDED_TAC; h 1]];;

(* m6 of TLS 1.3 for T2b: the checks of the entry of the table against the   *)
(* message (the failure leaves, or the contradiction of the path), then the  *)
(* handlers (the dispatch of the entry)                                      *)

let S2N_MP_T2B_M6P_GEN (h:int -> tactic) : tactic = fun g ->
  (S2N_MP_T2B_M6_TAIL_TAC THEN
   S2N_MP_HD_BRIDGE_TAC THEN
   S2N_MP_M6AP_GEN (FIRST [S2N_MP_T2B_EXCLUDED_TAC; S2N_MP_T2B_M6_LEAF2])
                   (FIRST [S2N_MP_T2B_NPASS_CONTRA_TAC;
                           S2N_MP_T2B_ENTRYP_GEN h])) g;;

let S2N_MP_T2B_M6P_TREE = S2N_MP_T2B_M6P_GEN S2N_MP_HANDLER3_REST_TAC;;

(* ------------------------------------------------------------------------- *)
(* The copy of the bytes of `in` that are left (d2) and the completeness     *)
(* test, with the paths of d2 empty and not empty.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_NZ_TREE (m6:tactic) : tactic = fun g ->
  (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPT2B2B) [] THEN
   S2N_MP_T2B_BRIDGE_TAC THEN
   S2N_MP_BRANCH s2n_mp_complete_eq_t2b
    (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
     S2N_MP_T2B_COMPLETE_TAC m6)
    (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
     S2N_MP_T2B_INC_TAC)) g;;

let S2N_MP_T2B_ZERO_TREE (m6:tactic) : tactic = fun g ->
  (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPT2B2A) [] THEN
   S2N_MP_T2B0_RESTATE_TAC THEN
   S2N_MP_T2B_BRIDGE_TAC THEN S2N_MP_T2B0_ZFORM_TAC THEN
   S2N_MP_BRANCH s2n_mp_t2b0_eq
    (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
     S2N_MP_T2B0_CMP_TAC true THEN S2N_MP_T2B0_DROPZ_TAC THEN
     S2N_MP_T2B_COMPLETE_TAC m6)
    (S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
     S2N_MP_T2B0_CMP_TAC false THEN S2N_MP_T2B0_LE0_TAC THEN
     S2N_MP_T2B0_DROPZ_TAC THEN S2N_MP_T2B_INC0_TAC)) g;;

(* ------------------------------------------------------------------------- *)
(* The T2b slot: from the entry of T2b (4 - iowc <= iwc, offset 244) through *)
(* the copy of the bytes that the header lacks, the parse of the header, the *)
(* room, and the second copy; m6 is the tactic of the complete message that  *)
(* is not a HelloRequest. s2n_mp_hh is APPEND hb d1 inside the tree and hb   *)
(* when it returns.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_T2B_PREFIX_TAC =
  S2N_MP_HIO_APART2_TAC THEN S2N_MP_T2B_SPLIT_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPT2B)
                 [layout "s2n_stuffer_copy"] THEN
  S2N_MP_T2B_CPFACTS_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_CPT2B) [430012] THEN
  S2N_MP_T2B_POST1_TAC THEN S2N_MP_T2B_HDR_TAC THEN S2N_MP_T2B_PHPRE_TAC THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_T2B) [] THEN
  S2N_MP_T2B_ROOM_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_MP_HI_CONST 65536] THEN
  S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS_PH_T2B)
                 [layout "s2n_stuffer_copy"] THEN
  S2N_MP_T2B_NUM_TAC THEN S2N_MP_T2B_CASE_TAC THEN S2N_MP_T2B_CPFACTS2_TAC THEN
  S2N_MP_T2B_POS_TAC;;

let S2N_MP_T2BP_GEN (m6:tactic) : tactic = fun g ->
  let reset() = s2n_mp_hh := `hb:byte list` in
  let res =
    (try
       ((fun g -> s2n_mp_hh := `APPEND (hb:byte list) d1`; ALL_TAC g) THEN
        S2N_MP_T2B_PREFIX_TAC THEN
        S2N_MP_BRANCH `word_sub (iwc:int32) (word_sub (word 4:int32)
                                             (iowc:int32)) = word 0`
          (S2N_MP_T2B_ZERO_TREE m6) (S2N_MP_T2B_NZ_TREE m6)) g
     with e -> (reset(); raise e)) in
  reset(); res;;

let S2N_MP_T2BP_TREE = S2N_MP_T2BP_GEN S2N_MP_T2B_M6P_TREE;;

(* ------------------------------------------------------------------------- *)
(* T2b: the ClientHello at the first position of TLS 1.2 when the header of  *)
(* the message is completed by the first d1 bytes of `in` (hh = hb ++ d1,    *)
(* the facts of the message are about hh, the exits about hb ++ d). The slot *)
(* m6 of S2N_MP_T2BP_GEN m6 (part68.ml) is S2N_MP_T2B_M6P12_TREE.            *)
(* ------------------------------------------------------------------------- *)

(* the path of the handler in T2b, as S2N_MP_HANDLER12_TAC with the steps    *)
(* hidden, the preparation of T2b and the success exit of T2b                *)

let S2N_MP_T2B_HANDLER12_TAC =
  S2N_MP_HID2 (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS) [430320]) THEN
  S2N_MP_T12_HFACT_TAC THEN
  S2N_MP_HID2 (S2N_MP_RUN_TAC (S2N_MP_EXEC,S2N_MP_SUBS)
                 [layout "s2n_establish_session"]) THEN
  S2N_MP_ENTRY12_TAC THEN
  S2N_MP_HPREP2_TAC THEN
  W(fun (asl,w) ->
    let k = s2n_mp_snum(s2n_mp_cur_s w) + 1 in
    S2N_MP_HCALL_RUN12 k THENL
     [W(fun (asl,w) -> S2N_MP_UFAIL_LEAF (s2n_mp_cur_s w) 584);
      S2N_MP_POST_HANDLER3_TAC]);;

(* the m6 slot of T2b for TLS 1.2: the message is complete, not a           *)
(* HelloRequest, at offset 428, with the facts of S2N_MP_T2B_M6_FACTS_TAC    *)
(* done and s2n_mp_hh = APPEND hb d1 (the contract of S2N_MP_T2BP_GEN m6)    *)

let S2N_MP_T2B_M6P12_TREE : tactic = fun g ->
  (S2N_MP_M6_TAIL12_TAC THEN
   S2N_MP_M6P12_GEN S2N_MP_T2B_HANDLER12_TAC S2N_MP_T2B_M6_LEAF2) g;;

(* the tree of T2b of TLS 1.2: the slot of the unified tree of the paths *)

let S2N_MP_T2BP12_TREE = S2N_MP_T2BP_GEN S2N_MP_T2B_M6P12_TREE;;
