(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FAILED AND BLOCKED OUTCOMES OF THE CALL OF s2n_read_full_record IN    *)
(* THE SPECIAL CASES OF THE READ DRIVER: the lemmas.                         *)
(*                                                                           *)
(*  - the model of the allocator at the call: the pointers of the live       *)
(*    blocks are distinct (S2N_RRS_MODEL_UNIQ, S2N_RRS_MODEL_PW), so are the *)
(*    three carved blocks (S2N_RRS_DISTINCT), and the live blocks of the     *)
(*    heap before the call are live in the heap after it when the carved     *)
(*    ones are and the carved live blocks of the heaps are related           *)
(*    (S2N_RRS_LIVE_MONO);                                                   *)
(*  - the conversions of the facts that the callee keeps (bytes64, bytelist *)
(*    forms) to the bytes forms of the blindness lemma (S2N_RRS_B64_KEEP,    *)
(*    S2N_RRS_LIST_KEEP), and the bits of the version of the first record    *)
(*    (S2N_RRS_BITS);                                                        *)
(*  - S2N_RRS_KBF: the parts Kn, Ka and Kr of the head invariant hold at the *)
(*    state after the call, for a ghost state and a heap that differ from    *)
(*    those at the entry as the outcomes that fail or block allow, from the  *)
(*    facts that the callee keeps (the blindness lemma S2N_RIO_KBLIND_F of   *)
(*    s2n_rio_kblind_spec.ml and the blindness premise S2N_RRS_BLIND_F of    *)
(*    s2n_rrs_blind_lemmas.ml).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_blind_lemmas.ml";;

(* the live blocks of the heap before are live after, when the carved ones   *)
(* are and the carved live blocks of the heaps are related                   *)

let rrs_rd_has_const name t =
  can (find_term (fun u -> is_const u && fst(dest_const u) = name)) t;;

let rrs_rd_neq_tac (v:term) (n:int) : tactic =
  SUBGOAL_THEN (mk_neg(mk_eq(`b1:int64`,v))) ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`b1:int64`; `b2:num`; v; mk_small_numeral n] o
      check (fun th ->
        is_forall(concl th) &&
        not (rrs_rd_has_const "s2n_hsee_carves_live" (concl th)) &&
        is_imp (snd (strip_forall (concl th))))) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC];;

let S2N_RRS_LIVE_MONO = prove
 (`!(conn:int64) (cfgp:int64) (p:int64) (live:H->(int64#num)list) (h:H) (h1:H).
     PAIRWISE (\(x:int64,m:num) (y:int64,n:num). ~(x = y)) (live h) /\
     MEM (conn,4280) (live h) /\ MEM (cfgp,552) (live h) /\
     MEM (p,952) (live h) /\
     (!x. MEM x (s2n_hsee_carves_live live
                   [conn,4280; cfgp,552; p,952] h)
          ==> MEM x (s2n_hsee_carves_live live
                       [conn,4280; cfgp,552; p,952] h1)) /\
     ALL (\x. MEM x (live h1)) [conn,4280; cfgp,552; p,952]
     ==> !b. MEM b (live h) ==> MEM b (live h1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b1:int64`; `b2:num`] THEN DISCH_TAC THEN
  MP_TAC(SPEC `(live:H->(int64#num)list) (h:H)` S2N_RRS_PAIRWISE_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  ASM_CASES_TAC
   `MEM (b1:int64,b2:num) [conn:int64,4280; cfgp:int64,552; p:int64,952]` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
       concl th = `MEM (b1:int64,b2:num)
                     [conn:int64,4280; cfgp:int64,552; p:int64,952]`)) THEN
    REWRITE_TAC[MEM; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b1:int64,b2:num)` o check (fun th ->
     is_forall(concl th) &&
     rrs_rd_has_const "s2n_hsee_carves_live" (concl th))) THEN
  REWRITE_TAC[S2N_HSEE_CARVES_LIVE; MAP; FST; MEM] THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) then
    ASSUME_TAC (REWRITE_RULE[MEM; PAIR_EQ] th) else NO_TAC) THEN
  rrs_rd_neq_tac `conn:int64` 4280 THEN
  rrs_rd_neq_tac `cfgp:int64` 552 THEN
  rrs_rd_neq_tac `p:int64` 952 THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the pointers of the three carved blocks are distinct *)

let S2N_RRS_DISTINCT = prove
 (`!(conn:int64) (cfgp:int64) (p:int64) (l:(int64#num)list).
     (!x m y n. MEM (x,m) l /\ MEM (y,n) l /\ x = y ==> m = n) /\
     MEM (conn,4280) l /\ MEM (cfgp,552) l /\ MEM (p,952) l
     ==> PAIRWISE (\x y. ~(x = y))
           (MAP FST [conn:int64,4280; cfgp:int64,552; p:int64,952])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN
  ASM_MESON_TAC[ARITH_RULE `~(4280 = 552)`; ARITH_RULE `~(4280 = 952)`;
                ARITH_RULE `~(552 = 952)`]);;

(* the model of the allocator: the pointers of the live blocks are distinct *)

let S2N_RRS_MODEL_UNIQ = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\ heap_repr h s
     ==> !x m y n. MEM (x,m) (live h) /\ MEM (y,n) (live h) /\ x = y
                   ==> m = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "PAIRWISE"))
          (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP S2N_RRS_PAIRWISE_UNIQ));;

(* the model of the allocator: the pointers of the live blocks are distinct *)

let S2N_RRS_MODEL_PW = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    alloc free (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\ heap_repr h s
     ==> PAIRWISE (\(x:int64,m:num) (y:int64,n:num). ~(x = y)) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "PAIRWISE"))
          (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

(* a sublist keeps a property of all *)

let S2N_RRS_ALL_FILTER = prove
 (`!(P:A->bool) (Q:A->bool) l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* the facts that the callee keeps, in other forms *)

let S2N_RRS_BYTES_BOUND = prove
 (`!(a:int64) n (s:armstate).
     read (memory :> bytes(a,n)) s < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_RRS_B64_KEEP = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s
     ==> read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RRS_B64] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`a:int64`; `8`; `s:armstate`] S2N_RRS_BYTES_BOUND) THEN
  MP_TAC(SPECL [`a:int64`; `8`; `s':armstate`] S2N_RRS_BYTES_BOUND) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun a0 ->
    if is_eq(concl a0) then MP_TAC a0 THEN ASM_SIMP_TAC[MOD_LT]
    else failwith "no"));;

let S2N_RRS_LIST_KEEP = prove
 (`!(a:int64) n (s:armstate) (s':armstate).
     read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s
     ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:int64`; `read (memory :> bytelist(a:int64,n)) (s:armstate)`;
                `n:num`; `s':armstate`] READ_BYTELIST_EQ_BYTES) THEN
  MP_TAC(SPECL [`a:int64`; `read (memory :> bytelist(a:int64,n)) (s:armstate)`;
                `n:num`; `s:armstate`] READ_BYTELIST_EQ_BYTES) THEN
  REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

(* the byte after the first byte of the version of the record, the bits that *)
(* the read keeps (s2n_rio_bits), from the two bytes of the version being    *)
(* kept                                                                      *)

let S2N_RRS_BITS = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     read (memory :> bytes (word_add conn (word 3585),2)) s' =
     read (memory :> bytes (word_add conn (word 3585),2)) s
     ==> s2n_rio_bits conn s s'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rio_bits] THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add conn (word (3585 + 1)))) s' =
    read (memory :> bytes8 (word_add conn (word (3585 + 1)))) s`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RRS_SUB_BYTES THEN
    EXISTS_TAC `word_add conn (word 3585):int64` THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_RRS_CONT_OFF THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parts Kn, Ka and Kr of the head invariant at the state after the      *)
(* call: the statement is that of S2N_RIO_KBLIND_F (the hypotheses of the    *)
(* driver, the heap, the ghosts that differ only in what the lemma allows,   *)
(* the part K, s2n_int_heap and s2n_int_bufs at the state before) with the   *)
(* hypotheses of the blindness premise S2N_RRS_BLIND_F (the carved blocks,   *)
(* the frame of the callee, the bytes that it keeps) instead of its          *)
(* conclusion, and the bits that the read keeps; the pairwise distinct       *)
(* pointers of the live blocks come from the model of the allocator.         *)
(* ------------------------------------------------------------------------- *)

let rrs_kbf_vars0,rrs_kbf_body0 = strip_forall S2N_RIO_KBLIND_F_STMT;;
let rrs_kbf_hy,rrs_kbf_r = dest_imp rrs_kbf_body0;;
let rrs_kbf_ante,rrs_kbf_c = dest_imp rrs_kbf_r;;
(* the items of the antecedent of the blindness premise: the spine of the    *)
(* conjunction (an item may be a conjunction itself, the bound of cbw)       *)

let rec rrs_kbf_spine t =
  if is_conj t then let (l,r) = dest_conj t in l :: rrs_kbf_spine r
  else [t];;

let rrs_kbf_bfh =
  rrs_kbf_spine (fst (dest_imp (snd (strip_forall S2N_RRS_BLIND_F_STMT))));;
let rrs_kbf_j = el 0 (snd (strip_comb rrs_kbf_c));;
let rrs_kbf_sv,rrs_kbf_jb = dest_abs rrs_kbf_j;;
let rrs_kbf_bits,rrs_kbf_concl = dest_imp rrs_kbf_jb;;

(* the frame of the callee with the lists of regions explicit *)

let rrs_kbf_frame_eq = REWRITE_CONV[MAP] (el 11 rrs_kbf_bfh);;
let rrs_kbf_frame = rhs(concl rrs_kbf_frame_eq);;

let S2N_RRS_KBF_STMT =
  list_mk_forall(rrs_kbf_vars0 @ [`cfgp:int64`; `p:int64`; `seqp:int64`;
                                  `mac:int64`; rrs_kbf_sv],
    mk_imp(list_mk_conj
      ([rrs_kbf_hy] @ conjuncts rrs_kbf_ante @
       map (fun i -> el i rrs_kbf_bfh) [4;5;6;7;8;9] @ [rrs_kbf_frame] @
       map (fun i -> el i rrs_kbf_bfh) [12;13] @
       [rrs_kbf_bits]),
     rrs_kbf_concl));;

let () = if frees S2N_RRS_KBF_STMT <> [] then
  failwith "S2N_RRS_KBF_STMT has frees";;

let rec rrs_kbf_flatc th =
  if is_conj(concl th) then
    rrs_kbf_flatc(CONJUNCT1 th) @ rrs_kbf_flatc(CONJUNCT2 th)
  else [th];;

let rrs_kbf_get (cs:thm list) (t:term) : thm =
  try find (fun th -> concl th = t) cs
  with Failure _ -> failwith ("rrs_kbf_get: " ^ string_of_term t);;

let S2N_RRS_KBF = prove(S2N_RRS_KBF_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrs_kbf_flatc (CONJUNCT2 th) in
    let get = rrs_kbf_get cs in
    let envf = rrs_kbf_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let hyl = rrs_kbf_flatc hy in
    let cbw_le =
      CONJ (find (fun th -> concl th = `256 <= cbw`) hyl)
           (find (fun th -> concl th = `cbw <= 120000`) hyl) in
    let hrepr = get (el 0 (conjuncts rrs_kbf_ante)) in
    let pw = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                        `heap_repr:H->armstate->bool`;
                        `live:H->(int64#num)list`;
                        `alloc:H->num->int64#H`; `free:H->int64->H`;
                        `h:H`; `s:armstate`] S2N_RRS_MODEL_PW)
                (CONJ (el 3 envf) hrepr) in
    let bfh = [el 0 envf; el 1 envf; el 2 envf; cbw_le] @
              map (fun i -> get (el i rrs_kbf_bfh)) [4;5;6;7;8;9] @
              [pw; EQ_MP (SYM rrs_kbf_frame_eq) (get rrs_kbf_frame)] @
              map (fun i -> get (el i rrs_kbf_bfh)) [12;13] in
    let bf = MP (SPEC_ALL S2N_RRS_BLIND_F) (end_itlist CONJ bfh) in
    let kb = MP (MP (SPEC_ALL S2N_RIO_KBLIND_F) hy)
                (end_itlist CONJ (map get (conjuncts rrs_kbf_ante))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb) in
    let j = MP (SPEC rrs_kbf_sv kb') bf in
    ACCEPT_TAC (MP j (get rrs_kbf_bits))));;

(* ------------------------------------------------------------------------- *)
(* The same from the agreement premise itself (the conclusion of             *)
(* S2N_RRS_BLIND_F: the bytes outside the written regions, except the free   *)
(* bytes of the allocator, are those of the state before), for the callees   *)
(* with another frame.                                                       *)
(* ------------------------------------------------------------------------- *)

let rrs_agr_tm = snd(dest_imp(snd(strip_forall S2N_RRS_BLIND_F_STMT)));;

let S2N_RRS_KBF_AGR_STMT =
  list_mk_forall(rrs_kbf_vars0 @ [rrs_kbf_sv],
    mk_imp(list_mk_conj
      ([rrs_kbf_hy] @ conjuncts rrs_kbf_ante @ [rrs_agr_tm; rrs_kbf_bits]),
     rrs_kbf_concl));;

let () = if frees S2N_RRS_KBF_AGR_STMT <> [] then
  failwith "S2N_RRS_KBF_AGR_STMT has frees";;

let S2N_RRS_KBF_AGR = prove(S2N_RRS_KBF_AGR_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrs_kbf_flatc (CONJUNCT2 th) in
    let get = rrs_kbf_get cs in
    let kb = MP (MP (SPEC_ALL S2N_RIO_KBLIND_F) hy)
                (end_itlist CONJ (map get (conjuncts rrs_kbf_ante))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb) in
    let j = MP (SPEC rrs_kbf_sv kb') (get rrs_agr_tm) in
    ACCEPT_TAC (MP j (get rrs_kbf_bits))));;
