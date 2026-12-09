(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RT20_KBLIND of s2n_rio_t20_spec.ml: the part of   *)
(* the invariant K that does not read the message number (s2n_rt20_K) holds  *)
(* at every state that agrees with the state before the change_cipher_spec   *)
(* tail outside the regions that it writes (s2n_rt20_wl) and has the bits of *)
(* the flags bytes of the stuffers whose blobs the connection owns and of    *)
(* handshake.io (s2n_rt20_bits). The argument is that of the blindness       *)
(* lemmas of the read (s2n_rio_kblind_proof.ml) and of the alert call        *)
(* (s2n_rio_t21_kblind_proof.ml): the written regions are apart from the     *)
(* zone (S2N_RKU_ZF_T20, in the zone of s2n_rio_kzone_t20.ml, which has the  *)
(* pieces of the connection that the tail does not write and the live        *)
(* blocks other than those of the connection, of buffer_in and of            *)
(* handshake.io), the zone is where the parts of K read (the classification  *)
(* lemmas), so the two states agree on the read set of every part, and the   *)
(* agreement lemma of the part gives its transfer. The stuffer part of the   *)
(* head invariant that the statement has (s2n_int_bufs, s2n_int_shape,       *)
(* s2n_int_blobs) fixes the region of `in` that is read through a pointer    *)
(* (a view inside the block of buffer_in), and the part s2n_int_hio the      *)
(* block of handshake.io (empty or a live block that is not the connection). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_t20.ml";;

(* the fields that s2n_rt20_fnm reads are those of s2n_srv_fields_in (the    *)
(* conjuncts about the message number left out)                              *)
let S2N_RKU_FNM_OF_FIELDS = prove
 (`!(conn:int64) tr (s:armstate).
     s2n_srv_fields_in conn tr s ==> s2n_rt20_fnm conn tr s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_rt20_fnm; LET_DEF; LET_END_DEF] THEN
  MESON_TAC[]);;

(* the facts that a part of the proof looks for in the assumptions *)
let rku_pf_find (name:string) (asl:(string*thm)list) : thm =
  snd (find (fun (_,th) -> negw_has_head name th) asl);;

let rku_pf_term (asl:(string*thm)list) (t:term) : thm =
  snd (find (fun (_,th) -> aconv (concl th) t) asl);;

(* a name for the value of a term, without rewriting the assumptions *)
let rku_pf_name_tac (t:term) (v:term) : tactic =
  SUBGOAL_THEN (mk_exists(v, mk_eq(t,v))) (X_CHOOSE_THEN v ASSUME_TAC) THENL
   [EXISTS_TAC t THEN REFL_TAC; ALL_TAC];;

let rku_pf_dt = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
        (s:armstate)";;
let rku_pf_sz = parse_term
  "val(read (memory :> bytes32 (word_add (conn:int64) (word 1680)))
        (s:armstate))";;
let rku_pf_ht = parse_term
  "read (memory :> bytes64 (word_add (conn:int64) (word 1872)))
        (s:armstate)";;
let rku_pf_hn = parse_term
  "val(read (memory :> bytes32 (word_add (conn:int64) (word 1880)))
        (s:armstate))";;
let rku_pf_msg = parse_term
  "tls_ev_msgs (APPEND (tls_g_tr (gk:tls_ghost)) (tls_g_fl gk))";;

(* the written regions of the statement *)
let rku_pf_wl = parse_term
  "s2n_rt20_wl (conn:int64) (stackpointer:int64) (sk:num) (tlsb:int64)
     (eloc:int64)
     (read (memory :> bytes64 (word_add conn (word 1872))) (s:armstate))
     (read (memory :> bytes32 (word_add conn (word 1880))) s)
     (read (memory :> bytes64 (word_add conn (word 1712))) s)
     (read (memory :> bytes32 (word_add conn (word 1744))) s)";;

let rku_pf_agr =
  mk_comb(mk_comb(mk_comb(`s2n_negw_agree`,rku_pf_wl),`s:armstate`),
          `s':armstate`);;

(* the parts of K as assumptions, the heap part of the invariant, the        *)
(* facts of the environment, the blocks of buffer_in and of handshake.io     *)
(* and the package of facts (for the zone without the two blocks)            *)
let rku_pf_prep : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head "s2n_mp_K" th
    then MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_mp_K] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_fields_in" th
    then ASSUME_TAC(MATCH_MP S2N_RKU_FNM_OF_FIELDS th) else NO_TAC) THEN
  rku_pf_name_tac rku_pf_dt `hd:int64` THEN
  rku_pf_name_tac rku_pf_sz `hs:num` THEN
  rku_pf_name_tac rku_pf_ht `hq:int64` THEN
  rku_pf_name_tac rku_pf_hn `hn:num` THEN
  SUBGOAL_THEN `s2n_int_heap pc cfg (conn:int64)
    (live:H->(int64#num)list) (h:H) (tls_ev_msgs (APPEND (tls_g_tr
    (gk:tls_ghost)) (tls_g_fl gk))) (s:armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_MP_INT_HEAP_SPLIT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then ASSUME_TAC(MATCH_MP S2N_RKU_HEAP_CONN th) else NO_TAC) THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKU_ENV_FACTS2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; rku_pf_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`;
                `hd:int64`; `hs:num`] S2N_RKU_BB_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `tls_ev_msgs (tls_g_tr (gk:tls_ghost))`; `s:armstate`;
                `hq:int64`; `hn:num`] S2N_RKU_HIO_BB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; rku_pf_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `hq:int64`; `hn:num`; `s:armstate`] S2N_RKU_PKG_OF2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the stuffer fact that fixes the region of `in` that is read through a    *)
(* pointer: `in` is empty or a view inside the block of buffer_in           *)
let rku_pf_in_stmt = `(read (memory :> bytes64 (word_add (conn:int64)
      (word 1712))) (s:armstate) = word 0 /\
   val(read (memory :> bytes32 (word_add conn (word 1744))) s) = 0 \/
   read (memory :> bytes64 (word_add conn (word 1712))) s =
     word_add (hd:int64) (word 5) /\
   val(read (memory :> bytes32 (word_add conn (word 1744))) s) + 5 <=
   (hs:num))`;;

let rku_pf_facts : tactic = fun (asl,w) ->
  let shape_th = rku_pf_find "s2n_int_shape" asl in
  let bufs_th = rku_pf_find "s2n_int_bufs" asl in
  let shf = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF;
                            S2N_WORD_ADD_NEST] shape_th)) in
  let bfs = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF;
                            LET_END_DEF; S2N_WORD_ADD_NEST] bufs_th)) in
  let in_hwm_le = el 10 bfs and in_view = el 24 bfs and in_null = el 6 shf in
  let hd_eq = rku_pf_term asl `read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate) = hd` in
  let hs_eq = rku_pf_term asl `val(read (memory :> bytes32 (word_add
    (conn:int64) (word 1680))) (s:armstate)) = hs` in
  (SUBGOAL_THEN rku_pf_in_stmt ASSUME_TAC THENL
    [MAP_EVERY MP_TAC [in_hwm_le; in_view; in_null; hd_eq; hs_eq] THEN
     REWRITE_TAC[] THEN
     CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
     REPEAT DISCH_TAC THEN
     FIRST_X_ASSUM(fun th ->
       if is_disj(concl th) then DISJ_CASES_TAC th else NO_TAC) THENL
      [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
       SUBGOAL_THEN `read (memory :> bytes32 (word_add (conn:int64)
         (word 1720))) (s:armstate) = word 0` ASSUME_TAC THENL
        [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       UNDISCH_TAC `val (read (memory :> bytes32 (word_add (conn:int64)
         (word 1744))) (s:armstate)) <= val (read (memory :> bytes32
         (word_add conn (word 1720))) s)` THEN
       ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
       DISJ2_TAC THEN CONJ_TAC THENL
        [FIRST_X_ASSUM(fun th ->
           if is_conj(concl th)
           then ACCEPT_TAC(REWRITE_RULE[ASSUME `read (memory :> bytes64
             (word_add (conn:int64) (word 1672))) (s:armstate) = hd`]
             (CONJUNCT1 th))
           else NO_TAC);
         FIRST_X_ASSUM(fun th ->
           if is_conj(concl th) then MP_TAC(CONJUNCT2 th) else NO_TAC) THEN
         UNDISCH_TAC `val (read (memory :> bytes32 (word_add (conn:int64)
           (word 1744))) (s:armstate)) <= val (read (memory :> bytes32
           (word_add conn (word 1720))) s)` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC]];
     ALL_TAC]) (asl,w);;

(* the parts of K at s': the ties, the heap part and the others *)
let rku_pf_pkg_facts : tactic =
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKU_PKG_FACTS o
    check (fun th -> rku_head_is "s2n_rku_pkg" (concl th))) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKU_PKG_FACTS o
    check (fun th -> rku_head_is "s2n_rku_pkgc" (concl th)));;

let rku_pf_part_tac : tactic = fun (asl,w) ->
  let name = (try fst(dest_const(fst(strip_comb w))) with Failure _ -> "") in
  (match name with
     "=" -> S2N_XFER_TAC S2N_RKU_XF_TIE
   | "s2n_mp_heap_k" -> S2N_XFER_TAC S2N_RKU_HEAPK_XF
   | _ -> S2N_RKU_XFER_ANY_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* S2N_RT20_KBLIND.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RT20_KBLIND_PROVED = prove(S2N_RT20_KBLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  rku_pf_prep THEN rku_pf_facts THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
    `conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `regions:(int64#num)list`; `hd:int64`; `hs:num`; `hq:int64`; `hn:num`;
    `stackpointer:int64`; `sk:num`; `tlsb:int64`; `eloc:int64`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1872)))
       (s:armstate)`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1880)))
       (s:armstate)`;
    `read (memory :> bytes64 (word_add (conn:int64) (word 1712)))
       (s:armstate)`;
    `read (memory :> bytes32 (word_add (conn:int64) (word 1744)))
       (s:armstate)`] S2N_RKU_ZF_T20) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN rku_pf_agr ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS o
    REWRITE_RULE[s2n_rt20_bits; s2n_mp_bits]) THEN
  REWRITE_TAC[s2n_rt20_K] THEN rku_pf_pkg_facts THEN REPEAT CONJ_TAC THEN
  rku_pf_part_tac);;
