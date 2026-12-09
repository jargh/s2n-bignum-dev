(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RIO_KBLIND_X of s2n_rio_kblind_x_spec.ml: the     *)
(* parts of the invariant of the call of s2n_read_full_record in             *)
(* s2n_handshake_read_io that read the heap (the stored ClientHello, the     *)
(* heap part s2n_mp_heap_k with the blocks that the connection owns, and the *)
(* bytes of handshake.io) hold at every state that agrees with the state     *)
(* before the call outside the regions that the call writes, except on the   *)
(* free bytes of the allocator, in which the blocks of buffer_in and of the  *)
(* stuffer `in` are as the callee leaves them, for every outcome of the      *)
(* call. The proof is that of S2N_RIO_KBLIND_N (s2n_rio_kblind_n_proof.ml)   *)
(* in the zone of s2n_rio_kzone_n.ml: the facts of the environment and the   *)
(* zone are built by its tactics, and the three parts are transferred by    *)
(* the lemmas of s2n_rio_kzone_x.ml (the agreement of the stored hello on    *)
(* the 833 bytes of its view, the heap part with the owned blocks replaced   *)
(* for buffer_in and `in`, handshake.io with its cursors).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_x_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_n_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_x.ml";;

(* ------------------------------------------------------------------------- *)
(* The parts of K that the lemma needs as assumptions: those of the part Kx  *)
(* that it is about (the stored ClientHello and the heap part) and the parts *)
(* of Kn, Ka and Kr that give the facts of the environment.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_k_split_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head "s2n_mp_K" th
    then MAP_EVERY ASSUME_TAC
      (filter (fun c -> not (negw_has_head "s2n_rio_misc_wb" c) &&
                        not (negw_has_head "=" c))
        (CONJUNCTS (REWRITE_RULE[S2N_RIO_K_SPLIT; s2n_rio_Kn; s2n_rio_Ka;
                                 s2n_rio_Kr; s2n_rio_Kx] th)))
    else NO_TAC);;

(* the facts of the stuffers and of the owned blocks, and the block of       *)
(* handshake.io in the zone                                                  *)

let rkxp_find (name:string) (asl:(string*thm)list) : thm =
  snd (find (fun (_,th) -> negw_has_head name th) asl);;

let rkxp_term (asl:(string*thm)list) (t:term) : thm =
  snd (find (fun (_,th) -> aconv (concl th) t) asl);;

let s2n_rkx_pkg_facts : tactic =
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkz_pkg" (concl th))) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkn_pkgc" (concl th)));;

let s2n_rkx_hs_facts : tactic = fun (asl,w) ->
  let ih = rkxp_find "s2n_int_heap" asl in
  let shape = find (negw_has_head "s2n_int_shape")
                (CONJUNCTS (REWRITE_RULE[S2N_MP_INT_HEAP_SPLIT] ih)) in
  let shf = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_shape; ALL; LET_DEF; LET_END_DEF;
                            S2N_WORD_ADD_NEST] shape)) in
  let bf = rkxp_find "s2n_int_bufs" asl in
  let bfs = CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE[s2n_int_bufs; s2n_int_stuffer; ALL; LET_DEF;
                            LET_END_DEF; S2N_WORD_ADD_NEST] bf)) in
  let hk = rkxp_term asl
    `s2n_mp_heap_k pc cfg (conn:int64) (live:H->(int64#num)list) (h:H)
       (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)` in
  let hks = CONJUNCTS (REWRITE_RULE[S2N_RKX_HEAPK_SPLIT] hk) in
  let all1 = find (fun th -> aconv (concl th)
    `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h:H)))
         (s2n_owned (conn:int64) (s:armstate))`) hks in
  let pw = find (negw_has_head "PAIRWISE") hks in
  let bit0 = find (fun th -> aconv (concl th)
    `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1708)))
       (s:armstate))`) shf in
  let c22 = rkxp_term asl `read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate) = hd` in
  let c21 = rkxp_term asl `val(read (memory :> bytes32 (word_add
    (conn:int64) (word 1680))) (s:armstate)) = hs` in
  let c5 = rkxp_term asl `hd:int64 = word 0 ==> hs = 0` in
  let hioblk = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                          `hd:int64`; `hs:num`; `s:armstate`]
                         S2N_RKX_HIO_BLK_N)
                  (end_itlist CONJ [all1; pw; bit0; c22; c21; c5]) in
  let rc_wc = find (fun th -> aconv (concl th)
    `val (read (memory :> bytes32 (word_add (conn:int64) (word 1896)))
       (s:armstate)) <=
     val (read (memory :> bytes32 (word_add conn (word 1900))) s)`) bfs in
  let wc_hwm = find (fun th -> aconv (concl th)
    `val (read (memory :> bytes32 (word_add (conn:int64) (word 1900)))
       (s:armstate)) <=
     val (read (memory :> bytes32 (word_add conn (word 1904))) s)`) bfs in
  let hwm_sz = find (fun th -> aconv (concl th)
    `val (read (memory :> bytes32 (word_add (conn:int64) (word 1904)))
       (s:armstate)) <=
     val (read (memory :> bytes32 (word_add conn (word 1880))) s)`) bfs in
  let wc_sz = MATCH_MP LE_TRANS (CONJ wc_hwm hwm_sz) in
  MAP_EVERY ASSUME_TAC [bit0; hioblk; rc_wc; wc_sz] (asl,w);;

let s2n_rkx_hio_null : tactic =
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 1872)))
                  (s:armstate) = word 0
                ==> read (memory :> bytes32 (word_add conn (word 1880))) s =
                    word 0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_hio" th
      then MP_TAC (REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF; VAL_EQ_0]
                    th)
      else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let s2n_rkx_prep6 : tactic =
  REWRITE_TAC[S2N_RKZ_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[ASSUME s2n_rkz_t_gtr; ASSUME s2n_rkz_t_gfl] THEN
  REPEAT CONJ_TAC;;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_X: every outcome.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_X_PROVED = prove(S2N_RIO_KBLIND_X_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkx_k_split_tac THEN
  s2n_rkn_prep1 THEN s2n_rkn_prep2 THEN s2n_rkn_prep3 THEN s2n_rkn_prep4 THEN
  s2n_rkn_prep5 THEN s2n_rkx_pkg_facts THEN s2n_rkx_hs_facts THEN
  s2n_rkx_hio_null THEN s2n_rkx_prep6 THENL
   [S2N_XFER_TAC S2N_RKX_CH_XFER;
    S2N_XFER_TAC S2N_RKX_HEAPK_X;
    S2N_XFER_TAC S2N_RKX_HS_XFER]);;
