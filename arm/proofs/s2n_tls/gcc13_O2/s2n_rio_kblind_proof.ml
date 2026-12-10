(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemmas S2N_RIO_KBLIND_F (and S2N_RIO_KBLIND_N) of           *)
(* s2n_rio_kblind_spec.ml: the parts Kn, Ka and Kr of the invariant of the   *)
(* call of s2n_read_full_record in s2n_handshake_read_io hold at every       *)
(* state that agrees with the state before the call outside the regions that *)
(* the call writes, except on the free bytes of the allocator.               *)
(*                                                                           *)
(* The argument is the one of the blindness lemmas of the write pass: the    *)
(* window of the writes (twelve fields of the connection, the block of       *)
(* buffer_in, the stack window of the statement, the thread-local block, the *)
(* errno location and the region of the callbacks) is apart from the zone    *)
(* (s2n_rio_kzone.ml), the zone is where the parts read, so the two states   *)
(* agree on the read set of every part, and the agreement lemma of the part  *)
(* gives its transfer. The parts that mention the heap at the new model h'   *)
(* (the connection's heap blocks, the handshake.io blob, the outgoing        *)
(* buffer) follow from the parts at h, as the live blocks of h are live in   *)
(* h'; the parts that mention the ghost state g' only through components     *)
(* that the statement keeps are rewritten to g.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone.ml";;

(* ------------------------------------------------------------------------- *)
(* The tactics. The parts are selected by the shape of the goal (the head    *)
(* of the part), so that a new part with a transfer lemma in the table of    *)
(* the zone needs no change here.                                            *)
(* ------------------------------------------------------------------------- *)

(* a name for the value of a term, without rewriting the assumptions *)
let s2n_rkz_name_tac (t:term) (v:term) : tactic =
  SUBGOAL_THEN (mk_exists(v, mk_eq(t,v))) (X_CHOOSE_THEN v ASSUME_TAC) THENL
   [EXISTS_TAC t THEN REFL_TAC; ALL_TAC];;

(* the parts of K that the lemma is about, as assumptions *)
let s2n_rkz_k_split_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if negw_has_head "s2n_mp_K" th
    then MAP_EVERY ASSUME_TAC
      (filter (fun c -> not (negw_has_head "s2n_rio_Kx" c))
        (CONJUNCTS (REWRITE_RULE[S2N_RIO_K_SPLIT; s2n_rio_Kn; s2n_rio_Ka;
                                 s2n_rio_Kr] th)))
    else NO_TAC);;

let s2n_rkz_t_dt =
  parse_term "read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
                   (s:armstate)";;
let s2n_rkz_t_sz =
  parse_term "val(read (memory :> bytes32
                (word_add (conn:int64) (word 1680))) (s:armstate))";;
let s2n_rkz_t_msg =
  parse_term "tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))";;

(* the block of buffer_in, the facts of the environment, the heap facts *)
let s2n_rkz_f_prep1 : tactic =
  s2n_rkz_name_tac s2n_rkz_t_dt `hd:int64` THEN
  s2n_rkz_name_tac s2n_rkz_t_sz `hs:num` THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_heap" th
    then ASSUME_TAC(MATCH_MP S2N_RKZ_HEAP_CONN th) else NO_TAC) THEN
  MP_TAC(INST [`130832`,`n:num`] (SPEC_ALL S2N_RKZ_ENV_FACTS2)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the facts about buffer_in (a block or none) and the package of facts *)
let s2n_rkz_f_prep2 : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; s2n_rkz_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `s:armstate`;
                `hd:int64`; `hs:num`] S2N_RKZ_BB_ALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `cfg:tls_cfg`; s2n_rkz_t_msg; `conn:int64`;
                `live:H->(int64#num)list`; `h:H`; `hd:int64`; `hs:num`;
                `s:armstate`] S2N_RKZ_PKG_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)];;

(* the window is apart from the zone, the zone is in a live block or apart  *)
(* from the allocator's regions                                              *)
let s2n_rkz_t_sw =
  parse_term "(word_sub (stackpointer:int64) (word (sk + 130832)),
               sk + 130832)";;
let s2n_rkz_t_tl = parse_term "(tlsb:int64,libs2n_tls_size)";;
let s2n_rkz_t_el = parse_term "(eloc:int64,4)";;
let s2n_rkz_t_iw = parse_term "(io:int64,iol:num)";;
let s2n_rkz_t_L =
  parse_term "FILTER (\\b. ~(b = (hd:int64,hs:num)))
                     ((live:H->(int64#num)list) (h:H))";;

let s2n_rkz_f_prep3 : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; `hd:int64`; `hs:num`;
                s2n_rkz_t_sw; s2n_rkz_t_tl; s2n_rkz_t_el; s2n_rkz_t_iw;
                `s:armstate`] S2N_RKZ_ZF_F) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `regions:(int64#num)list`; s2n_rkz_t_L] S2N_RKZ_ZOK_OF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;

(* the equalities of the ghost components *)
let s2n_rkz_t_gtr = `tls_g_tr (g':tls_ghost) = tls_g_tr (g:tls_ghost)`
and s2n_rkz_t_gfl = `tls_g_fl (g':tls_ghost) = tls_g_fl (g:tls_ghost)`
and s2n_rkz_t_gss = `tls_g_ss (g':tls_ghost) = tls_g_ss (g:tls_ghost)`
and s2n_rkz_t_gro = `tls_g_ro (g':tls_ghost) = tls_g_ro (g:tls_ghost)`
and s2n_rkz_t_gri = `tls_g_ri (g':tls_ghost) = tls_g_ri (g:tls_ghost)`;;

(* the goal: one state s' that agrees, the bits that the read keeps, and    *)
(* the parts at the new ghost state and heap model                          *)
let s2n_rkz_f_prep4 : tactic =
  MP_TAC(SPECL [`P:tls_prims`; `g:tls_ghost`; `g':tls_ghost`]
                S2N_RKZ_G_OUT_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[S2N_RKZ_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_rio_Kn; s2n_rio_Ka; s2n_rio_Kr] THEN DISCH_TAC THEN
  REWRITE_TAC[ASSUME s2n_rkz_t_gtr; ASSUME s2n_rkz_t_gfl;
              ASSUME s2n_rkz_t_gss; ASSUME s2n_rkz_t_gro;
              ASSUME s2n_rkz_t_gri] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rkz_head_is "tls_g_out" (lhs(concl th))
    then REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC;;

(* a part of the invariant at s': the heap-dependent parts first go from    *)
(* h' to h, and the parts that mention the ghost state as a whole are       *)
(* rewritten to g                                                            *)
let s2n_rkz_mono_tac (lem:thm) : tactic =
  MATCH_MP_TAC lem THEN EXISTS_TAC `h:H` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_RKZ_PART_TAC : tactic = fun (asl,w) ->
  let name = (try fst(dest_const(fst(strip_comb w))) with Failure _ -> "") in
  (match name with
     "s2n_int_hio" ->
       s2n_rkz_mono_tac S2N_RKZ_MONO_HIO THEN S2N_RKZ_XFER_ANY_TAC
   | "s2n_srv_heap" ->
       s2n_rkz_mono_tac S2N_RKZ_MONO_HEAP THEN S2N_RKZ_XFER_ANY_TAC
   | "s2n_int_out" ->
       MATCH_MP_TAC S2N_RKZ_INT_OUT_G THEN EXISTS_TAC `g:tls_ghost` THEN
       CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         s2n_rkz_mono_tac S2N_RKZ_MONO_OUT THEN S2N_RKZ_XFER_ANY_TAC]
   | "s2n_rio_misc_rest" ->
       MATCH_MP_TAC S2N_RKZ_MISC_REST_G THEN EXISTS_TAC `g:tls_ghost` THEN
       REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC; S2N_RKZ_XFER_ANY_TAC]
   | "s2n_int_noprot" ->
       (* D1b-xv (a249): a pure predicate of the trace and the records read *)
       MATCH_MP_TAC S2N_RKZ_NOPROT_G THEN EXISTS_TAC `g:tls_ghost` THEN
       REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
   | _ -> S2N_RKZ_XFER_ANY_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_F: the outcomes that fail or block.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_F_PROVED = prove(S2N_RIO_KBLIND_F_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkz_k_split_tac THEN
  s2n_rkz_f_prep1 THEN s2n_rkz_f_prep2 THEN s2n_rkz_f_prep3 THEN
  s2n_rkz_f_prep4 THEN
  S2N_RKZ_PART_TAC);;
