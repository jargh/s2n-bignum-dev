(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the statement of the loop of s2n_handshake_message_process (the  *)
(* label at offset 80: S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT of   *)
(* s2n_handshake_message_process_spec.ml) from the statements of its paths.  *)
(*                                                                           *)
(* The proof is by the paths of the code. Each path is a statement of        *)
(* s2n_mp_parts_spec.ml (the loop with the room of the copies, ~tls_srv_exit *)
(* and the conditions of the path) and has its own proof file                *)
(* s2n_mp_<path>_proof.ml (the tree of the proof of the loop in              *)
(* s2n_mp_lib_NN.ml, in which each case split that a condition of the path   *)
(* decides is taken). Here: the loop with the room and ~tls_srv_exit from    *)
(* the paths by the cases of their conditions (S2N_MP_LOOP_X); the committed *)
(* statement of the loop from it (the escape of tls_srv_exit holds at the    *)
(* head; the room of the copies follows from ~tls_srv_exit by                *)
(* TLS_HS_FITS_OF_MID); the statement of the entry of the function follows   *)
(* from the statement of the loop in                                         *)
(* s2n_handshake_message_process_call_proof.ml.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_11.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_rt23_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1inc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1hr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1m6f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1ch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1fn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2a0_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2a1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2binc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bhr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bm6f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bfn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1inc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1hr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1ch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1x_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2a0_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2a1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2binc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bhr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bx_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The glue: S2N_MP_LOOP_X from the statements of the paths (the parts spec  *)
(* file) by the cases of their conditions.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ENSURES_SPLIT = prove
 (`!(B:armstate->bool) P Q C.
     ensures arm (\s. P s /\ B s) Q C /\ ensures arm (\s. P s /\ ~B s) Q C
     ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let s2n_mp_split_tac (c:term->term) (yes:tactic) (no:tactic) : tactic =
  MATCH_MP_TAC S2N_MP_ENSURES_SPLIT THEN
  EXISTS_TAC (mk_abs(`s:armstate`,c `s:armstate`)) THEN BETA_TAC THEN
  CONJ_TAC THENL [yes; no];;

(* a leaf: the theorem of the path (its hypothesis is the one assumption of  *)
(* the goal), with the precondition of the goal stronger by the              *)
(* reassociation of the conjunction                                          *)

let s2n_mp_leaf_tac (part:thm) : tactic =
  fun (asl,w) ->
    let hyp = snd(find (fun (_,th) -> is_imp(concl(SPEC_ALL part)) &&
                  concl th = fst(dest_imp(concl(SPEC_ALL part)))) asl) in
    let th = MP (SPEC_ALL part) hyp in
    let (_,args) = strip_comb(concl th) in
    (MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC (el 1 args) THEN
     CONJ_TAC THENL
      [GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
       DISCH_THEN ACCEPT_TAC;
       ACCEPT_TAC th]) (asl,w);;

(* the paths of the header complete (T1) and not complete (T2) with the      *)
(* ClientHello / Finished / failing checks, for the two state machines      *)

let s2n_mp_t1_tree_13 =
  s2n_mp_split_tac c_de (s2n_mp_leaf_tac S2N_MP_L13_T1A)
   (s2n_mp_split_tac c_cp
     (s2n_mp_split_tac c_h0 (s2n_mp_leaf_tac S2N_MP_L13_T1HR)
       (s2n_mp_split_tac c_pass
         (s2n_mp_split_tac c_ch (s2n_mp_leaf_tac S2N_MP_L13_T1CH)
                                (s2n_mp_leaf_tac S2N_MP_L13_T1FN))
         (s2n_mp_leaf_tac S2N_MP_L13_T1M6F)))
     (s2n_mp_leaf_tac S2N_MP_L13_T1INC));;

let s2n_mp_t2_tree_13 =
  s2n_mp_split_tac c_lk
   (s2n_mp_split_tac c_cp
     (s2n_mp_split_tac c_h0 (s2n_mp_leaf_tac S2N_MP_L13_T2BHR)
       (s2n_mp_split_tac c_pass
         (s2n_mp_split_tac c_ch (s2n_mp_leaf_tac S2N_MP_L13_T2BCH)
                                (s2n_mp_leaf_tac S2N_MP_L13_T2BFN))
         (s2n_mp_leaf_tac S2N_MP_L13_T2BM6F)))
     (s2n_mp_leaf_tac S2N_MP_L13_T2BINC))
   (s2n_mp_split_tac c_de (s2n_mp_leaf_tac S2N_MP_L13_T2A0)
                          (s2n_mp_leaf_tac S2N_MP_L13_T2A1));;

let s2n_mp_t1_tree_12 =
  s2n_mp_split_tac c_de (s2n_mp_leaf_tac S2N_MP_L12_T1A)
   (s2n_mp_split_tac c_cp
     (s2n_mp_split_tac c_h0 (s2n_mp_leaf_tac S2N_MP_L12_T1HR)
       (s2n_mp_split_tac c_ch (s2n_mp_leaf_tac S2N_MP_L12_T1CH)
                              (s2n_mp_leaf_tac S2N_MP_L12_T1X)))
     (s2n_mp_leaf_tac S2N_MP_L12_T1INC));;

let s2n_mp_t2_tree_12 =
  s2n_mp_split_tac c_lk
   (s2n_mp_split_tac c_cp
     (s2n_mp_split_tac c_h0 (s2n_mp_leaf_tac S2N_MP_L12_T2BHR)
       (s2n_mp_split_tac c_ch (s2n_mp_leaf_tac S2N_MP_L12_T2BCH)
                              (s2n_mp_leaf_tac S2N_MP_L12_T2BX)))
     (s2n_mp_leaf_tac S2N_MP_L12_T2BINC))
   (s2n_mp_split_tac c_de (s2n_mp_leaf_tac S2N_MP_L12_T2A0)
                          (s2n_mp_leaf_tac S2N_MP_L12_T2A1));;

let S2N_MP_LOOP_X_GLUE_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  s2n_mp_split_tac c_sm
   (s2n_mp_split_tac c_rt23 (s2n_mp_leaf_tac S2N_MP_L13_RT23)
     (s2n_mp_split_tac c_hi s2n_mp_t1_tree_13 s2n_mp_t2_tree_13))
   (s2n_mp_split_tac c_hi s2n_mp_t1_tree_12 s2n_mp_t2_tree_12);;

(* the statement of the loop with the room and ~tls_srv_exit, from the
   paths: *)
(* the glue lemma of the cases of their conditions *)

let S2N_MP_LOOP_X = prove(S2N_MP_LOOP_X_STMT, S2N_MP_LOOP_X_GLUE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The committed statement of the loop from S2N_MP_LOOP_X: the cases of      *)
(* tls_srv_exit (the escape holds at the head) and the room of the copies    *)
(* (from ~tls_srv_exit, TLS_HS_FITS_OF_MID).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_MP_ROOM_OF_NOEXIT = prove
 (`!P cfg g (hb:byte list) (d:byte list) (ri':tls_rec list) (p:bool).
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ tls_g_fl g = [] /\
     tls_g_ri g = APPEND ri' [TlsRec (word 22) d p] /\
     (?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
             (APPEND hb d) st F)
     ==> s2n_mp_room hb d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  SUBGOAL_THEN `tls_srv_waits (st:tls_server_state)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_reads"
      with Failure _ -> false)) THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `st1:tls_server_state` STRIP_ASSUME_TAC) (K ALL_TAC)))
        THEN
    SUBGOAL_THEN `st:tls_server_state = st1` SUBST1_TAC THENL
     [MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
      MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`;
                            `tls_g_ss g`; `tls_g_tr g`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
        (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
        (APPEND hb d) st F` THEN
      REWRITE_TAC[tls_view_mid] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_S g = tls_srv_wire P (tls_g_tr g) (tls_g_ss g)
                  (tls_g_ro g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_g_wire; APPEND_NIL]; ALL_TAC] THEN
  REWRITE_TAC[s2n_mp_room] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `ri':tls_rec list`; `d:byte list`; `p:bool`; `tls_g_ro g`;
                `tls_g_R g`; `tls_g_rest g`; `tls_g_S g`; `hb:byte list`;
                `st:tls_server_state`] TLS_HS_FITS_OF_MID) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `tls_g_ri g = APPEND ri' [TlsRec (word 22) d p]`
      then UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
        (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g)
        (APPEND hb d) st F` THEN REWRITE_TAC[th] THEN DISCH_TAC
      else NO_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_hio_cap]);;

(* the frame of the statements is reflexive *)

let S2N_MP_REGIONS_REFL = prove
 (`!regions:(int64#num)list.
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC(ISPEC `(=):armstate->armstate->bool` SUBSUMED_REFL);
    MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC THENL
     [SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
      MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
      CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV;
      FIRST_ASSUM ACCEPT_TAC]]);;
let S2N_MP_FRAME_REFL = prove
 (`(=) subsumed (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]
   ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk +
             130720)),sk + 130720);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(eloc,4)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC) THEN
  FIRST [MATCH_ACCEPT_TAC S2N_MP_REGIONS_REFL; SUBSUMED_ID_MAYCHANGE_TAC]);;

let S2N_MP_LOOP_FROM_X_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_MP_ENSURES_SPLIT THEN
  EXISTS_TAC `\s:armstate. tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [(* the escape holds at the head *)
    MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN
      DISCH_THEN(fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC cs THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_inv_mid]
          (find (fun c -> try fst(dest_const(fst(strip_comb(concl c)))) =
                              "s2n_drv_inv_mid" with Failure _ -> false) cs))))
                                THEN
      DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC S2N_MP_ESCAPE_AT_HEAD THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ACCEPT_TAC S2N_MP_FRAME_REFL];
    ALL_TAC] THEN
  (* no exit: the statement with the room *)
  W(fun (asl,w) ->
    let hypc = fst(dest_imp(concl(SPEC_ALL S2N_MP_LOOP_X))) in
    let hyp = snd(find (fun (_,th) -> concl th = hypc) asl) in
    let th = MP (SPEC_ALL S2N_MP_LOOP_X) hyp in
    let (_,args) = strip_comb(concl th) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC (el 1 args) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN
      DISCH_THEN(fun th0 ->
        let cs = CONJUNCTS th0 in
        MAP_EVERY ASSUME_TAC cs THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_inv_mid]
          (find (fun c -> try fst(dest_const(fst(strip_comb(concl c)))) =
                              "s2n_drv_inv_mid" with Failure _ -> false) cs))))
                                THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             MP_TAC(ISPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                            `hb:byte list`; `d:byte list`;
                            `ri':tls_rec list`; `p:bool`]
                           S2N_MP_ROOM_OF_NOEXIT) THEN
             ANTS_TAC THENL
              [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
             DISCH_THEN ACCEPT_TAC];
      ACCEPT_TAC th]);;

let S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2 =
  prove(S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2_STMT,
        S2N_MP_LOOP_FROM_X_TAC);;
