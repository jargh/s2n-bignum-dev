(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl: the lift   *)
(* S2N_IMW_MESSAGE_SEND of s2n_negotiate_impl_write_spec.ml (the call of     *)
(* s2n_handshake_message_send on the message or on the change_cipher_spec    *)
(* record that the iteration has made, with the invariant of the drivers     *)
(* kept) is proved from the five statements of s2n_imw_ms_spec.ml, each      *)
(* proved in a file of its own: S2N_IMS_NOOP (the cursors of handshake.io    *)
(* are equal: nothing to send), S2N_IMS_CCS (the change_cipher_spec record), *)
(* S2N_IMS_K4 (the output buffer is not allocated: the first message of the  *)
(* server), S2N_IMS_OBA (a message with the null cipher into the buffer),    *)
(* S2N_IMS_OBB (a protected message). The proof splits the state on the      *)
(* cursors, the event of the flight, whether the ServerHello has been sent   *)
(* and whether the output buffer is allocated, and uses the case statement   *)
(* as the lift of the corresponding callee: its antecedent comes from the    *)
(* antecedent of the lift and from the facts of the invariant                *)
(* (S2N_IMS_FACTS_OF_INV, proved here from the invariant and the             *)
(* environment; the facts of the abstract machine about a message in flight  *)
(* are the lemmas S2N_IMS_FLIGHT_FACTS, S2N_IMS_PROT_STATE and               *)
(* S2N_IMS_OUT_NONNIL, which s2n_imw_ms_spec.ml assumes and                  *)
(* s2n_imw_ms_pure_proof.ml proves, and S2N_IMS_CCS_MSG_OF_INV of that file  *)
(* for the change_cipher_spec record).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_noop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_ccs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_k4_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_oba_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_obb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_pure_proof.ml";;

(* ---- the facts of the invariant for the antecedents of the cases ------ *)

let ims_dera (f:goal -> thm) : tactic = ims_split_tac f;;

let S2N_IMS_FACTS_OF_INV_STMT =
 `!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg (conn:int64) recvf sendf rctx sctx io iol inpf outpf live (h:H)
      (g:tls_ghost) (e:tls_ev)
    (s:armstate).
    s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
    tls_g_fl g = [e] /\ ((?m. e = EvMsg F m) \/ e = EvCcs F) /\
    ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
    ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = []) /\
    (e = EvCcs F ==> ~(tls_g_S g = []))
    ==> s2n_ims_facts pc conn g s`;;

let S2N_IMS_ENV_NULLS = prove
 (`!pc (imp:string->int64) hs12 sm12 (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes32 (word(pc + data_s2n_null_cipher))) s =
           word 0 /\
         read (memory :> bytes8
           (word(pc + data_s2n_unknown_protocol_version))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env; s2n_lib_static; s2n_lib_init] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMS_FACTS_OF_INV = prove(S2N_IMS_FACTS_OF_INV_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMS_UNFOLD_TAC THEN
  S2N_IMS_PROJ_TAC "s2n_int_out" [s2n_int_out] THEN
  S2N_IMS_PROJ_TAC "s2n_int_fresh" [s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[s2n_ims_facts] THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_srv_env" th then
    MP_TAC(MATCH_MP S2N_IMS_ENV_NULLS th) else NO_TAC) THEN
  STRIP_TAC THEN
  ims_dera(fun g ->
    let imp = snd(find (fun (_,th) -> is_imp(concl th) &&
      (try rand(concl th) = `read (memory :> bytes8 (word_add (conn:int64)
        (word 163))) (s:armstate) = word 34` with Failure _ -> false))
      (fst g)) in
    let ne = ASSUME `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = [])` in
    MP imp ne) THEN
  REPEAT CONJ_TAC THEN FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (* the output of the connection is not NULL after a change_cipher_spec *)
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `e = EvCcs F` ASSUME_TAC THENL
     [MP_TAC(ASSUME `tls_g_fl g = [EvCcs F]`) THEN
      REWRITE_TAC[ASSUME `tls_g_fl g = [e:tls_ev]`; CONS_11] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      (try lhand(concl th) = `e = EvCcs F` with Failure _ -> false) then
      MP_TAC(MP th (ASSUME `e = EvCcs F`)) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      (try lhand(concl th) = `read (memory :> bytes64 (word_add (conn:int64)
         (word 1752))) (s:armstate) = word 0` with Failure _ -> false) then
      MP_TAC(MP th (ASSUME `read (memory :> bytes64 (word_add (conn:int64)
         (word 1752))) (s:armstate) = word 0`)) else NO_TAC) THEN
    STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* ---- the tactics of the glue ------------------------------------------- *)

(* use the case theorem th: its antecedent by ant_tac, its precondition
   (the lift's precondition) from the state by extra_tac *)
let glue_use (th:thm) (ant_tac:tactic) (extra_tac:tactic) : tactic =
  let vs = fst(strip_forall (concl th)) in
  let th1 = SPECL vs th in
  MP_TAC th1 THEN ANTS_TAC THENL [ant_tac; ALL_TAC] THEN
  DISCH_THEN(fun th2 ->
    let pre = el 1 (snd(strip_comb(concl th2))) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre THEN
    CONJ_TAC THENL [extra_tac; ACCEPT_TAC th2]);;

(* the first byte of the first page: the case statements have it besides
   the page (the lift has the page only) *)
let glue_nov_page1 = prove
 (`!(x:int64#num). nonoverlapping x (word 0:int64,4096)
                   ==> nonoverlapping x (word 0:int64,1)`,
  GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`word 0:int64`; `0`; `1`; `4096`] S2N_NEGW_CONTAINED_OFF)
     THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC]);;

let glue_ant_tac =
  RULE_ASSUM_TAC(fun th ->
    if ims_has "ALL" th then REWRITE_RULE[ALL] th else th) THEN
  SUBGOAL_THEN `nonoverlapping (word_add (stackpointer:int64) (word 120),4)
    (word 0:int64,1)` ASSUME_TAC THENL
   [MATCH_MP_TAC glue_nov_page1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];;

let glue_inv_tac =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN S2N_IMS_UNFOLD_TAC THEN
  ims_dera(fun g ->
    let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th &&
      rand(concl th) = `s:armstate`) (fst g)) in
    REWRITE_RULE[S2N_IMS_INV_SPLIT] inv);;

let glue_body_tac = REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let glue_disj_msg = prove
 (`(?m'. EvMsg F m = EvMsg F m') \/ EvMsg F m = EvCcs F`, MESON_TAC[]);;

let glue_disj_ccs = prove
 (`(?m. EvCcs F = EvMsg F m) \/ EvCcs F = EvCcs F`, MESON_TAC[]);;

(* the facts of the invariant for an event e (a message or a ccs) *)
let glue_facts_th (e:term) (disj:thm) g : thm =
  let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th &&
    rand(concl th) = `s:armstate`) (fst g)) in
  let ab = ims_find `tls_inv_abs P cfg g` g in
  let fl = ims_find (mk_eq(`tls_g_fl g`, mk_list([e],`:tls_ev`))) g in
  let ff = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; e]
                 S2N_IMS_FLIGHT_FACTS) (end_itlist CONJ [ab; fl; disj]) in
  let ccs = EQT_ELIM(REWRITE_CONV[distinctness "tls_ev"]
    (mk_imp(mk_eq(e,`EvCcs F`),`~(tls_g_S g = [])`))) in
  MATCH_MP S2N_IMS_FACTS_OF_INV
    (end_itlist CONJ [inv; fl; disj; CONJUNCT1 ff; CONJUNCT2 ff; ccs]);;

(* the output stuffer of the connection is empty: the bytes of the abstract
   state are nil *)
let glue_out0 (g:goal) : thm =
  let a = ims_find `s2n_srv_out (conn:int64) (tls_g_out P g) (s:armstate)` g in
  let (asl,_) = g in
  let o1 = ims_find `read (memory :> bytes32 (word_add (conn:int64)
    (word 1776))) (s:armstate) = word 0` g
  and o2 = ims_find `read (memory :> bytes32 (word_add (conn:int64)
    (word 1780))) (s:armstate) = word 0` g in
  let th = REWRITE_RULE[s2n_srv_out; LET_DEF; LET_END_DEF] a in
  let th2 = REWRITE_RULE (ims_ghost_eqs asl @
    [o1; o2; VAL_WORD_0; SUB_REFL; S2N_IMS_BYTELIST_0]) (ims_norm th) in
  SYM (CONJUNCT2 th2);;

let glue_facts_ccs_th (g:goal) : thm =
  let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th &&
    rand(concl th) = `s:armstate`) (fst g)) in
  let ab = ims_find `tls_inv_abs P cfg g` g in
  let e = `EvCcs F` in
  let fl = ims_find `tls_g_fl g = [EvCcs F]` g in
  let ff = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; e]
                 S2N_IMS_FLIGHT_FACTS) (end_itlist CONJ [ab; fl;
                   glue_disj_ccs]) in
  let out0 = glue_out0 g in
  (* the trace has a message of the server: the position of the connection
     is a position of the rows 35 and 51 at which the record is the entry *)
  let fi = ims_find `s2n_srv_fields_in (conn:int64) (tls_g_tr g)
    (s:armstate)` g in
  let fp = ims_find `s2n_srv_fl_pos (conn:int64) (tls_g_tr g) (tls_g_fl g)
    (s:armstate)` g in
  let msg = MP (SPECL [`conn:int64`; `tls_g_tr g`; `s:armstate`]
                  S2N_IMS_CCS_MSG_OF_INV) (CONJ fi (REWRITE_RULE[fl] fp)) in
  let nn = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; e]
                 S2N_IMS_OUT_NONNIL)
    (end_itlist CONJ [ab; fl; out0;
      DISJ2 `(?m. EvCcs F = EvMsg F m) /\
             tls_sent_sh (tls_ev_msgs (tls_g_tr g))` (CONJ (REFL e) msg)]) in
  let ccs = DISCH `EvCcs F = EvCcs F` nn in
  MATCH_MP S2N_IMS_FACTS_OF_INV
    (end_itlist CONJ [inv; fl; glue_disj_ccs; CONJUNCT1 ff; CONJUNCT2 ff;
      ccs]);;

(* the facts of a message sent after the ServerHello *)
let glue_prot_th (g:goal) : thm =
  let ab = ims_find `tls_inv_abs P cfg g` g in
  let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
  let sh = ims_find `tls_sent_sh (tls_ev_msgs (tls_g_tr g))` g in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`]
        S2N_IMS_PROT_STATE) (end_itlist CONJ [ab; fl; sh]);;

let glue_nonnil_th (g:goal) : thm =
  let ab = ims_find `tls_inv_abs P cfg g` g in
  let fl = ims_find `tls_g_fl g = [EvMsg F m]` g in
  let sh = ims_find `tls_sent_sh (tls_ev_msgs (tls_g_tr g))` g in
  let out0 = glue_out0 g in
  let dj = DISJ1 (CONJ (EXISTS (`?m':byte list. EvMsg F m = EvMsg F m'`,
                 `m:byte list`) (REFL `EvMsg F m`)) sh)
    `EvMsg F m = EvCcs F /\ (?m'. MEM (EvMsg F m') (tls_g_tr g))` in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `EvMsg F m`]
        S2N_IMS_OUT_NONNIL) (end_itlist CONJ [ab; fl; out0; dj]);;

(* a message of the server after the ServerHello: protected *)
let glue_obb_tac =
  glue_use S2N_IMS_OBB glue_ant_tac
   (glue_inv_tac THEN S2N_IMS_PROJ_TAC "s2n_int_out" [s2n_int_out] THEN
    ims_derive(fun g -> glue_nonnil_th g) THEN
    ims_dera(fun g -> glue_prot_th g) THEN
    SUBGOAL_THEN `~(read (memory :> bytes64 (word_add (conn:int64)
        (word 1752))) (s:armstate) = word 0)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes64 (word_add (conn:int64)
             (word 1752))) (s:armstate) = (odata:int64)`
        then SUBST1_TAC th else NO_TAC) THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
        (try lhand(concl th) = `odata:int64 = word 0` with Failure _ -> false)
        then MP_TAC(MP th (ASSUME `odata:int64 = word 0`)) else NO_TAC) THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if concl th = `~(tls_g_S g = [])` then MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [glue_body_tac;
      REPEAT CONJ_TAC THENL
       [(fun g -> ACCEPT_TAC (glue_facts_th `EvMsg F m` glue_disj_msg g) g);
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

(* the first message of the server (the buffer is not allocated yet), and
   a message with the null cipher into the buffer *)
let glue_k4_oba_tac (th:thm) =
  glue_use th glue_ant_tac
   (glue_inv_tac THEN
    CONJ_TAC THENL
     [glue_body_tac;
      REPEAT CONJ_TAC THENL
       [(fun g -> ACCEPT_TAC (glue_facts_th `EvMsg F m` glue_disj_msg g) g);
        ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]]);;

let glue_ccs_tac =
  glue_use S2N_IMS_CCS glue_ant_tac
   (glue_inv_tac THEN S2N_IMS_PROJ_TAC "s2n_int_out" [s2n_int_out] THEN
    CONJ_TAC THENL
     [glue_body_tac;
      REPEAT CONJ_TAC THENL
       [(fun g -> ACCEPT_TAC (glue_facts_ccs_th g) g);
        ASM_REWRITE_TAC[]]]);;

let glue_subst_tac (v:term) =
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = v with _ -> false) then SUBST_ALL_TAC th
    else NO_TAC);;

(* ---- the lift ----------------------------------------------------------- *)

let S2N_IMW_MESSAGE_SEND = prove(S2N_IMW_MESSAGE_SEND_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  GHOST_INTRO_TAC `irc:int32`
    `read (memory :> bytes32 (word_add conn (word 1896)))` THEN
  GHOST_INTRO_TAC `iwc:int32`
    `read (memory :> bytes32 (word_add conn (word 1900)))` THEN
  GHOST_INTRO_TAC `odata:int64`
    `read (memory :> bytes64 (word_add conn (word 1752)))` THEN
  ASM_CASES_TAC `(iwc:int32) = irc` THENL
   [(* nothing to send *)
    glue_use S2N_IMS_NOOP glue_ant_tac
      (X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[]);
    FIRST_X_ASSUM(fun th ->
      if is_disj(concl th) then
        DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC th
      else NO_TAC) THENL
     [(* a message *)
      glue_subst_tac `e:tls_ev` THEN glue_subst_tac `ct:num` THEN
      ASM_CASES_TAC `tls_sent_sh (tls_ev_msgs (tls_g_tr g))` THENL
       [glue_obb_tac;
        ASM_CASES_TAC `odata:int64 = word 0` THENL
         [glue_k4_oba_tac S2N_IMS_K4;
          glue_k4_oba_tac S2N_IMS_OBA]];
      (* the change_cipher_spec *)
      glue_subst_tac `e:tls_ev` THEN glue_subst_tac `ct:num` THEN
      glue_ccs_tac]]);;
