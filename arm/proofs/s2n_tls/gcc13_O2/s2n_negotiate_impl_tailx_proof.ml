(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAILS OF s2n_negotiate_impl FROM THE LOOP: the proofs of the         *)
(* statements of s2n_negotiate_impl_loop_spec.ml:                            *)
(*  - S2N_IMR_TAIL336: the tail from the middle of its first instructions    *)
(*    (offset 336: the branch of offset 124 of the loop body when the entry  *)
(*    of the table of handshakes is the end of the messages), proved like    *)
(*    the tail (s2n_negotiate_impl_tail_proof.ml) with the two first steps   *)
(*    (the loads of the message number and the shift of the handshake type)  *)
(*    given by the precondition;                                             *)
(*  - S2N_IMR_TAILX and S2N_IMR_TAIL336X: the tails of the design (without   *)
(*    the premises of the tails above: the bytes sent are those of the       *)
(*    invariant of the head), with the escape of the exit classes: at a     *)
(*    state of the exit class the statement is true without running the      *)
(*    code, otherwise it is the tail.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The tail from offset 336.                                                 *)
(* ------------------------------------------------------------------------- *)

(* the steps to the call of s2n_tls13_secrets_clean: the position test and   *)
(* the entry of the table (offsets 336 to 1504)                              *)
let S2N_IMR_TAIL336_STEPS_TAC =
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (2--3) THEN
  ARM_STEPS_TAC ex (4--5) THEN ARM_STEPS_TAC ex [6] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (7--16);;

(* the lift of s2n_tls13_secrets_clean (the bl at step 16)                   *)
let S2N_IMR_TAIL336_CALL1_TAC =
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s16:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s16:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT_TAC "s16" THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `240 <= 130832` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_CLEAN) (s2n_imr_il S2N_IMR_CLEAN) 17 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* s2n_post_handshake_send (the bl at step 21)                               *)
let S2N_IMR_TAIL336_CALL2_TAC =
  S2N_IMR_BLIND_DONE_TAC "s17" "blind_done1" "h" THEN
  ARM_STEPS_TAC ex (18--21) THEN
  S2N_IMW_UNBLIND_TAC "blind_done1" S2N_IMW_WENV `s21:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s21:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_PSEND) (s2n_imr_il S2N_IMR_PSEND) 22 THEN
  S2N_IMW_SLOT_FACTS_DROP THEN
  (* the flags byte of handshake.io (not tainted) for the resize *)
  ABBREV_TAC `iofl8:byte = read (memory :> bytes8
                             (word_add conn (word 1908))) s22`;;

(* s2n_stuffer_resize(&handshake.io, 0) (the bl at step 26)                  *)
let S2N_IMR_TAIL336_CALL3_TAC =
  S2N_IMR_BLIND_DONE_TAC "s22" "blind_done2" "h'" THEN
  ARM_STEPS_TAC ex (23--26) THEN
  S2N_IMW_UNBLIND_TAC "blind_done2" S2N_IMW_WENV `s26:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) (s26:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_RESIZE)
    (map (vsubst [`h':H`,`h:H`]) (s2n_imr_il S2N_IMR_RESIZE)) 27 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* the epilogue: *blocked = 0, the result 0, the registers restored         *)
let S2N_IMR_TAIL336_END_TAC =
  S2N_IMR_BLIND_DONE_TAC "s27" "blind_done3" "h'" THEN
  S2N_IMW_SLOTS_TAC THEN
  ARM_STEPS_TAC ex (28--37) THEN
  S2N_IMW_UNBLIND_TAC "blind_done3" S2N_IMW_WENV `s37:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) (s37:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC];;

(* the postcondition: the outcome done, with the ghost state of the entry    *)
let S2N_IMR_TAIL336_FIN_TAC =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h':H`; `g:tls_ghost`; `OcDone`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_imt_done" (concl th) &&
       rand(concl th) = `s37:armstate`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_imt_done] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMR_STEP_DONE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

let S2N_IMR_TAIL336_TAC =
  S2N_IMR_START_TAC THEN
  S2N_IMR_TAIL_FACTS_TAC THEN S2N_IMR_TAIL_DONE_TAC THEN
  S2N_IMR_TAIL_HB_TAC THEN
  S2N_IMR_SMBYTE_TAC 20 THEN S2N_IMR_ENTRY_TAC THEN
  S2N_IMW_BLIND_INV_TAC THEN
  S2N_IMR_TAIL336_STEPS_TAC THEN
  S2N_IMR_TAIL336_CALL1_TAC THEN S2N_IMR_TAIL336_CALL2_TAC THEN
  S2N_IMR_TAIL336_CALL3_TAC THEN S2N_IMR_TAIL336_END_TAC THEN
  S2N_IMR_TAIL336_FIN_TAC;;

let S2N_IMR_TAIL336 = prove(S2N_IMR_TAIL336_STMT, S2N_IMR_TAIL336_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exit split.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_TAILX_GEN_TAC (th:thm) =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_drv_head" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_head] th))
    else NO_TAC) THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th)) asl) in
    let fl = snd(find (fun (_,th) -> concl th = `tls_g_fl g = []`) asl) in
    ASSUME_TAC(MP (MATCH_MP S2N_IMR_INV_WIRE inv) fl)) THEN
  ASM_CASES_TAC
    `tls_srv_exit (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg
       (tls_g_R g) (tls_g_S g)` THENL
   [(* the exit class: the escape at the state of the entry *)
    ENSURES_FINAL_STATE_TAC THEN
    CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[s2n_drv_escape] THEN
    EXISTS_TAC `g:tls_ghost` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMR_STEP_EXIT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    W(fun (asl,w) ->
      let inv = snd(find (fun (_,th) ->
        has_const_named "s2n_drv_inv" (concl th)) asl) in
      let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
      CONJ_TAC THENL [ACCEPT_TAC (el 2 parts); ACCEPT_TAC (el 3 parts)]);
    (* otherwise: the tail *)
    S2N_IMR_T_CONT_TAC (ex,th) (s2n_imw_ilist th ["P",imwP]) 1 THEN
    S2N_IMW_G_FINAL_TAC `s1:armstate` THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2
      (fun a -> DISJ1_TAC THEN ACCEPT_TAC a)
      (fun b -> DISJ2_TAC THEN DISJ2_TAC THEN ACCEPT_TAC b) o
      check (fun th -> is_disj(concl th) &&
        has_const_named "s2n_drv_ufail" (concl th) &&
        not (has_const_named "s2n_drv_escape" (concl th))))];;

let S2N_IMR_TAILX =
  prove(S2N_IMR_TAILX_STMT, S2N_IMR_TAILX_GEN_TAC S2N_IMR_TAIL);;

let S2N_IMR_TAIL336X =
  prove(S2N_IMR_TAIL336X_STMT, S2N_IMR_TAILX_GEN_TAC S2N_IMR_TAIL336);;
