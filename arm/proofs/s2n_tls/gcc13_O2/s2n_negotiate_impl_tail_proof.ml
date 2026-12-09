(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PROOF OF THE TAIL OF s2n_negotiate_impl (S2N_IMR_TAIL_STMT of         *)
(* s2n_negotiate_impl_tail_spec.ml: the statement TAIL of                    *)
(* s2n_negotiate_impl_spec.ml with the premise that the bytes sent are all   *)
(* the bytes written).                                                       *)
(*                                                                           *)
(* The code (offsets 328 to 424 of s2n_negotiate_impl): at the end of the    *)
(* handshake it loads the entry of the table of handshakes at the position   *)
(* of the connection, whose writer is 'B' (both: the entry of the end of the *)
(* handshake, APPLICATION_DATA), and calls s2n_tls13_secrets_clean (which    *)
(* wipes the extract secret and the handshake traffic secrets),              *)
(* s2n_post_handshake_send (no ticket, no key update: it only releases the   *)
(* memory of handshake.io) and s2n_stuffer_resize(&handshake.io, 0) (which   *)
(* has nothing left to release); the last two results are not negative, *    *)
(* blocked is set to 0 and the function returns 0: the outcome done.         *)
(*                                                                           *)
(* The lemmas that the proof uses (assumed, in the spec file): the lifts of  *)
(* the three callees to the invariant (S2N_IMR_CLEAN, S2N_IMR_PSEND,         *)
(* S2N_IMR_RESIZE), the blindness of the invariant of the end of the call to *)
(* the frame of the code between the calls (S2N_IMR_ENV_BLIND_DONE), the    *)
(* blindness of the invariant of the drivers (S2N_IMW_ENV_BLIND_INV) and     *)
(* the end of the table is the end of the handshake (S2N_IMW_IN_DONE).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib.ml";;

(* from the end of the handshake: the state machine is that of TLS 1.3      *)
let S2N_IMR_TAIL_FACTS_TAC =
  SUBGOAL_THEN `val(sm32:int32) = 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `val(sm32:int32) = 2` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`] S2N_IMR_IN_DONE_NIL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`val(sm32:int32)`; `val(ht32:int32)`; `val(mn32:int32)`;
                  `tls_g_tr g`] S2N_IMR_PROGRESS_NOT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sm32 = word 2:int32` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* the entry at the position is the end of the table                         *)
let S2N_IMR_TAIL_DONE_TAC =
  FIRST_X_ASSUM(fun smf ->
    if concl smf = `val(sm32:int32) = 2` then
      (RULE_ASSUM_TAC(fun th ->
         if is_imp(concl th) && lhand(concl th) = concl smf then MP th smf
         else th) THEN
       RULE_ASSUM_TAC(fun th ->
         if concl th = `s2n_rel_progress (val(sm32:int32)) (val(ht32:int32))
                          (val(mn32:int32)) (tls_g_tr g)`
         then REWRITE_RULE[smf] th else th) THEN
       ASSUME_TAC smf)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && has_const_named "LENGTH" (concl th) &&
       has_const_named "tls13_handshake_gcc13_O2" (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN
   `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2 (val(ht32:int32))) =
    APPLICATION_DATA` ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`; `val(ht32:int32)`;
                  `val(mn32:int32)`] S2N_IMW_IN_DONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])];
    ALL_TAC];;

(* no handshake bytes are pending at the end of the handshake, outside the  *)
(* exit classes                                                              *)
let S2N_IMR_TAIL_HB_TAC =
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`] S2N_IMR_DONE_HB) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the blindness of the invariant of the end of the call at the state sn    *)
(* and the heap hv: the fact is labelled lbl                                 *)
let S2N_IMR_BLIND_DONE_TAC (sn:string) (lbl:string) (hv:string) =
  MP_TAC(s2n_imw_spec S2N_IMR_ENV_BLIND_DONE
          ["n",`130960`; "P",imwP; "s",mk_var(sn,`:armstate`);
           "g",`g:tls_ghost`; "h",mk_var(hv,`:H`)]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC lbl)];;

(* the steps to the call of s2n_tls13_secrets_clean: the position test and   *)
(* the entry of the table (offsets 328 to 1504)                              *)
let S2N_IMR_TAIL_STEPS_TAC =
  ARM_STEPS_TAC ex (1--2) THEN ARM_STEPS_TAC ex [3] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (4--5) THEN
  ARM_STEPS_TAC ex (6--7) THEN ARM_STEPS_TAC ex [8] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (9--18);;

(* the lift of s2n_tls13_secrets_clean (the bl at step 18)                   *)
let S2N_IMR_TAIL_CALL1_TAC =
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s18:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s18:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT_TAC "s18" THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `240 <= 130832` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_CLEAN) (s2n_imr_il S2N_IMR_CLEAN) 19 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* s2n_post_handshake_send (the bl at step 23)                               *)
let S2N_IMR_TAIL_CALL2_TAC =
  S2N_IMR_BLIND_DONE_TAC "s19" "blind_done1" "h" THEN
  ARM_STEPS_TAC ex (20--23) THEN
  S2N_IMW_UNBLIND_TAC "blind_done1" S2N_IMW_WENV `s23:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s23:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_PSEND) (s2n_imr_il S2N_IMR_PSEND) 24 THEN
  S2N_IMW_SLOT_FACTS_DROP THEN
  (* the flags byte of handshake.io (not tainted) for the resize *)
  ABBREV_TAC `iofl8:byte = read (memory :> bytes8
                             (word_add conn (word 1908))) s24`;;

(* s2n_stuffer_resize(&handshake.io, 0) (the bl at step 28)                  *)
let S2N_IMR_TAIL_CALL3_TAC =
  S2N_IMR_BLIND_DONE_TAC "s24" "blind_done2" "h'" THEN
  ARM_STEPS_TAC ex (25--28) THEN
  S2N_IMW_UNBLIND_TAC "blind_done2" S2N_IMW_WENV `s28:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) (s28:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_RESIZE)
    (map (vsubst [`h':H`,`h:H`]) (s2n_imr_il S2N_IMR_RESIZE)) 29 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* the epilogue: *blocked = 0, the result 0, the registers restored         *)
let S2N_IMR_TAIL_END_TAC =
  S2N_IMR_BLIND_DONE_TAC "s29" "blind_done3" "h'" THEN
  S2N_IMW_SLOTS_TAC THEN
  ARM_STEPS_TAC ex (30--39) THEN
  S2N_IMW_UNBLIND_TAC "blind_done3" S2N_IMW_WENV `s39:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h':H) (s39:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC];;

(* the postcondition: the outcome done, with the ghost state of the entry    *)
let S2N_IMR_TAIL_FIN_TAC =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h':H`; `g:tls_ghost`; `OcDone`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_imt_done" (concl th) &&
       rand(concl th) = `s39:armstate`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_imt_done] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMR_STEP_DONE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

let S2N_IMR_TAIL_TAC =
  S2N_IMR_START_TAC THEN
  S2N_IMR_TAIL_FACTS_TAC THEN S2N_IMR_TAIL_DONE_TAC THEN
  S2N_IMR_TAIL_HB_TAC THEN
  S2N_IMR_SMBYTE_TAC 20 THEN S2N_IMR_ENTRY_TAC THEN
  S2N_IMW_BLIND_INV_TAC THEN
  S2N_IMR_TAIL_STEPS_TAC THEN
  S2N_IMR_TAIL_CALL1_TAC THEN S2N_IMR_TAIL_CALL2_TAC THEN
  S2N_IMR_TAIL_CALL3_TAC THEN S2N_IMR_TAIL_END_TAC THEN
  S2N_IMR_TAIL_FIN_TAC;;

let S2N_IMR_TAIL = prove(S2N_IMR_TAIL_STMT, S2N_IMR_TAIL_TAC);;
