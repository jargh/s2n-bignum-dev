(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PROOF OF THE WRITE ITERATION OF s2n_negotiate_impl                    *)
(* (S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT of s2n_negotiate_impl_spec.ml).   *)
(*                                                                           *)
(* The part of the iteration that this file proves is the one before the     *)
(* call of s2n_flush (offsets 84 to 172 of s2n_negotiate_impl: the test of   *)
(* the end of the table, the entry of the table at the position, errno and   *)
(* s2n_errno cleared), the call of s2n_flush through its lift                *)
(* (S2N_IMW_FLUSH, the fair variant of the flush of the drivers) and its     *)
(* three outcomes:                                                           *)
(*   - the flush returned 0: the rest of the iteration (offsets 176 to the   *)
(*     end) is the label lemma S2N_IMW_L176, applied at the return;          *)
(*   - the flush failed with the outcome "blocked on write" or "failed"      *)
(*     (the postcondition s2n_drv_post of the lift): the function restores   *)
(*     the callee-saved registers and returns -1, the postcondition at the   *)
(*     return is that of the lift (for the blocked outcome the parts of the  *)
(*     invariant that the epilogue and the saved registers do not touch, by  *)
(*     the blindness lemma S2N_IMW_ENV_BLIND_BPOST).                         *)
(* The lemmas that it uses are assumed in s2n_negotiate_impl_write_spec.ml,  *)
(* their proofs are in s2n_imw_l*_proof.ml or belong to their owners.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;

let s2n_imw_flush_lits =
  `[(word_sub stackpointer (word(sk + 130960)):int64),sk + 130832;
    (tlsb:int64),libs2n_tls_size; (blocked:int64),4; (io:int64),iol;
    (eloc:int64),4]`;;

let s2n_imw_flush_il = s2n_imw_ilist S2N_IMW_FLUSH
  ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
   "P",imwP;
   "ht",`read (memory :> bytes32 (word_add conn (word 2028))) s`;
   "mn",`read (memory :> bytes32 (word_add conn (word 2032))) s`;
   "sm",`read (memory :> bytes32 (word_add conn (word 2060))) s`];;

let s2n_imw_l176_il = s2n_imw_ilist S2N_IMW_L176
  ["P",imwP;
   "gF",`s2n_imw_flushed (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g`;
   "t0",`val(ht32:int32)`; "m0",`val(mn32:int32)`];;

(* the handshake is not complete at a position where this side writes: the *)
(* premise of the lift of s2n_flush (S2N_IMW_NFIN_SW)                       *)
let S2N_IMW_WRITE_NFIN_TAC =
  SUBGOAL_THEN `val(sm32:int32) = 2` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `sm32 = word 2:int32` then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let sm = find (fun c -> c = `val(sm32:int32) = 2`) in
    let absth = find (fun c ->
      c = `tls_inv_abs
             (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g`)
    and tdisj = MP (find (fun c ->
      c = `val(sm32:int32) = 2
           ==> val(ht32:int32) = 35 \/ val ht32 = 51`)) sm
    and lenth = CONJUNCT2 (MP (find (fun c ->
      c = `val(sm32:int32) = 2
           ==> ~(tls13_handshake_gcc13_O2 (val(ht32:int32)) = []) /\
               val(mn32:int32) < LENGTH(tls13_handshake_gcc13_O2 (val ht32))`))
      sm)
    and relp = REWRITE_RULE[sm] (find (fun c ->
      c = `s2n_rel_progress (val(sm32:int32)) (val(ht32:int32))
             (val(mn32:int32)) (tls_g_tr g)`))
    and wr = find (fun c -> c = `tls13_sm_writer_gcc13_O2 i = 83`)
    and ieq = find (fun c ->
      c = `EL (val(mn32:int32))
              (tls13_handshake_row_gcc13_O2 (val(ht32:int32))) = i`) in
    let wr' = REWRITE_RULE[SYM ieq] wr in
    let th = MP (SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`;
                        `val(ht32:int32)`; `val(mn32:int32)`] S2N_IMW_NFIN_SW)
                (end_itlist CONJ [absth; tdisj; lenth; relp; wr']) in
    ASSUME_TAC th);;

let S2N_IMW_WRITE_PRE_TAC =
  S2N_IMW_START_TAC THEN S2N_IMW_IDX_TAC THEN S2N_IMW_WRITE_NFIN_TAC THEN
  S2N_IMW_PHASE1_TAC THEN
  ARM_STEPS_TAC ex (18--19) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (20--22) THEN
  S2N_PLT_TAC ex 22 THEN S2N_CALL_TAC "tls_errno" ex [`read X30 s`] 27 THEN
  ARM_STEPS_TAC ex (28--32) THEN
  S2N_IMW_BLIND_INV_TAC THEN ARM_STEPS_TAC ex [33] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s33:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s33:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMW_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `128 + cbw <= 130832` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imw_flush_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMW_FLUSH) s2n_imw_flush_il 34 THEN
  S2N_IMW_SLOT_FACTS_DROP;;

(* s2n_flush returned 0: the rest of the iteration is the label lemma L176 *)
let S2N_IMW_WRITE_SUCC_TAC =
  SUBGOAL_THEN
   `val(ht32:int32) < 4294967296 /\ val(mn32:int32) < 4294967296`
   ASSUME_TAC THENL
   [CONJ_TAC THEN MP_TAC(ISPEC `ht32:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `mn32:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_imw_rel g (s2n_imw_flushed
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_imw_flushed] THEN MATCH_MP_TAC S2N_IMW_REL_WITH_S THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (ISPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`]
                           S2N_IMW_REL_REFL) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC (ISPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`]
                           S2N_IMW_S_PREFIX_WIRE) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_drv_measure conn (s2n_imw_flushed
      (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g)
      (s34:armstate) = n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure; s2n_imw_flushed; S2N_IMW_WITH_S_FIELDS] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L176) s2n_imw_l176_il 35;;

(* s2n_flush failed (the outcome oc of the lift): return -1 after the       *)
(* epilogue, with the postcondition of the lift at the final state          *)
let S2N_IMW_WRITE_FAIL_TAC (oct:term) =
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_eq(`oc:tls_oc`,oct) then SUBST_ALL_TAC th
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_drv_post" (concl th)
    then MP_TAC(REWRITE_RULE[s2n_drv_post; distinctness "tls_oc"] th)
    else NO_TAC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (if oct = `OcBlockedWrite` then
     MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_BPOST
              ["n",`130960`; "P",imwP; "s",`s34:armstate`;
               "g",`gc:tls_ghost`]) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[s2n_imw_bpost] THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_THEN(LABEL_TAC "blind_bp")]
   else ALL_TAC) THEN
  S2N_IMW_SLOTS_TAC THEN ARM_STEPS_TAC ex (35--44) THEN
  (if oct = `OcBlockedWrite` then
     S2N_IMW_UNBLIND_TAC "blind_bp" S2N_IMW_WENV `s44:armstate`
   else ALL_TAC) THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s44:armstate)`
    ASSUME_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:H`; `gc:tls_ghost`; oct] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  (if oct = `OcBlockedWrite` then
     FIRST_X_ASSUM(fun th ->
       if has_const_named "s2n_imw_bpost" (concl th) &&
          rand(concl th) = `s44:armstate`
       then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_imw_bpost] th))
       else NO_TAC)
   else ALL_TAC) THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN ASM_REWRITE_TAC[];;

let S2N_IMW_WRITE_TAC =
  S2N_IMW_WRITE_PRE_TAC THENL
   [S2N_IMW_WRITE_SUCC_TAC;
    S2N_IMW_WRITE_FAIL_TAC `OcBlockedWrite`;
    S2N_IMW_WRITE_FAIL_TAC `OcFailed`];;

let S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2 =
  prove(S2N_NEGOTIATE_IMPL_WRITE_GCC13_O2_STMT, S2N_IMW_WRITE_TAC);;
