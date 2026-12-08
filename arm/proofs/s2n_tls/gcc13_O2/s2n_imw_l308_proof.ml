(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TEST OF THE LOOP IN THE WRITE ITERATION OF s2n_negotiate_impl         *)
(* (offsets 308 to 324: the label lemma S2N_IMW_L308 of                      *)
(* s2n_negotiate_impl_write_spec.ml).                                        *)
(*                                                                           *)
(* The code loads the handshake type (X6) and the state machine (X7) of the  *)
(* connection and calls s2n_handshake_is_complete; the iteration ends at the *)
(* top of the loop (offset 84, the handshake is not complete) or at its end  *)
(* (offset 328). The registers X6 and X7 are live across the call (the       *)
(* callee writes only X0 to X5): the proof uses the statement with X6 and X7 *)
(* kept (s2n_handshake_is_complete_x67_spec.ml). The state machine is TLS    *)
(* 1.3 (2) and the connection flag deserialized_conn is clear (the           *)
(* invariant), so that the result is 1 exactly when the entry at the message *)
(* number of the row of the handshake type is APPLICATION_DATA, which is     *)
(* tls_in_done of the ghost state (S2N_IMW_IN_DONE).                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_x67_spec.ml";;

let S2N_IMW_L308_BIT1 = prove
 (`bit 0 (word_zx (word 1:int64):int32)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMW_L308_BIT0 = prove
 (`~bit 0 (word_zx (word 0:int64):int32)`, CONV_TAC WORD_REDUCE_CONV);;

let s2n_imw_l308_at (s:string) (tm:term) =
  vsubst [mk_var(s,`:armstate`),`s:armstate`] tm;;

(* the part after the branch (the state s6): the invariant of the absorbed   *)
(* state at the new state, the heap, the registers, and the disjunct of the  *)
(* postcondition for the end of the handshake (donep) or the top of the loop *)

let S2N_IMW_L308_FIN_TAC (donep:bool) =
  let at = s2n_imw_l308_at "s6" in
  let ht_eq = at `read (memory :> bytes32 (word_add conn (word 2028))) s =
                  word t0`
  and mn_eq = at `read (memory :> bytes32 (word_add conn (word 2032))) s =
                  word (m0 + 1)`
  and sm_eq = at `read (memory :> bytes32 (word_add conn (word 2060))) s =
                  word 2` in
  let done_tm =
   `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg gD` in
  let case_tm = if donep then done_tm else mk_neg done_tm in
  (* the iff of the end of the table in the form of the registers *)
  FIRST_X_ASSUM(fun th ->
    if is_iff(concl th) && has_const_named "EL" (concl th)
    then MP_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun e -> if concl e = ht_eq then REWRITE_TAC[e] else NO_TAC) THEN
  FIRST_ASSUM(fun e -> if concl e = mn_eq then REWRITE_TAC[e] else NO_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_handshake_is_complete_gcc13_O2 (word 2) hs12 sm12
      (val (word t0:int32)) (val (word (m0 + 1):int32)) <=>
    tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg gD`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2] THEN
    FIRST_ASSUM(fun th ->
      if is_iff(concl th) && has_const_named "EL" (concl th)
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  (* the next instruction *)
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read PC s6` then MP_TAC th
    else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if is_iff(concl c) &&
       has_const_named "s2n_handshake_is_complete_gcc13_O2" (concl c)
    then REWRITE_TAC[c] else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if concl c = case_tm then REWRITE_TAC[c] else NO_TAC) THEN
  REWRITE_TAC[S2N_IMW_L308_BIT1; S2N_IMW_L308_BIT0] THEN DISCH_TAC THEN
  (* the invariant, the heap and the measure at the new state *)
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s6:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h2:H) (s6:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_drv_measure conn gD (s6:armstate) < n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e -> if concl e = mn_eq then REWRITE_TAC[e] else NO_TAC)
      THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp gD) +
                     (32 - val(word(m0 + 1):int32)) < n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`h2:H`; `gD:tls_ghost`] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[s2n_drv_head] THEN
  REPEAT CONJ_TAC THEN (FIRST [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (if donep then DISJ2_TAC else DISJ1_TAC) THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun e -> if concl e = ht_eq then REWRITE_TAC[e] else NO_TAC)
      THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun e -> if concl e = sm_eq then REWRITE_TAC[e] else NO_TAC)
      THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `read X0 s6`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun c ->
      if is_iff(concl c) &&
         has_const_named "s2n_handshake_is_complete_gcc13_O2" (concl c)
      then REWRITE_TAC[c] else NO_TAC) THEN
    FIRST_ASSUM(fun c -> if concl c = case_tm then REWRITE_TAC[c] else NO_TAC)
      THEN
    CONV_TAC WORD_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_IMW_L308_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMW_FACTS_TAC THEN S2N_IMW_ENV12_TAC THEN
  S2N_IMW_FLAG20_TAC THEN
  (* facts about s0 are lost by the simulation: the numeric form of the     *)
  (* measure, the bound of the message number, the blindness of the         *)
  (* invariant                                                              *)
  SUBGOAL_THEN
   `32 * LENGTH(tls_g_inp gD) + (32 - val(word(m0 + 1):int32)) < n`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn gD (s0:armstate) < n`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word (m0 + 1)` then REWRITE_TAC[e] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(m0 + 1):int32) < 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `val(read (memory :> bytes32 (word_add conn (word 2032)))
                         s0) < 30`
      then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word (m0 + 1)` then REWRITE_TAC[e] else NO_TAC) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`gD:tls_ghost`;
           "h",`h2:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")] THEN
  ARM_STEPS_TAC ex (1--4) THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `read (memory :> bytes32 conn) s`;
     `read (memory :> bytes32 (word_add conn (word 2060))) s`;
     `read (memory :> bytes32 (word_add conn (word 2028))) s`;
     `read (memory :> bytes32 (word_add conn (word 2032))) s`;
     `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`;
     `read X6 s`; `read X7 s`] 5 THEN
  (* the end of the table is the end of the handshake (IN_DONE), with the   *)
  (* facts of the position of the invariant                                 *)
  SUBGOAL_THEN
   `val(read (memory :> bytes32 (word_add conn (word 2060))) s5:int32) = 2`
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_fl gD = []` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if has_const_named "tls_wr_shape" (concl th)
      then MP_TAC(REWRITE_RULE[tls_wr_shape] th) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EL (val(read (memory :> bytes32 (word_add conn (word 2032))) s5:int32))
       (tls13_handshake_row_gcc13_O2
         (val(read (memory :> bytes32 (word_add conn (word 2028))) s5:int32)))
    = APPLICATION_DATA <=>
    tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg gD`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_IN_DONE THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      W(fun g ->
        let th = s2n_imw_asm_of
         `val (read (memory :> bytes32 (word_add conn (word 2060))) s5) = 2 ==>
          val (read (memory :> bytes32 (word_add conn (word 2028))) s5) = 35 \/
          val (read (memory :> bytes32 (word_add conn (word 2028))) s5) = 51`
         g in
        MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
      W(fun g ->
        let th = s2n_imw_asm_of
         `val (read (memory :> bytes32 (word_add conn (word 2060))) s5) = 2 ==>
          ~(tls13_handshake_gcc13_O2
              (val (read (memory :> bytes32 (word_add conn (word 2028))) s5))
            = []) /\
          val (read (memory :> bytes32 (word_add conn (word 2032))) s5) <
          LENGTH (tls13_handshake_gcc13_O2
                   (val (read (memory :> bytes32
                              (word_add conn (word 2028))) s5)))` g in
        MP_TAC(MATCH_MP th
          (s2n_imw_asm_of
           `val(read (memory :> bytes32 (word_add conn (word 2060))) s5:int32)
            = 2` g)) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[]);
      W(fun g ->
        let th = s2n_imw_asm_of
         `s2n_rel_progress
            (val (read (memory :> bytes32 (word_add conn (word 2060))) s5))
            (val (read (memory :> bytes32 (word_add conn (word 2028))) s5))
            (val (read (memory :> bytes32 (word_add conn (word 2032))) s5))
            (tls_g_tr gD)` g in
        MP_TAC th THEN
        FIRST_ASSUM(fun e ->
          if concl e = `val(read (memory :> bytes32 (word_add conn
                           (word 2060))) s5:int32) = 2`
          then REWRITE_TAC[e] else NO_TAC) THEN
        DISCH_THEN ACCEPT_TAC)];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg gD` THENL
   [ARM_STEPS_TAC ex [6] THEN S2N_IMW_L308_FIN_TAC true;
    ARM_STEPS_TAC ex [6] THEN S2N_IMW_L308_FIN_TAC false];;

let S2N_IMW_L308 = prove(S2N_IMW_L308_STMT, S2N_IMW_L308_TAC);;
