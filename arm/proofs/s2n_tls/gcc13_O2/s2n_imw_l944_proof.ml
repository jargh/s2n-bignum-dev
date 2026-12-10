(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE STATE AFTER THE SEND OF THE MESSAGE IN THE WRITE ITERATION OF         *)
(* s2n_negotiate_impl (offsets 944 to 972: the label lemma S2N_IMW_L944 of   *)
(* s2n_negotiate_impl_write_spec.ml).                                        *)
(*                                                                           *)
(* s2n_handshake_message_send returned 0 (the test at 944 is not taken): the *)
(* code reports the timing checkpoint of the message to the subscriber of    *)
(* the configuration (s2n_event_checkpoint_send: the callback of the         *)
(* configuration is NULL, by the invariant, so that it returns 0 and writes  *)
(* only its stack frame), and goes on at offset 972, the tail of the         *)
(* iteration (the label lemma S2N_IMW_L972: the transcript update, the       *)
(* wipes of out and handshake.io, the secrets and the key schedule, the     *)
(* advance of the message number). Its three outcomes are those of the post  *)
(* of the iteration: the loop test (S2N_IMW_L308 for the absorbed ghost      *)
(* state), the error exit (S2N_IMW_L1040: the environment (code and tables)  *)
(* is kept by the whole frame of the iteration, S2N_IMW_ENV_BLIND_ENV), and  *)
(* the failures of the secrets and the key schedule updates, the sites 1012  *)
(* and 1024 of s2n_drv_ufail, whose failed step from the ghost state of the  *)
(* entry follows from the one from the state of the tail (S2N_IMW_REL_STEP). *)
(*                                                                           *)
(* The label lemma S2N_IMW_L972 has the handshake bytes of the client beyond *)
(* the trace as a hypothesis (tls_g_hb gS = []: the wipe of handshake.io     *)
(* leaves it empty). tls_head_ok gives it with a message in flight unless    *)
(* the bytes read and sent are in an exit class: the proof sets that case    *)
(* apart at the entry (the escape disjunct of the postcondition, from the    *)
(* step of the entry ghost state to the state of the flight, as the lemma    *)
(* S2N_IMW_L176 does for the entry of the iteration).                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;

(* the handshake bytes of the client beyond the trace are none at a state    *)
(* with a message in flight, outside the exit classes (tls_head_ok has them *)
(* only for a reader or an exit class; a state with something in flight is   *)
(* not a reader)                                                             *)
let S2N_IMW_L944_HB_ABS = prove
 (`!(b:bool) (x:bool) (ex:bool) (fl:tls_ev list) (e:tls_ev).
    fl = [e] /\ (~b ==> (fl = [] /\ x) \/ ex) /\ ~ex ==> b`,
  MESON_TAC[NOT_CONS_NIL]);;

let S2N_IMW_L944_HB_OF_HEAD = prove
 (`!P cfg (g:tls_ghost) (e:tls_ev).
     tls_head_ok P cfg g /\ tls_g_fl g = [e] /\
     ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
     ==> tls_g_hb g = []`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_head_ok; tls_srv_reads; tls_g_hb; tls_hb] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "imp"))
    (CONJUNCTS_THEN2 (LABEL_TAC "fl") (LABEL_TAC "nex"))) THEN
  USE_THEN "imp" (fun imp ->
  USE_THEN "fl" (fun fl ->
  USE_THEN "nex" (fun nex ->
    ACCEPT_TAC(MATCH_MP S2N_IMW_L944_HB_ABS (CONJ fl (CONJ imp nex)))))));;

(* the exit class of the bytes read and sent at the state of the flight: the *)
(* escape disjunct of the postcondition, at the entry state: the step of the *)
(* entry ghost state g to gS (what is sent grows) with the exit class        *)
let S2N_IMW_L944_EXIT_TAC =
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[s2n_drv_escape] THEN EXISTS_TAC `gS:tls_ghost` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TLS_STEP_ADV; tls_oc_post] THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMW_REL_ADV THEN MATCH_MP_TAC S2N_IMW_MID_REL THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[]];;

(* the split on the exit class, and the handshake bytes outside it *)
let S2N_IMW_L944_SPLIT_TAC =
  ASM_CASES_TAC `tls_srv_exit (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps)
                   cfg (tls_g_R gS) (tls_g_S gS)` THENL
   [S2N_IMW_L944_EXIT_TAC;
    W(fun (asl,w) ->
      let ths = map snd asl in
      let is_app name c =
        try fst(dest_const(fst(strip_comb c))) = name
        with Failure _ -> false in
      let hd = find (fun th -> is_app "tls_head_ok" (concl th) &&
                               rand(concl th) = `gS:tls_ghost`) ths
      and fl = find (fun th -> concl th = `tls_g_fl gS = [e:tls_ev]`) ths
      and nx = find (fun th -> is_neg(concl th) &&
                      is_app "tls_srv_exit" (dest_neg(concl th))) ths in
      ASSUME_TAC(MATCH_MP S2N_IMW_L944_HB_OF_HEAD (CONJ hd (CONJ fl nx))))];;

(* the cursors of handshake.io are equal at the entry (the precondition of   *)
(* the label 972 has it): a ghost for their value, so that the two reads are *)
(* kept by the call of the checkpoint as reads of the same value             *)
let S2N_IMW_L944_CURSORS_TAC =
  SUBGOAL_THEN
   `?w:int32. read (memory :> bytes32 (word_add (conn:int64) (word 1896)))
                (s0:armstate) = w /\
              read (memory :> bytes32 (word_add conn (word 1900))) s0 = w`
   (X_CHOOSE_THEN `wcv:int32` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `read (memory :> bytes32 (word_add (conn:int64) (word 1900)))
                  (s0:armstate)` THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;

(* the start: the facts of the invariant, the configuration pointer          *)
(* (abbreviated: the facts about it do not depend on the state), the table   *)
(* of imports and the contract of the clock, the blindness of the invariant  *)
(* and of the environment at the entry, the measure in numeric form          *)
let S2N_IMW_L944_PRE_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMW_FACTS_TAC THEN
  S2N_IMW_L944_SPLIT_TAC THEN
  S2N_IMW_L944_CURSORS_TAC THEN S2N_IMW_CONFIG_TAC THEN
  ABBREV_TAC
   `cfgp:int64 = read (memory :> bytes64 (word_add conn (word 8))) s0` THEN
  S2N_IMW_GOT_CLOCK_TAC THEN S2N_IMW_CLOCK_TAC THEN S2N_IMW_APART_TAC THEN
  S2N_IMW_ENV_ASSUME_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes32 (word_add conn (word 92))) s0 =
                   word 0`
    then ASSUME_TAC(MATCH_MP S2N_IMW_BYTE_OF_WORD0 th) else NO_TAC) THEN
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp gS) + (32 - val(word m0:int32)) = n`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_drv_measure conn gS (s0:armstate) = n`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s0 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_INV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`gS:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_inv")] THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_ENV
          ["n",`130960`; "P",imwP; "s",`s0:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_env")] THEN
  ARM_STEPS_TAC ex (1--2) THEN ARM_STEPS_TAC ex [3] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (4--6);;

(* the call of the checkpoint with the callback of the configuration NULL   *)
let S2N_IMW_L944_CKPT_TAC =
  SUBGOAL_THEN `~(word_add (word pc) (word 767104):int64 = word 0)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_WORD_NONNULL_ADD THEN CONJ_TAC THENL
     [S2N_IMW_ARITH_FROM [`pc + 846976 <= 2 EXP 64`]; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (conn:int64,4280)
      (word_sub (word_sub stackpointer (word 128)) (word 336):int64,336)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (cfgp:int64,552)
      (word_sub (word_sub stackpointer (word 128)) (word 336):int64,336)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(cfgp:int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONNULL_MOD THEN EXISTS_TAC `552` THEN
    CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (W2 :> bottom_16 :> bottom_8) s6 = word 0:byte`
    ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32;
                bottom_16; bottom_8; bottomhalf; READ_SUBWORD; DIMINDEX_16;
                DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `read X1 s`; `word 0:byte`; `cfgp:int64`; `word 0:int64`;
     `read (memory :> bytes64
        (word_add cfgp (word s2n_config__subscriber))) s`;
     `pc:num`; `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`;
     `tlsb:int64`; `imp "clock_gettime":int64`; `eloc:int64`; `ea:int64`;
     `el:num`; `ev:num`; `blocked:int64`; `4`] 7;;

(* the failed step from the ghost state of the entry, from the one from the *)
(* state of the tail                                                         *)
let S2N_IMW_L944_STEP_TAC =
  SUBGOAL_THEN
   `tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg fair_r
      fair_w g g' OcFailed` ASSUME_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                  `g:tls_ghost`; `gS:tls_ghost`; `g':tls_ghost`; `OcFailed`]
                 S2N_IMW_REL_STEP) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMW_MID_REL THEN FIRST_ASSUM ACCEPT_TAC;
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let s2n_imw_l944_l972_il = s2n_imw_ilist S2N_IMW_L972 ["P",imwP];;

(* the message number after the tail: the next entry of the row, which the   *)
(* image advances to (it skips the change_cipher_spec record of the client)  *)
let s2n_imw_l944_l308_il =
  s2n_imw_ilist S2N_IMW_L308
   ["P",imwP; "gD",`s2n_imw_done gS`; "h2",`h2:H`;
    "m1",`s2n_advance_message_next_gcc13_O2 (word 2) (word 0)
            (val(word t0:int32)) (val(word m0:int32))`];;

let s2n_imw_l944_l1040_il = s2n_imw_ilist S2N_IMW_L1040 ["P",imwP];;

(* the invariant is that of the loop test for the absorbed state *)
let S2N_IMW_L944_A_TAC =
  SUBGOAL_THEN
   `tls_cont (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g
       (s2n_imw_done gS) /\
    tls_wr_shape (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) g
       (s2n_imw_done gS)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_MID_CONT THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,w) ->
        let inv = snd(find (fun (_,th) ->
          has_const_named "s2n_drv_inv" (concl th) &&
          rand(concl th) = `s9:armstate`) asl) in
        ACCEPT_TAC(el 0 (CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv))));
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L308) s2n_imw_l944_l308_il 10;;

(* the error exit: the environment is kept by the frame of the iteration *)
let S2N_IMW_L944_B_TAC =
  S2N_IMW_UNBLIND2_TAC "blind_env8" S2N_IMW_WFULL `s8:armstate`
    `s9:armstate` THEN
  S2N_IMW_L944_STEP_TAC THEN
  SUBGOAL_THEN
   `?g'. tls_step (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg
           fair_r fair_w g g' OcFailed /\
         inpf (read (memory :> bytes(io,iol)) s9) = tls_g_inp g' /\
         outpf (read (memory :> bytes(io,iol)) s9) = tls_g_S g'`
   ASSUME_TAC THENL
   [EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_IMW_T_SUB_TAC (ex,S2N_IMW_L1040) s2n_imw_l944_l1040_il 10;;

(* the failures of the secrets and key schedule updates *)
let S2N_IMW_L944_C_TAC (off:int) =
  S2N_IMW_L944_STEP_TAC THEN
  S2N_IMW_G_FINAL_TAC `s9:armstate` THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN REWRITE_TAC[s2n_drv_ufail] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC (if off = 1012 then `s2n_negotiate_impl + 1012`
                else `s2n_negotiate_impl + 1024`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[s2n_drv_ufail_sites; MEM] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_IMW_NORM_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      ASM_REWRITE_TAC[]];
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[]];;

let S2N_IMW_L944_TAIL_TAC =
  ARM_STEPS_TAC ex [8] THEN S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s8:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s8:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_drv_measure conn gS (s8:armstate) = n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e ->
      if concl e = `read (memory :> bytes32 (word_add conn (word 2032))) s8 =
                    word m0` then REWRITE_TAC[e] else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp gS) + (32 - val(word m0:int32)) = n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s8:armstate`) asl) in
    ASSUME_TAC(el 0 (CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv)))) THEN
  (* the environment is kept by the frame so far: blindness at the state of *)
  (* the tail, for the frame of the tail                                     *)
  S2N_IMW_UNBLIND2_TAC "blind_env" S2N_IMW_WFULL `s0:armstate`
    `s8:armstate` THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_ENV
          ["n",`130960`; "P",imwP; "s",`s8:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_env8")] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add (conn:int64) (word 1896)))
      (s8:armstate) =
    read (memory :> bytes32 (word_add conn (word 1900))) s8`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  S2N_IMW_T_CONT_TAC (ex,S2N_IMW_L972) s2n_imw_l944_l972_il 9 THEN
  (FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
     has_const_named "s2n_drv_blocked_type" (concl th) && is_conj(concl th) &&
     lhand(concl th) = `read (memory :> bytes(ea,el)) s9 = ev`)) THENL
   [S2N_IMW_L944_A_TAC;
    S2N_IMW_L944_B_TAC;
    S2N_IMW_L944_C_TAC 1012;
    S2N_IMW_L944_C_TAC 1024]);;

let S2N_IMW_L944_TAC =
  S2N_IMW_L944_PRE_TAC THEN S2N_IMW_L944_CKPT_TAC THEN
  S2N_IMW_L944_TAIL_TAC;;

let S2N_IMW_L944 = prove(S2N_IMW_L944_STMT, S2N_IMW_L944_TAC);;
