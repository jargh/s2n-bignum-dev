(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ERROR EXIT OF THE WRITE ITERATION OF s2n_negotiate_impl (offsets 1040 *)
(* to 1076 and 656 to 692: the label lemma S2N_IMW_L1040 of                 *)
(* s2n_negotiate_impl_write_spec.ml).                                        *)
(*                                                                           *)
(* The code reads the error code s2n_errno (through __tls_get_addr) and asks *)
(* s2n_error_get_type for its type. A code of the type "blocked" (3: the I/O *)
(* callback blocked inside s2n_handshake_message_send) is passed to          *)
(* s2n_set_blocked_error_from_errno (which changes nothing for the code      *)
(* S2N_ERR_IO_BLOCKED) and the function returns -1 after restoring the       *)
(* registers: the outcome "blocked on write" of the drivers, with the state  *)
(* of the entry (the parts of the invariant that the blocked outcome keeps   *)
(* are s2n_imw_bpost, kept by the blindness lemma: the pass wrote only the   *)
(* stack, the thread-local block, *blocked and errno). Any other type ends   *)
(* the proof at offset 1076, the claim of s2n_drv_wfail: the type of the     *)
(* code is not blocked, as the statement of the exit says.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_blocked_error_from_errno_spec.ml";;

let S2N_IMW_BLOCKED_IO = prove
 (`s2n_drv_blocked_type (word 201326592)`,
  REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMW_L1040_ZX1 = prove
 (`word_zx (word 201326592:int64):int32 = word 201326592`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMW_L1040_ZX2 = prove
 (`word_zx (word 201326592:int32):int64 = word 201326592`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMW_L1040_NE1 = prove
 (`~(word 201326592:int32 = word 201326593)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMW_L1040_NE2 = prove
 (`~(word 201326592:int32 = word 201326594)`, CONV_TAC WORD_REDUCE_CONV);;

(* the start, with the two cases of the precondition: an error of another   *)
(* type (the continuation of the pass at 1076) and a blocked error          *)

let S2N_IMW_L1040_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `e32:int32`
    `read (memory :> bytes32 (word_add tlsb (word 32)))` THEN
  REWRITE_TAC[s2n_imw_regs] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC THEN S2N_IMW_ENV_GOT_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "s2n_imw_bpost" (concl th)
    then DISJ_CASES_TAC th else NO_TAC);;

(* the error code is read: the first steps and the call of the type          *)
let S2N_IMW_L1040_ERRNO_TAC =
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (2--3) THEN
  S2N_PLT_TAC ex 3 THEN S2N_CALL_TAC "tls_errno" ex [`read X30 s`] 8 THEN
  ARM_STEPS_TAC ex (9--12);;

let S2N_IMW_L1040_W0_TAC (c:term) =
  SUBGOAL_THEN (mk_eq(`read W0 s12`,c)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC];;

(* case A: the type is not blocked, continue at 1076 (s2n_drv_wfail)        *)
let S2N_IMW_L1040_A_TAC =
  S2N_IMW_L1040_ERRNO_TAC THEN S2N_IMW_L1040_W0_TAC `e32:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`e32:int32`; `pc:num`; `read X30 s`] 13 THEN
  ARM_STEPS_TAC ex (14--15) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    has_const_named "s2n_drv_blocked_type" (concl th) &&
    is_conj(concl th))) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read PC s15` then
      ASSUME_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                              S2N_IMW_ERRT32] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read PC s15` then
      MP_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if concl c = `~s2n_drv_blocked_type e32` then REWRITE_TAC[c]
    else NO_TAC) THEN
  DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ1_TAC THEN REWRITE_TAC[s2n_drv_wfail] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[];;

(* the facts that the callee s2n_set_blocked_error_from_errno asks for of    *)
(* the byte of the connection that it may set (the flag paused of the        *)
(* handshake) and the other regions                                          *)
let S2N_IMW_L1040_PAUSED_TAC =
  SUBGOAL_THEN
   `nonoverlapping (blocked:int64,4) (word_add conn (word 2056),1)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN
    MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1) (word pc:int64,libs2n_size)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1)
                   (tlsb:int64,libs2n_tls_size)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add conn (word 2056),1)
      (word_sub (word_sub stackpointer (word 128)) (word 32):int64,32)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMW_NONOV_SYM THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC
     `(word_sub stackpointer (word(sk + 130960)):int64,sk + 130960)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[WORD_RULE
        `word_sub (word_sub sp (word 128)) (word 32):int64 =
         word_sub sp (word 160)`] THEN
      MATCH_MP_TAC S2N_IMW_G_CONTAINED_SUB THEN
      REPEAT CONJ_TAC THEN
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      S2N_IMW_ARITH_FROM [`sk + 130960 <= val(stackpointer:int64)`];
      MATCH_MP_TAC S2N_IMW_CONN_BYTE_NONOV THEN
      CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC];;

(* case B: the type is blocked: s2n_set_blocked_error_from_errno and the     *)
(* return -1                                                                 *)
let S2N_IMW_L1040_B_TAC =
  S2N_IMW_APART_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_exists(concl th) && has_const_named "s2n_imw_bpost" (concl th))) THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_BPOST
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`gc:tls_ghost`;
           "h",`h2:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_bp")] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `e32:int32`)) THEN
  S2N_IMW_L1040_ERRNO_TAC THEN
  MAP_EVERY ASSUME_TAC [S2N_IMW_L1040_ZX1; S2N_IMW_L1040_ZX2] THEN
  S2N_IMW_L1040_W0_TAC `word 201326592:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`word 201326592:int32`; `pc:num`; `read X30 s`] 13 THEN
  ARM_STEPS_TAC ex (14--18) THEN
  S2N_IMW_L1040_PAUSED_TAC THEN
  MAP_EVERY ASSUME_TAC [S2N_IMW_L1040_NE1; S2N_IMW_L1040_NE2] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `blocked:int64`; `word 201326592:int32`;
     `read (memory :> bytes8 (word_add conn (word 2056))) s`; `pc:num`;
     `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] 19 THEN
  S2N_IMW_SLOTS_TAC THEN ARM_STEPS_TAC ex (20--28) THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_bp" S2N_IMW_WENV `s28:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h2:H) (s28:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h2:H`; `gc:tls_ghost`; `OcBlockedWrite`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_imw_bpost" (concl th) &&
       rand(concl th) = `s28:armstate`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_imw_bpost] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN ASM_REWRITE_TAC[];;

let S2N_IMW_L1040_TAC =
  S2N_IMW_L1040_START_TAC THENL
   [S2N_IMW_L1040_A_TAC; S2N_IMW_L1040_B_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_IMW_L1040 = prove(S2N_IMW_L1040_STMT, S2N_IMW_L1040_TAC);;
