(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_is_trial_decryption_allowed_       *)
(* spec.ml: the NULL connection, then the two comparisons (of the state of   *)
(* early data with 4 and of the low byte of w1 with 23), whose CSETs and TST *)
(* are resolved by splitting on them (S2N_EDTDA_STATE_RULE_TAC rewrites the  *)
(* facts about the states with the cases), the test of the mode, and the     *)
(* call of s2n_conn_get_current_message_type, whose result is compared with  *)
(* APPLICATION_DATA (S2N_EDTDA_RESULT, with the bound of the message types   *)
(* S2N_EDTDA_TYPE_BOUND as in s2n_is_hello_retry_message_proof.ml). The      *)
(* byte u is the low byte of the ghost x1 of X1, as in                       *)
(* s2n_stuffer_write_uint8_proof.ml.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_trial_decryption_allowed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_early_data_is_trial_decryption_allowed"];;

(* ------------------------------------------------------------------------- *)
(* The comparisons, the bound of the message types, the result of the CMP    *)
(* and CSET after the call, and the rewriting of the facts about the states  *)
(* with the case assumptions ths.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EDTDA_EQ4 = prove
 (`!eds:int32. val(word_sub (word_zx(word_zx eds:int64):int32) (word 4)) = 0
               <=> eds = word 4`,
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]);;

let S2N_EDTDA_EQ23 = prove
 (`!x1:int64.
     val(word_sub (word_zx(word_zx (word_and (word_zx x1) (word 255):int32)
                     :int64):int32) (word 23)) = 0
     <=> word_zx(word_zx x1:int32):byte = word 23`,
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  CONV_TAC WORD_BLAST);;

let S2N_EDTDA_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_EDTDA_RESULT = prove
 (`!e. e < 2 EXP 32
       ==> word_zx(word_zx(word_zx
            (if val(word_sub (word_zx (word e:int64):int32) (word 20)) = 0
             then word 0 else word 1:int32):int64):int32):int64 =
           (if ~(e = 20) then word 1 else word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `word_zx (word e:int64):int32 = word 20 <=> e = 20`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
                DIMINDEX_64] THEN
    SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;

let S2N_EDTDA_STATE_RULE_TAC ths =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_var t && type_of t = `:armstate`))
           (concl th)
    then CONV_RULE(DEPTH_CONV WORD_RED_CONV)
          (REWRITE_RULE([S2N_EDTDA_EQ4; S2N_EDTDA_EQ23] @ ths) th)
    else th) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_var t && type_of t = `:armstate`))
           (concl th)
    then CONV_RULE(DEPTH_CONV WORD_RED_CONV)
          (REWRITE_RULE[ARITH_EQ; WORD_AND_0; VAL_WORD_0] th)
    else th) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_var t && type_of t = `:armstate`))
           (concl th)
    then REWRITE_RULE[ARITH_EQ] th else th);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_EXEC in
  let mtype = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `u:byte`; `eds:int32`; `mode:int32`;
    `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn: the result 0 *)
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `u:byte = word_zx(word_zx (x1:int64):int32)`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--10) THEN
  ASM_CASES_TAC `eds:int32 = word 4` THENL
   [ALL_TAC;
    (* Not rejected: the result 0 *)
    FIRST_ASSUM(fun c -> if concl c = `~(eds:int32 = word 4)`
      then S2N_EDTDA_STATE_RULE_TAC [c] else NO_TAC) THEN
    ARM_STEPS_TAC ex (11--12) THEN S2N_FINAL_TAC] THEN
  ASM_CASES_TAC `word_zx(word_zx (x1:int64):int32):byte = word 23` THENL
   [ALL_TAC;
    (* Not application data: the result 0 *)
    FIRST_ASSUM(fun c1 -> FIRST_ASSUM(fun c2 ->
      if concl c1 = `eds:int32 = word 4` &&
         concl c2 = `~(word_zx(word_zx (x1:int64):int32):byte = word 23)`
      then S2N_EDTDA_STATE_RULE_TAC [c1; c2] else NO_TAC)) THEN
    ARM_STEPS_TAC ex (11--12) THEN S2N_FINAL_TAC] THEN
  FIRST_ASSUM(fun c1 -> FIRST_ASSUM(fun c2 ->
    if concl c1 = `eds:int32 = word 4` &&
       concl c2 = `word_zx(word_zx (x1:int64):int32):byte = word 23`
    then S2N_EDTDA_STATE_RULE_TAC [c1; c2] else NO_TAC)) THEN
  ARM_STEPS_TAC ex (11--13) THEN
  ASM_CASES_TAC `mode:int32 = word 0` THENL
   [ALL_TAC;
    (* Not a server: the result 0 *)
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (14--15) THEN S2N_FINAL_TAC] THEN
  (* The message type *)
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (14--16) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  mtype [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
         `pc:num`; `read X30 s`] 17 THEN
  ARM_STEPS_TAC ex (18--22) THEN
  S2N_FINAL_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_EDTDA_RESULT THEN
    MATCH_MP_TAC S2N_EDTDA_TYPE_BOUND THEN ASM_REWRITE_TAC[];
    CONV_TAC WORD_RULE]);;
