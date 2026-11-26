(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_uint8_spec.ml: the store of the *)
(* byte in the frame, the call of s2n_stuffer_write_bytes and the sign of    *)
(* its result, in the cases of its statement.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_UINT8_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_uint8"];;

(* The buffer in the frame, at stackpointer - 1, is not NULL                 *)

let S2N_STUFFER_WRITE_UINT8_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 32)) (word 31) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub (sp:int64) (word 32)) (word 31) =
                         word_sub sp (word 1)`; WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The byte u is the low byte of the ghost x1 of X1. As in        *)
(* s2n_stuffer_read_uint8_proof.ml, the callee's statement is used with the  *)
(* contents of the stuffer in the state of the call as its ghost values, and *)
(* the case of a NULL address of the byte is split after the call.           *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_UINT8_GCC13_O2_EXEC in
  let wb = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* The path up to the return of s2n_stuffer_write_bytes *)
  let call =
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
    ARM_STEPS_TAC ex (1--6) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         rhs(concl th) = `word_zx(word_zx (x1:int64):int32):byte`
      then ASSUME_TAC(REWRITE_RULE[GSYM READ_MEMORY_BYTES_BYTES8]
                        (AP_TERM `val:byte->num` th))
      else NO_TAC) THEN
    SUBGOAL_THEN `read W2 s6 = word 1` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    wb [`stuffer:int64`;
        `word_add (word_sub stackpointer (word 32)) (word 31):int64`;
        `word 1:int32`;
        `read (memory :> bytes64 (stuffer:int64)) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 32))) s`;
        `read (memory :> bytes8(word_add (stuffer:int64) (word 36))) s`;
        `val(word_zx(word_zx (x1:int64):int32):byte)`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 7
  (* The sign of the result and the return *)
  and return =
    ARM_STEPS_TAC ex (8--10) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_MEMORY_BYTES_BYTES8; VAL_EQ]) THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[VAL_WORD_0] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `u:byte`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(word 1:int32) = 1 /\ ~(word 1:int32 = word 0)`
  STRIP_ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_STUFFER_WRITE_UINT8_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A NULL stuffer *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [call THEN return; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The byte does not fit; otherwise a NULL address or the byte stored *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    call THEN return;
    call THEN ASM_CASES_TAC `bdata:int64 = word 0 /\ wc:int32 = word 0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN return;
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN return]]);;
