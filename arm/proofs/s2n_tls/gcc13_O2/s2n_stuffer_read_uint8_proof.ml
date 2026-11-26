(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_uint8_spec.ml: the call of       *)
(* s2n_stuffer_read_bytes and the sign of its result, in the cases of its    *)
(* statement.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_UINT8_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read_uint8"];;

(* ------------------------------------------------------------------------- *)
(* As in s2n_stuffer_read_bytes_proof.ml (to move to common.ml): the end of  *)
(* a path when callees wrote the stack below the frame of the function.      *)
(* ------------------------------------------------------------------------- *)

let S2N_STACK_ADDR_CONV =
  let pth = WORD_RULE `word_sub (x:int64) y = word_add x (word_neg y)` in
  GEN_REWRITE_CONV TOP_DEPTH_CONV [pth] THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM WORD_ADD_ASSOC] THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let S2N_MONOTONE_MAYCHANGE_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC S2N_STACK_ADDR_CONV THEN
  SUBSUMED_MAYCHANGE_TAC;;

let S2N_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof. The callee's statement is used with the contents of the        *)
(* stuffer and of the byte to read in the state of the call as its ghost     *)
(* values, so that its precondition holds also when u or the stuffer is      *)
(* NULL, when the store of the frame may have changed them. The case of a    *)
(* NULL data pointer of the blob is split after the call, from the callee's  *)
(* postcondition: an assumption bdata = word 0 during the call would turn    *)
(* the callee's nonoverlapping preconditions into forms that                 *)
(* NONOVERLAPPING_TAC cannot match with the caller's.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_READ_UINT8_GCC13_O2_EXEC in
  let rb = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29`
  and call =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `b:byte`
      then ASSUME_TAC(REWRITE_RULE[GSYM READ_MEMORY_BYTES_BYTES8]
                        (AP_TERM `val:byte->num` th))
      else NO_TAC) THEN
    ARM_STEPS_TAC ex (1--4) THEN
    SUBGOAL_THEN `read W2 s4 = word 1` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rb [`stuffer:int64`; `u:int64`; `word 1:int32`;
        `read (memory :> bytes64 (stuffer:int64)) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 24))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :>
               bytes(word_add (read (memory :> bytes64 (stuffer:int64)) s)
                      (word(val(read (memory :>
                         bytes32(word_add stuffer (word 24))) s))),
                     val(word 1:int32))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 5
  and return =
    ARM_STEPS_TAC ex (6--8) THEN
    S2N_FINAL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_MEMORY_BYTES_BYTES8; VAL_EQ]) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `u:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `b:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(word 1:int32) = 1` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  (* NULL u or a NULL stuffer *)
  ASM_CASES_TAC `u:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN call THEN return; ALL_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN call THEN return; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  preserve THEN
  (* No byte left; otherwise a NULL data pointer of the blob or the byte *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 1` THEN
  ASM_REWRITE_TAC[] THENL
   [call THEN return;
    call THEN ASM_CASES_TAC `bdata:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN return]);;
