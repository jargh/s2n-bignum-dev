(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_psk_send_spec.ml: the error report for *)
(* a NULL connection, or the load of the index, the call of                  *)
(* s2n_stuffer_write_uint16 and the sign of its result (ASR), with the cases *)
(* of the frame split before the call.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_PSK_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_psk_send"; "plt_tls_get_addr"];;

let S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_PSK_SEND_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wu = sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  (* The load of the index, the call (with the fields of the stuffer gs)   *)
  (* and the sign of its result                                            *)
  let call gs =
    preserve THEN ARM_STEPS_TAC ex (1--7) THEN
    SUBGOAL_THEN `read (W1 :> bottom_16) s7 = (idx:int16)` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    wu ([`out:int64`; `idx:int16`] @ gs @
        [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
         `ea:int64`; `el:num`; `ev:num`]) 8
  and ret = ARM_STEPS_TAC ex (9--11)
  and fields =
    [`bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`]
  and nullfields =
    [`read (memory :> bytes64 (word 0)) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 32))) s`;
     `read (memory :> bytes8 (word_add (word 0) (word 36))) s`] in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `idx:int16`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  (* A NULL connection: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN ARM_STEPS_TAC ex (1--4) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 5 THEN ARM_STEPS_TAC ex (33--36) THEN
    finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A NULL stuffer: the error of the callee *)
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [call nullfields THEN ret THEN finish; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The 2 bytes do not fit *)
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    call fields THEN ret THEN finish;
    (* The write, with or without a NULL data pointer of the blob: the     *)
    (* result of the callee in each case; a NULL pointer is substituted    *)
    (* everywhere, so that the frame of the goal stays that of the         *)
    (* assumptions                                                         *)
    call fields THEN ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                    check (is_cond o concl)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN REWRITE_TAC[WORD_ADD_0];
      FIRST_X_ASSUM(fun c ->
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[c] o
                      check (is_cond o concl)) THEN
        ASSUME_TAC c)] THEN
    ret THEN finish]);;
