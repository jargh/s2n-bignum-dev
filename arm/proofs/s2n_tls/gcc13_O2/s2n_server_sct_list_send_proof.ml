(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_sct_list_send_spec.ml: the error       *)
(* report for a NULL connection; otherwise the loads of the pointer to the   *)
(* chain and key, the call of s2n_stuffer_write for the blob of the list of  *)
(* timestamps (split on whether the bytes fit, and on an empty list, for     *)
(* which it writes nothing) and the sign of its result (ASR).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SSLS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_sct_list_send"; "plt_tls_get_addr"];;

let S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SSLS_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` in
  (* The bytes x of the blob as a number, from the assumption of the state  *)
  let bytes_tac =
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> is_eq(concl th) && rand(concl th) = `x:byte list`)) in
  (* The call of s2n_stuffer_write for the blob of size z and bytes x      *)
  let call z x =
    ARM_STEPS_TAC ex (1--8) THEN
    sim S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; `word_add ck (word 40):int64`; `od:int64`; z;
      `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
      x; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THEN
    ARM_STEPS_TAC ex (10--12) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `ck:int64`; `od:int64`;
    `sz:int32`; `x:byte list`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection: the error report *)
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
    TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(out:int64) = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(sz:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The bytes do not fit *)
    SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(sz:int32 = word 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `val(bsize:int32) < val(wc:int32) + val(word 0:int32)` THEN
      REWRITE_TAC[VAL_WORD_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(od:int64 = word 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    bytes_tac THEN call `sz:int32` `num_of_bytelist(x:byte list)` THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `sz:int32 = word 0` THENL
   [(* An empty list: the callee writes nothing *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; ADD_CLAUSES]) THEN
    REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    bytes_tac THEN
    call `word 0:int32` `read (memory :> bytes(od,val(word 0:int32))) s` THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX b a = b`; WORD_VAL];
      FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[LENGTH_EQ_NIL] o
        check (fun th -> concl th = `LENGTH(x:byte list) = 0`)) THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses];
      CONV_TAC WORD_RULE];
    (* The bytes fit and are not empty *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(od:int64 = word 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    bytes_tac THEN call `sz:int32` `num_of_bytelist(x:byte list)` THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[WORD_VAL];
      REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN ASM_REWRITE_TAC[];
      CONV_TAC WORD_RULE]]);;
