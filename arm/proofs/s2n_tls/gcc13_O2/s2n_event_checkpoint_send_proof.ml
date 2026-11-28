(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_event_checkpoint_send_spec.ml: the two error  *)
(* reports (conn or name NULL), the returns for a NULL configuration or      *)
(* callback, and the call of s2n_default_monotonic_clock, whose two outcomes *)
(* give two paths: a failure, and the call of the callback through its       *)
(* contract (labelled "callback") with the checkpoint built on the stack.    *)
(* The role is the low byte of X2, which the code masks with 0xff.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_event_checkpoint_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The call of a callback through the contract labelled name, from the       *)
(* current state at its entry, as S2N_EXTENSION_SEND_CALLBACK_TAC of         *)
(* s2n_extension_send_proof.ml.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ECS_CALLBACK_TAC name ilist0 =
  W(fun (asl,w) ->
    let n = match rand w with
        Var(sn,_) -> int_of_string(String.sub sn 1 (String.length sn - 1)) + 1
      | _ -> failwith "S2N_ECS_CALLBACK_TAC" in
    let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
    and svar0 = mk_var("s",`:armstate`)
    and ex = S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_EXEC in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    REMOVE_THEN name (fun th ->
      MP_TAC(SPECL ilist th) THEN
      ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                      MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                      MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                      MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
      REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
      TRY(ANTS_TAC THENL
       [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
        ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
        TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
        NONOVERLAPPING_TAC;
        ALL_TAC]) THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
      ASM_REWRITE_TAC[] THEN
      ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
      TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
      LABEL_TAC name th));;

(* The byte of the role that STRB stores, after the AND with 0xff           *)

let S2N_ECS_ROLE = prove
 (`!x:int64.
     word_zx(word_zx(word_zx(word_and (word_zx x:int32) (word 255))
                     :int64):int32):byte = word_zx x`,
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and dmc = sim S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_default_monotonic_clock",
    (fun k -> dmc [`word_add (word_sub stackpointer (word 80))
                             (word 48):int64`;
                   `pc:num`; `read X30 s`; `read SP s`; `cgf:int64`;
                   `eloc:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let init =
    STRIP_TAC THEN vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `role:byte = word_zx(x2:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `read (W2 :> bottom_16 :> bottom_8) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    run in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `name:int64`; `role:byte`;
    `config:int64`; `cb:int64`; `sub:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `cgf:int64`; `eloc:int64`; `ea:int64`; `el:num`;
    `ev:num`; `fr:int64`; `frl:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cgc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN ASSUME_TAC cgc THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `name:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `config:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  split `cb:int64 = word 0` THENL [init THEN finish; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let callback,rest = CONJ_PAIR th in
    LABEL_TAC "callback"
     (REWRITE_RULE[s2n_event_checkpoint_send_callback_contract_gcc13_O2]
       callback) THEN
    MP_TAC rest) THEN
  init THENL
   [(* The clock succeeds: the call of the callback *)
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_ECS_ROLE]) THEN
    S2N_ECS_CALLBACK_TAC "callback"
     [`conn:int64`; `sub:int64`;
      `word_add (word_sub stackpointer (word 80)) (word 56):int64`;
      `name:int64`; `word_zx(x2:int64):byte`;
      `read (memory :> bytes64
         (word_add (word_sub stackpointer (word 80)) (word 72))) s`;
      `read X30 s`; `read SP s`] THEN
    run THEN finish;
    (* The clock fails: the result -1 *)
    finish]);;
