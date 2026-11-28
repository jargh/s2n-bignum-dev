(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_spec.ml: the error report for a  *)
(* NULL blob, or the loads of its data pointer and size and the tail call of *)
(* s2n_stuffer_read_bytes, with the paths of the callee (NULL pointers, too  *)
(* few bytes, a NULL data pointer of the stuffer, or the copy) split before  *)
(* the simulation, so that its frame and postcondition are single cases (a   *)
(* NULL data pointer of the stuffer is substituted everywhere, so that the   *)
(* instance of the theorem of the callee matches the facts of the state).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read"; "plt_tls_get_addr"];;

(* The simulation of a path, with the calls on it keyed by their entry       *)
(* addresses (s2n_stuffer_read_bytes with the 32-bit size in W2, and bd the  *)
(* data pointer of the stuffer, word 0 once a NULL one is substituted)       *)

let S2N_STUFFER_READ_RUN_TAC bd =
  let ex = S2N_STUFFER_READ_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and rb = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let w2 k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W2 s = osize`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
      ALL_TAC] in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_read_bytes",
    (fun k -> w2 k THEN
              rb [`stuffer:int64`; `odata:int64`; `osize:int32`;
                  bd; `bsize:int32`; `rc:int32`; `wc:int32`;
                  `x:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]);;

let S2N_STUFFER_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path_gen bd =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_STUFFER_READ_RUN_TAC bd THEN S2N_FINAL_TAC in
  let path = path_gen `bdata:int64` in
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `out:int64`; `odata:int64`; `osize:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `x:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  (* A NULL blob: the error report *)
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(out:int64 = word 0)`))
  THEN
  (* NULL pointers for s2n_stuffer_read_bytes *)
  ASM_CASES_TAC `odata:int64 = word 0 \/ stuffer:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN path; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Too few bytes, a NULL data pointer of the stuffer, or the copy *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(osize:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [path;
    ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      path_gen `word 0:int64`;
      REWRITE_TAC[ASSUME `~(bdata:int64 = word 0)`] THEN path]]);;
