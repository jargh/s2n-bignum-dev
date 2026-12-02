(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_socket_quickack_spec.ml: split on the tests   *)
(* of the code (a NULL conn, bit 8 of the flags, a NULL context, bit 0 of    *)
(* the byte at offset 4 of the context) before the preservation of the       *)
(* registers; each path is simulated with S2N_RUN_TAC, extended with the     *)
(* call of setsockopt through the PLT, after which the unknown result in X0  *)
(* is named r and the test of its low half is split on.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_quickack_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SOCKET_QUICKACK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_socket_quickack"; "plt_tls_get_addr"; "plt_setsockopt"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the test of bit 0 of the byte zero-extended by LDRB, and the byte *)
(* stored by STRB after ORR with 1.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SQA_BIT0 = prove
 (`!x:byte. bit 0 (word_zx x:int32) <=> bit 0 x`,
  REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SQA_OR = prove
 (`!x:byte. word_zx(word_or (word_zx x:int32) (word 1)):byte =
            word_or x (word 1)`,
  CONV_TAC WORD_BLAST);;

(* The PLT stub of setsockopt from the step k and the contract, labelled     *)
(* "setsockopt", with the arguments in X0, ..., X4; the result in X0 after   *)
(* the call is then named r.                                                 *)

let S2N_SQA_SETSOCKOPT_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC "setsockopt" ex
   [`read X0 s`; `read X1 s`; `read X2 s`; `read X3 s`; `read X4 s`;
    `read X30 s`] (k + 4) THEN
  ABBREV_TAC (mk_eq(`r:int64`,
     mk_comb(`read X0:armstate->int64`,
             mk_var("s"^string_of_int(k + 4),`:armstate`))));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SOCKET_QUICKACK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_setsockopt", S2N_SQA_SETSOCKOPT_TAC ex])
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_SQA_BIT0] in
  let rec loop n =
    if n = 0 then ALL_TAC else TRY(branch THEN run) THEN loop (n - 1) in
  let init =
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN loop 4
  and final =
    S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_SQA_OR] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(EXISTS_TAC `T` THEN REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(EXISTS_TAC `F` THEN REWRITE_TAC[] THEN NO_TAC) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `rctx:int64`; `qb:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `sof:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let soc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "setsockopt"
     (REWRITE_RULE[s2n_socket_write_cork_setsockopt_contract] soc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [init THEN final; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `bit 8 (fl:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; init THEN final] THEN
  ASM_CASES_TAC `rctx:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [init THEN final; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (qb:byte)` THENL [init THEN final; ALL_TAC] THEN
  (* The call of setsockopt and the test of its result *)
  init THEN
  ASM_CASES_TAC `word_zx (r:int64):int32 = word 0` THEN
  S2N_PC_TAC[] THEN run THEN final);;
