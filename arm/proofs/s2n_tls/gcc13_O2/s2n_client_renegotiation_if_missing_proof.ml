(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_renegotiation_if_missing_spec.ml: the  *)
(* paths by the tests of conn, of bit 3 of the byte rnb (the result of       *)
(* s2n_handshake_is_renegotiation), of bit 0 of the byte ut (the result of   *)
(* s2n_in_unit_test) and of bit 3 of the word w of the connection, all       *)
(* split before the simulation so that the branches after the calls          *)
(* resolve; each path is simulated by S2N_RUN_TAC.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_renegotiation_if_missing"; "plt_tls_get_addr"];;

let S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_handshake_is_renegotiation",
    (fun k ->
       sim S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`conn:int64`; `rnb:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_in_unit_test",
    (fun k ->
       sim S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`ut:byte`; `pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch =
    S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let path =
    vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 2 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `w:int32`; `rnb:byte`; `ut:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [STRIP_TAC THEN path; ALL_TAC] THEN
  STRIP_TAC THEN
  split `bit 3 (rnb:byte)` THENL
   [split `bit 0 (ut:byte)` THENL
     [split `bit 3 (w:int32)` THEN path; path];
    path]);;
