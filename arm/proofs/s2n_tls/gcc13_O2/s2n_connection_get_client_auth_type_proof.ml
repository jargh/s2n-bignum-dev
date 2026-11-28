(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_client_auth_type_spec.ml: the  *)
(* error reports for a NULL conn, configuration or output (the first and the *)
(* last join the code of the second after their debug strings), and the      *)
(* choice of the type, on paths split before the simulation.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_client_auth_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_client_auth_type"; "plt_tls_get_addr"];;

(* The tests of the bytes loaded by LDRB.                                    *)

let S2N_GCAT_ZX_EQ_0 = prove
 (`!x:byte. word_zx x:int32 = word 0 <=> x = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let rec go k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64; S2N_GCAT_ZX_EQ_0] THEN
           go (k - 1)) in
  let path =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    go 6 THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[s2n_client_auth_type_gcc13_O2; WORD_ZX_ZX_32_64] THEN
    ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `cfg:int64`; `cov:byte`;
    `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `cov:byte = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path] THEN
  ASM_CASES_TAC `fov:byte = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path] THEN
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  path);;
