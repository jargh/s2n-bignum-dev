(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_protocol_preferences_spec.ml:  *)
(* the paths for a NULL conn or out (error reports, the first joining the    *)
(* code of another), the list of the connection, a NULL config (an error     *)
(* report that joins another) and the list of the configuration, split       *)
(* before the simulation.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_protocol_preferences"; "plt_tls_get_addr"];;

(* Resolve a branch of the current state that the simulation left as a       *)
(* conditional PC (failing if the PC is not one), with ths and the           *)
(* assumptions.                                                              *)

let S2N_CGPP_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcv = try rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl)))
              with Failure _ -> `T` in
    if is_cond pcv then S2N_PC_TAC ths else FAIL_TAC "no branch");;

let S2N_CGPP_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let finish =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT(S2N_CGPP_BRANCH_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN run) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `osize:int32`;
    `config:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN preserved THEN finish; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN S2N_CGPP_VALS_TAC THEN preserved THEN finish;
    ALL_TAC] THEN
  STRIP_TAC THEN S2N_CGPP_VALS_TAC THEN preserved THEN
  ASM_CASES_TAC `osize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(val(osize:int32) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    finish] THEN
  SUBGOAL_THEN `val(osize:int32) = 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(config:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  finish);;
