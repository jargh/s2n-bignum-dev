(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_key_share_send_check_ecdhe_spec.ml:    *)
(* the paths are split on the conditions of the postcondition (in the order  *)
(* of the code) before the simulation, which S2N_RUN_TAC does, with the      *)
(* postcondition of s2n_connection_get_ecc_preferences resolved in its       *)
(* handler by the case facts and by the address of the callee's output in    *)
(* the frame not being NULL; the policy pointer, chosen by a conditional,    *)
(* is abbreviated.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_ecdhe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_server_key_share_send_check_ecdhe"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The address of the output of s2n_connection_get_ecc_preferences, 8 bytes  *)
(* below the stack pointer at entry, is not NULL; val-forms of the facts     *)
(* that pointers are not NULL, for the branches; the conditional             *)
(* postcondition of a callee resolved by the assumptions.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KSS_ECDHE_NZ = prove
 (`!sp:int64. nonoverlapping (word_sub sp (word 64),64) (word 0,1)
              ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (word_sub sp (word 48)) (word 40):int64,1)
                   (word 0,1)`
  MP_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_KSS_ECDHE_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KSS_ECDHE_RESOLVE_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ep = sim
   S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_ecc_preferences",
    (fun k -> ep [`conn:int64`; `read X1 s`; `config:int64`;
                  `override:int64`; `cpolicy:int64`; `prefs:int64`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
              S2N_KSS_ECDHE_RESOLVE_TAC)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    STRIP_TAC THEN S2N_KSS_ECDHE_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    TRY(S2N_PC_TAC[WORD_SUB_EQ_0; VAL_EQ_0] THEN run) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `prefs:int64`; `scurve:int64`; `ccurve:int64`; `cpkey:int64`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let stk,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC(MATCH_MP S2N_KSS_ECDHE_NZ (CONJUNCT1 stk)) THEN
    MP_TAC(CONJ stk rest)) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `config:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
   [path; ALL_TAC] THEN
  ABBREV_TAC `pol:int64 = if override = word 0 then cpolicy else override` THEN
  split `prefs:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `scurve:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `ccurve:int64 = scurve` THENL [ALL_TAC; path] THEN
  split `cpkey:int64 = word 0` THEN path);;
