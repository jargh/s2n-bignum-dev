(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_signature_algorithms_get_legacy_default_      *)
(* spec.ml: the paths by conn, the 32-bit mode (the low half of X1), and     *)
(* then by the certificate type (the result of                               *)
(* s2n_get_auth_method_for_cert_type, split before the call) or by the       *)
(* pointers and the method of the cipher suite, with S2N_RUN_TAC. The case   *)
(* facts about the 32-bit mode are only used as propositions (BSPLIT), so    *)
(* that the precondition keeps read W1 s = mode for the substitution.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithms_get_legacy_default_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_signature_algorithms_get_legacy_default"; "plt_tls_get_addr"];;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_SAGLD_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  (* The call of s2n_get_auth_method_for_cert_type, with its 32-bit         *)
  (* argument in W0 from the load into X0                                   *)
  let gam_call k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W0:armstate->int32`,s),`ptype:int32`))
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV THEN
      NO_TAC;
      ALL_TAC] THEN
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`ptype:int32`; `word_add (read SP s) (word 44):int64`; `pc:num`;
      `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_get_auth_method_for_cert_type", gam_call]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0] in
  let path =
    STRIP_TAC THEN S2N_SAGLD_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `mode:int32` `x1:int64` THEN
    run THEN REPEAT_N 6 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    TRY(CONV_TAC WORD_RULE) THEN NO_TAC in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let bsplit t =
    ASM_CASES_TAC t THEN
    POP_ASSUM(fun th ->
      (if is_neg(concl th) then REWRITE_TAC[th]
       else REWRITE_TAC[EQT_INTRO th]) THEN ASSUME_TAC th) in
  let case_tac th = REWRITE_TAC[th] THEN ASSUME_TAC th in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `mode:int32`; `out:int64`;
    `secure:int64`; `cs:int64`; `auth:int32`; `ptype:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  bsplit `mode:int32 = word 1` THENL
   [bsplit `ptype = word 0 \/ ptype = word 1 \/ ptype = word 2:int32` THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN2 case_tac (DISJ_CASES_THEN case_tac) o
        check (is_disj o concl)) THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN path;
      path];
    split `secure:int64 = word 0` THENL [path; ALL_TAC] THEN
    split `cs:int64 = word 0` THENL [path; ALL_TAC] THEN
    split `auth:int32 = word 1` THEN path]);;
