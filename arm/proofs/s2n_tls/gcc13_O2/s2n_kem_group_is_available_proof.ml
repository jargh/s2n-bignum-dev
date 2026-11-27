(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_kem_group_is_available_spec.ml: the paths by  *)
(* the tests of kem_group, its curve and KEM, the identifier of the KEM and  *)
(* the comparison of the curve with s2n_ecc_curve_x25519, with S2N_RUN_TAC   *)
(* and the theorems of the two callees. The case of the curve x25519 is an   *)
(* assumption in the val form of the branch, since the simulation would      *)
(* rewrite with an equation curve = word(pc + ...).                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_is_available_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kem_group_is_available"];;

(* For each assumption ~(p = word 0) about a pointer or a 32-bit word, the   *)
(* fact ~(val p = 0), with which the simulation resolves CBZ and CBNZ.       *)

let S2N_KEM_GROUP_IS_AVAILABLE_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) &&
       (rand(dest_neg c) = `word 0:int64` ||
        rand(dest_neg c) = `word 0:int32`)
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let ek = sim S2N_LIBCRYPTO_SUPPORTS_EVP_KEM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ea = sim S2N_IS_EVP_APIS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_libcrypto_supports_evp_kem",
     (fun k -> ek [`pc:num`; `read X30 s`] k);
     layout "s2n_is_evp_apis_supported",
     (fun k -> ea [`pc:num`; `read X30 s`] k)]) in
  let branch = S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    STRIP_TAC THEN S2N_KEM_GROUP_IS_AVAILABLE_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(branch THEN run) THEN TRY(branch THEN run) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY X_GEN_TAC [`kem_group:int64`; `curve:int64`; `kem:int64`;
    `nid:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  split `kem_group:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `curve:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `kem:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `nid:int32 = word 0` THEN
  ASM_CASES_TAC `curve:int64 = word(pc + data_s2n_ecc_curve_x25519)` THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM WORD_SUB_EQ_0; GSYM VAL_EQ_0])
  THEN path);;
