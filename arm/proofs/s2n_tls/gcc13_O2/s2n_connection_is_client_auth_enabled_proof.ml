(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_is_client_auth_enabled_spec.ml:    *)
(* the call of s2n_connection_get_client_auth_type with the address of the   *)
(* type in the frame (not NULL, the stack pointer being aligned), and the    *)
(* test of its result and of the type.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_client_auth_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_is_client_auth_enabled"];;

(* The address of the type in the frame is not NULL.                         *)

let S2N_ICAE_OUT_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 32)) (word 28) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 32)) (word 28):int64 =
                         word_sub x (word 4)`; WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `aligned 16 (word 4:int64)` THEN
  REWRITE_TAC[ALIGNED_WORD; DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_EXEC in
  let gc = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_client_auth_type",
    (fun k -> gc [`conn:int64`; `read X1 s`; `cfg:int64`; `cov:byte`;
                  `ctype:int32`; `mode:int32`; `fov:byte`; `ftype:int32`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  let path =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ASSUME_TAC(UNDISCH(SPEC `stackpointer:int64` S2N_ICAE_OUT_NONZERO)) THEN
    run THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; VAL_EQ_0] THEN
    REPEAT CONJ_TAC THEN
    TRY(COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cfg:int64`; `cov:byte`;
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
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  path);;
