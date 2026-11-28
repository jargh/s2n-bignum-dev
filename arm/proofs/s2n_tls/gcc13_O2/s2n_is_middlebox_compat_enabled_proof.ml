(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_middlebox_compat_enabled_spec.ml: split on *)
(* a NULL conn, a NULL configuration (for the nonoverlapping fact about it), *)
(* the version test and whether QUIC is enabled; each path is simulated with *)
(* S2N_RUN_TAC, with the calls of s2n_connection_get_protocol_version and    *)
(* s2n_connection_is_quic_enabled.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_middlebox_compat_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_is_middlebox_compat_enabled"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, and the *)
(* condition HI after a CMP with 33.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_IMCE_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_IMCE_HI =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_EXEC in
  let gpv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and qe = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_protocol_version",
    (fun k -> gpv [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `config:int64`;
                  `fflags:byte`; `pc:num`; `read X30 s`] k)])
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_IMCE_ZX; S2N_IMCE_HI] in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN
    run THEN TRY(branch THEN run) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(CONV_TAC WORD_RULE) in
  (* The version test, then the condition quic of QUIC as the callee's      *)
  (* result has it for the known case of the configuration                  *)
  let version quic =
    ASM_CASES_TAC
     `33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)`
    THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC quic THEN ASM_REWRITE_TAC[] THEN path; path] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
    `sv:byte`; `cflags:byte`; `config:int64`; `fflags:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path; ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [version `bit 2 (cflags:byte)`;
    version `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)`]);;
