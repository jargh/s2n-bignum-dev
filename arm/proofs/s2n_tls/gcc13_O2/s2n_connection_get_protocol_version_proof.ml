(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_protocol_version_spec.ml: four *)
(* paths, by the tests of conn, of the actual protocol version and of the    *)
(* mode.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_get_protocol_version"];;

(* The byte loaded by LDRB into W0, zero-extended through 32 bits.           *)

let S2N_CONNECTION_GET_PROTOCOL_VERSION_ZX = prove
 (`(!x:byte. word_zx(word_zx x:int32):int64 = word_zx x) /\
   (!x:byte. word_zx x:int32 = word 0 <=> x = word 0)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,[])
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                          S2N_CONNECTION_GET_PROTOCOL_VERSION_ZX]
  and finish = S2N_FINAL_TAC THEN
               REWRITE_TAC[S2N_CONNECTION_GET_PROTOCOL_VERSION_ZX] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_connection_protocol_version_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_INIT_TAC "s0" THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `actual:byte = word 0` THEN
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN run THEN branch THEN run THEN
  TRY(branch THEN run) THEN finish);;
