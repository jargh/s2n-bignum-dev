(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_send_if_tls13_connection_spec.ml:   *)
(* the call of s2n_connection_get_protocol_version and the comparison of the *)
(* low byte of its result with 33 by CMP and CSET.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_if_tls13_connection_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_send_if_tls13_connection"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, the     *)
(* condition HI after a CMP with 33, and the result of CSET.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof, split on whether the version is above 33 before the call.      *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_EXEC in
  let gpv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_get_protocol_version",
    (fun k -> gpv [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `pc:num`; `read X30 s`] k)]) in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_ZX;
                S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_HI;
                WORD_ZX_ZX_32_64] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let nov,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC nov THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THENL [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv)`
  THEN ASM_REWRITE_TAC[] THEN path);;
