(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_is_valid_for_connection_spec.ml:   *)
(* the call of s2n_early_data_validate (with the definition of               *)
(* s2n_early_data_ok_gcc13_O2 expanded in its theorem, so that the condition *)
(* of its frame is decided by the case assumptions) and the CMP and CSET of  *)
(* its result. The NULL tests and the condition of success are split first,  *)
(* as the frame and the callee's preconditions depend on them.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_valid_for_connection_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_early_data_is_valid_for_connection"];;

(* ------------------------------------------------------------------------- *)
(* The condition of success with secure and the PSK not NULL.                *)
(* ------------------------------------------------------------------------- *)

let S2N_EDIVFC_OK_TM =
  `widx:int16 = word 0 /\ ~(maxed:int32 = word 0) /\
   pv:byte = s2n_connection_protocol_version_gcc13_O2 actual mode cv sv /\
   cs:int64 = scs /\ s2n_early_data_alpn_ok_gcc13_O2 ap psz pdata pal`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_EXEC in
  let validate =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      REWRITE_RULE[s2n_early_data_ok_gcc13_O2]
       S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`conn:int64`; `secure:int64`; `psk:int64`; `widx:int16`;
      `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `ap:num`;
      `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`; `pdata:int64`;
      `psz:int32`; `pal:byte list`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN validate 4 THEN
    ARM_STEPS_TAC ex (5--8) THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `secure:int64`; `psk:int64`;
    `widx:int16`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`;
    `pdata:int64`; `psz:int32`; `pal:byte list`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `slf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let strl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC strl THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN path; ALL_TAC] THEN
  REWRITE_TAC[s2n_early_data_ok_gcc13_O2] THEN
  ASM_CASES_TAC `secure:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN path;
    ALL_TAC] THEN
  ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN path; ALL_TAC] THEN
  ASM_CASES_TAC S2N_EDIVFC_OK_TM THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN path);;
