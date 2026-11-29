(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_state_validate_spec.ml: the error report *)
(* for a NULL state, and otherwise the four calls of s2n_hash_state_validate *)
(* (with the theorem of s2n_hash_state_validate_spec.ml) for the hash states *)
(* at st + 16, st + 72, st + 128 and st + 184, which are not NULL since the  *)
(* struct does not contain the address 0 (S2N_HMAC_SV_NONZERO).              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_state_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HMAC_STATE_VALIDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_state_validate"; "s2n_hash_state_validate";
    "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* An address inside a region that does not contain the address 0 is not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_SV_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_STATE_VALIDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let hv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HASH_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_hash_state_validate",
     (fun k -> hv [`read X0 s`; `pc:num`; `read X30 s`; `read SP s`;
                   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`st:int64`; `pc:num`;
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
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL state *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  (* The four hash states are not NULL *)
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`st:int64`; `432`; mk_small_numeral k]
                 S2N_HMAC_SV_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC])
    [16; 72; 128; 184] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
  S2N_PC_TAC[VAL_EQ_0] THEN run THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;
