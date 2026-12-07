(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_check_tls13_fields_spec.ml, as that of       *)
(* s2n_check_tls13_proof.ml: the error report for a NULL out, and the call   *)
(* of s2n_connection_get_protocol_version (split on conn being NULL),        *)
(* followed by the comparison of the byte of the version with 33 by CMP and  *)
(* CSET and the store of the result.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_tls13_fields_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CHECK_TLS13_FIELDS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_check_tls13"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, the     *)
(* condition HI after a CMP with 33, and the byte that CSET gives.           *)
(* ------------------------------------------------------------------------- *)

let S2N_CTF_AND255 = prove
 (`!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
            word_zx x`,
  CONV_TAC WORD_BLAST);;

let S2N_CTF_VAL_ZX = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_CTF_HI33 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CTF_CSET = prove
 (`!c. word_zx(word_zx(if c then word 0 else word 1:int32):int64):byte =
       if c then word 0 else word 1`,
  GEN_TAC THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CHECK_TLS13_FIELDS_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gpv =
    sim S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_protocol_version",
    (fun k -> gpv [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let path =
    STRIP_TAC THEN vals THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[S2N_CTF_AND255; WORD_ZX_ZX_32_64; S2N_CTF_HI33;
                S2N_CTF_VAL_ZX; S2N_CTF_CSET] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `actual:byte`;
    `mode:int32`; `cv:byte`; `sv:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `out:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `conn:int64 = word 0` THEN path);;
