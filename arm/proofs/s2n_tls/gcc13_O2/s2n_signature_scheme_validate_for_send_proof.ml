(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_signature_scheme_validate_for_send_spec.ml:   *)
(* the paths by conn, the minimum version, the flags of QUIC (split before   *)
(* the call of s2n_connection_is_quic_enabled, so that its result is known)  *)
(* and, with QUIC, the maximum version (the lemma S2N_SSVS_LS for the test   *)
(* of maxv - 1 against 32), with S2N_RUN_TAC through the calls of the three  *)
(* callees and the error reports.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_signature_scheme_validate_for_send"; "plt_tls_get_addr"];;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_SSVS_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* The test of the version bytes: CMP of the zero-extended bytes, B.CC       *)

let S2N_SSVS_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

(* The test of the maximum version with QUIC: (maxv - 1) AND 255 <= 32, the  *)
(* condition LS (C clear or Z set) after the CMP with #32                    *)

let S2N_SSVS_LS = prove
 (`!m:byte.
     ~(&(val(word_and (word_sub (word_zx m) (word 1)) (word 255):int32)) -
       &32:int =
       &(val(word_sub (word_and (word_sub (word_zx m) (word 1)) (word 255))
                      (word 32):int32)) /\
       ~(val(word_sub (word_and (word_sub (word_zx m) (word 1)) (word 255))
                      (word 32):int32) = 0)) <=>
     1 <= val m /\ val m <= 33`,
  GEN_TAC THEN
  REWRITE_TAC[CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 32:int32`] S2N_WORD_HI_LEMMA)] THEN
  SUBGOAL_THEN
   `val(word_and (word_sub (word_zx(m:byte)) (word 1)) (word 255):int32) =
    (val m + 255) MOD 256`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `255 = 2 EXP 8 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    REWRITE_TAC[VAL_WORD_SUB; S2N_SSVS_ZX8; DIMINDEX_32] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC `m:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SPEC_TAC(`val(m:byte)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n + 4294967295`; `256`; `16777216`] MOD_MOD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_RULE `n + 4294967295 = 16777215 * 256 + n + 255`] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `m:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(m:byte)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `(n + 255) MOD 256 = n - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sub th args k =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th)
      args k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    sub S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`conn:int64`; `cflags:byte`; `config:int64`; `fflags:byte`;
      `pc:num`; `read X30 s`];
    layout "s2n_is_rsa_pss_signing_supported",
    sub S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`pc:num`; `read X30 s`];
    layout "s2n_is_rsa_pss_certs_supported",
    sub S2N_IS_RSA_PSS_CERTS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`pc:num`; `read X30 s`]]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SSVS_LS] THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; NOCARRY_WORD_SUB;
               S2N_SSVS_ZX8; NOT_LE] in
  let path =
    STRIP_TAC THEN S2N_SSVS_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN REPEAT_N 8 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) THEN NO_TAC in
  let split t =
    ASM_CASES_TAC t THEN
    ASM_REWRITE_TAC[s2n_sig_scheme_send_ok_gcc13_O2] in
  let maxv = split `1 <= val(maxv:byte) /\ val maxv <= 33` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `scheme:int64`; `v:byte`; `minv:byte`;
    `maxv:byte`; `cflags:byte`; `config:int64`; `fflags:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `val(minv:byte) <= val(v:byte)` THENL [ALL_TAC; path] THEN
  split `config:int64 = word 0` THEN
  (split `bit 2 (cflags:byte)` THENL
    [maxv THEN path;
     split `bit 1 (fflags:byte)` THENL [maxv THEN path; path]]));;
