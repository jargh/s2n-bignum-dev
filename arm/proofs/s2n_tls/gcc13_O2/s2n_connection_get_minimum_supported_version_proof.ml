(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_minimum_supported_version_     *)
(* spec.ml: the paths by the tests of min_version, conn, config, the two     *)
(* policies and the QUIC flags, split before the calls of                    *)
(* s2n_connection_get_security_policy and s2n_connection_is_quic_enabled so  *)
(* that their results are known when the code tests them.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_minimum_supported_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_get_minimum_supported_version"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a zero extension of a zero extension, the carry flag of the CMP   *)
(* of the version with 34 and the CSEL of the maximum, the address of the    *)
(* local variable for the policy (not NULL since the stack pointer is        *)
(* aligned).                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_ZX_ZX = prove
 (`!x:A word. dimindex(:A) <= dimindex(:N)
              ==> word_zx(word_zx x:N word):M word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:A word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_CARRY = prove
 (`!x:byte. (&(val x) - &34:int = &(val(word_sub (word_zx x:int32) (word 34))))
            <=> 34 <= val x`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word_zx (x:byte):int32`; `word 34:int32`]
    NOCARRY_WORD_SUB) THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_MAX = prove
 (`!x:byte. word_zx(if 34 <= val x then word_zx x else word 34:int32):byte =
            word(MAX (val x) 34)`,
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_ZX_ZX;
               DIMINDEX_8; DIMINDEX_32; ARITH; WORD_ZX_TRIVIAL; WORD_VAL;
               ARITH_RULE `34 <= x ==> MAX x 34 = x`;
               ARITH_RULE `~(34 <= x) ==> MAX x 34 = 34`] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_SP = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 48)) (word 40) =
                         word_sub sp (word 8):int64`; WORD_SUB_EQ_0] THEN
  ASM_CASES_TAC `sp:int64 = word 8` THEN
  ASM_REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64; DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gsp = sim
   S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and qe = sim
   S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_security_policy",
    (fun k -> gsp [`conn:int64`; `read X1 s`; `config:int64`;
                   `override:int64`; `cpolicy:int64`; `pc:num`;
                   `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                   `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `config:int64`;
                  `fflags:byte`; `pc:num`; `read X30 s`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    STRIP_TAC THEN S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN
    SIMP_TAC[S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_ZX_ZX;
             DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH; WORD_ZX_TRIVIAL;
             VAL_WORD_ZX] THEN
    REWRITE_TAC[S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_CARRY;
                S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_MAX] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let quic =
    split `bit 2 (cflags:byte) \/ bit 1 (fflags:byte)` THEN path in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `min_version:int64`;
    `config:int64`; `override:int64`; `cpolicy:int64`; `pmin:byte`;
    `cflags:byte`; `fflags:byte`; `pc:num`;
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
    ASSUME_TAC(MATCH_MP S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_SP
                spal) THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  (split `min_version:int64 = word 0` THENL [path; ALL_TAC]) THEN
  (split `conn:int64 = word 0` THENL [path; ALL_TAC]) THEN
  (split `config:int64 = word 0` THENL [path; ALL_TAC]) THEN
  split `override:int64 = word 0` THENL
   [split `cpolicy:int64 = word 0` THENL [path; quic]; quic]);;
