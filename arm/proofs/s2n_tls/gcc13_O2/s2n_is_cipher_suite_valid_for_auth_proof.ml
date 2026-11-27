(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_cipher_suite_valid_for_auth_spec.ml. The   *)
(* loop over the three certificate types is unrolled by the simulation: the  *)
(* paths are split by cs, by the method (2, 0, 1 or another) and by whether  *)
(* the certificates found by s2n_get_compatible_cert_chain_and_key (whose    *)
(* theorem is specialized to the index of each call) are NULL. S2N_RUN_TAC   *)
(* does the calls, with the 32-bit index in W1 derived from X1 first.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_cipher_suite_valid_for_auth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_is_cipher_suite_valid_for_auth"; "plt_tls_get_addr"];;

(* The theorem of s2n_get_compatible_cert_chain_and_key for the index i,     *)
(* with the offsets of its entries computed (and nothing else, so that the   *)
(* hypothesis about pc keeps its form 2 EXP 64).                             *)

let S2N_VFA_GCCK i =
  let it = mk_small_numeral i in
  let th = SPECL [`conn:int64`; mk_comb(`word:num->int32`,it)]
    S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV
    (mk_comb(`val:int32->num`,mk_comb(`word:num->int32`,it))) in
  let eqs = map (fun k -> NUM_REDUCE_CONV
    (mk_binop `(+):num->num->num` (mk_small_numeral k)
       (mk_binop `( * ):num->num->num` `8` it))) [1440;1472;24] in
  let lth = NUM_REDUCE_CONV (mk_binop `(<):num->num->bool` it `4`) in
  REWRITE_RULE(vth::lth::eqs) th;;

(* A call of s2n_get_compatible_cert_chain_and_key at step k, for the index *)
(* in W1 (0, 1 or 2).                                                        *)

let S2N_VFA_GCCK_CALL k =
  let ex = S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_EXEC in
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  FIRST (map (fun i ->
    let it = mk_small_numeral i in
    let wi = mk_comb(`word:num->int32`,it) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W1:armstate->int32`,s),wi))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
      ALL_TAC] THEN
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_VFA_GCCK i)
     [`exf:byte`; `wcf:byte`; mk_comb(`em:num->int64`,it);
      mk_comb(`wm:num->int64`,it); `config:int64`;
      mk_comb(`dc:num->int64`,it); `pc:num`; `read X30 s`] k) [0;1;2]);;

(* For each assumption ~(p = word 0) about a pointer, the fact ~(val p = 0), *)
(* with which the simulation resolves CBZ and CBNZ.                          *)

let S2N_VFA_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_get_compatible_cert_chain_and_key", S2N_VFA_GCCK_CALL]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0] in
  let split t =
    ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN S2N_VFA_VALS_TAC THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 6 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cs:int64`; `auth:int32`; `exf:byte`;
    `wcf:byte`; `em:num->int64`; `wm:num->int64`; `config:int64`;
    `dc:num->int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  split `cs:int64 = word 0` THENL [STRIP_TAC THEN path; ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `c0 = s2n_compatible_cert_gcc13_O2 exf wcf (em 0) (wm 0) (dc 0)`
  THEN
  ABBREV_TAC `c1 = s2n_compatible_cert_gcc13_O2 exf wcf (em 1) (wm 1) (dc 1)`
  THEN
  ABBREV_TAC `c2 = s2n_compatible_cert_gcc13_O2 exf wcf (em 2) (wm 2) (dc 2)`
  THEN
  REWRITE_TAC[s2n_valid_for_auth_gcc13_O2] THEN
  split `auth:int32 = word 2` THENL [path; ALL_TAC] THEN
  split `auth:int32 = word 0` THENL
   [split `c0:int64 = word 0` THENL
     [split `c2:int64 = word 0` THEN path; path];
    ALL_TAC] THEN
  split `auth:int32 = word 1` THENL
   [split `c1:int64 = word 0` THEN path; path]);;
