(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_check_rsa_key_spec.ml: the conditions of the  *)
(* conditional frame (a NULL cipher suite, conn or out) are split first, and *)
(* each path is simulated by S2N_RUN_TAC: the three error reports, and the   *)
(* call of s2n_get_compatible_cert_chain_and_key (whose theorem is           *)
(* specialized to the certificate type 0) followed by CMP and CSET and the   *)
(* store of the byte.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_rsa_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CHECK_RSA_KEY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_check_rsa_key"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The byte that CSET NE gives after a CMP of a 64-bit value with 0 (the     *)
(* value is zero-extended to 64 bits, then to 32, and stored as a byte).     *)
(* ------------------------------------------------------------------------- *)

let S2N_CRK_CSET = prove
 (`!c. word_zx(word_zx(word_zx(if c then word 0 else word 1:int32):int64):
               int32):byte = if c then word 0 else word 1`,
  GEN_TAC THEN COND_CASES_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* The theorem of s2n_get_compatible_cert_chain_and_key for the type 0, with *)
(* the offsets of its entries computed (and nothing else, so that the        *)
(* hypothesis about pc keeps its form 2 EXP 64).                             *)

let S2N_CRK_GCCK =
  let th = SPECL [`conn:int64`; `word 0:int32`]
    S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vth = WORD_REDUCE_CONV `val(word 0:int32)` in
  let eqs = map (fun k -> NUM_REDUCE_CONV
    (mk_binop `(+):num->num->num` (mk_small_numeral k)
       (mk_binop `( * ):num->num->num` `8` `0`))) [1440;1472;24] in
  let lth = NUM_REDUCE_CONV `0 < 4` in
  REWRITE_RULE(vth::lth::eqs) th;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CHECK_RSA_KEY_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let gcck k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (mk_eq(mk_comb(`read W1:armstate->int32`,s),`word 0:int32`))
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
      ALL_TAC] THEN
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CRK_GCCK)
     [`ex:byte`; `wc:byte`; `em:int64`; `wm:int64`; `config:int64`;
      `dc:int64`; `pc:num`; `read X30 s`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_get_compatible_cert_chain_and_key", gcck]) in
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
    REWRITE_TAC[WORD_RULE `word_sub (x:int64) (word 0) = x`; VAL_EQ_0;
                S2N_CRK_CSET] in
  MAP_EVERY X_GEN_TAC [`cs:int64`; `conn:int64`; `out:int64`; `ex:byte`;
    `wc:byte`; `em:int64`; `wm:int64`; `config:int64`; `dc:int64`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `cs:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `out:int64 = word 0` THEN path);;
