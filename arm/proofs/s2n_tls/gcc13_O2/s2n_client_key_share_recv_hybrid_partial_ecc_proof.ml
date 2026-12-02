(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_key_share_recv_hybrid_partial_ecc_     *)
(* spec.ml: the error reports for a NULL group or curve, and otherwise the   *)
(* call of s2n_client_key_share_parse_ecc, with a case split on the key that *)
(* it leaves (NULL or not) after the call, and the test of the negotiated    *)
(* curve. Then the version on the theorems of the callees.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hybrid_partial_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_proof.ml";;

let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_key_share_recv_hybrid_partial_ecc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The stack bound of the callee, and its parameters (not NULL).             *)
(* ------------------------------------------------------------------------- *)

let S2N_CKS_HYBRID_SP_BOUND = prove
 (`!sp:int64 m n. n <= m /\ m < 2 EXP 64 /\ m <= val(word_add sp (word m))
                  ==> n <= val(word_add sp (word n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m MOD 2 EXP 64 = m /\ n MOD 2 EXP 64 = n`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + m < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + n) MOD 2 EXP 64 = val sp + n`
     SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `m <= (val(sp:int64) + m) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + m) MOD 2 EXP 64 = (val sp + m) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_CKS_HYBRID_ADD_NONZERO = prove
 (`!(p:int64) k n. ~(p = word 0) /\ val p + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add p (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(val(p:int64) + k MOD 2 EXP 64) MOD 2 EXP 64 = val p + k`
   SUBST1_TAC THENL
   [SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC MOD_LT] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let csub = (layout "s2n_calculate_stacktrace",
              (fun k -> cs [`pc:num`; `read X30 s`] k)) in
  let pe = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`key_share:int64`; `curve:int64`;
      `word_add kem_group_params (word 88):int64`; `data:int64`; `rc:int32`;
      `wc:int32`; `cs:byte`; `nid:int32`; `b:byte list`; `m:num`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `pnf:int64`;
      `stf:int64`; `s1f:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
      `pgf:int64`; `cff:int64`; `pff:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `ka:int64`; `kl:num`;
      `kv:num->int64->kex_obj option`; `ko:num->K`;
      `pt:num->byte list->byte list`] in
  (* The call, and the split on the key that it leaves *)
  let pe_split k =
    pe k THEN
    ASM_CASES_TAC `pk:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_cond(concl th) && free_in `pk:int64` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC in
  let null_tac =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_RUN_TAC (ex, [csub]) THEN S2N_FINAL_TAC in
  MAP_EVERY X_GEN_TAC [`key_share:int64`; `kem_group_params:int64`;
    `kem_group:int64`; `curve:int64`; `data:int64`; `rc:int32`;
    `wc:int32`; `cs:byte`; `nid:int32`; `b:byte list`; `m:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 2160 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `pnf:int64`;
    `stf:int64`; `s1f:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
    `pgf:int64`; `cff:int64`; `pff:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pt:num->byte list->byte list`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let c1,rest = CONJ_PAIR rest in
    let c2,rest = CONJ_PAIR rest in
    let c3,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN ASSUME_TAC c3 THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `kem_group:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL group *)
    STRIP_TAC THEN null_tac;
    ALL_TAC] THEN
  ASM_CASES_TAC `curve:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL curve *)
    STRIP_TAC THEN
    SUBGOAL_THEN `~(val(kem_group:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    null_tac;
    ALL_TAC] THEN
  (* The call of s2n_client_key_share_parse_ecc *)
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(kem_group:int64) = 0) /\ ~(val(curve:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `2160`; `2128`]
    S2N_CKS_HYBRID_SP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  MP_TAC(SPECL [`kem_group_params:int64`; `88`; `104`]
    S2N_CKS_HYBRID_ADD_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (ex, [csub; layout "s2n_client_key_share_parse_ecc", pe_split])
  THEN S2N_FINAL_TAC THEN
  MAP_EVERY EXISTS_TAC [`pk:int64`; `m':num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees (with S2N_CKS_STACK_TAC as in  *)
(* s2n_client_key_share_parse_ecc_proof.ml).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CKS_HYBRID_STACK_TAC n k lemma =
  GEN_REWRITE_TAC ONCE_DEPTH_CONV
   [ARITH_RULE(mk_eq(mk_small_numeral n,
                     mk_binop `(+):num->num->num` (mk_small_numeral(n - k))
                       (mk_small_numeral k)))] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];;

let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC
   S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_KS_READ_POINT_CONTRACT_GCC13_O2 THEN
         ASM_REWRITE_TAC[];
         S2N_CKS_HYBRID_STACK_TAC 2048 48
          S2N_KS_PARSE_POINT_CONTRACT_GCC13_O2;
         S2N_CKS_HYBRID_STACK_TAC 2032 32
          S2N_KS_PARAMS_FREE_CONTRACT_GCC13_O2]);;
