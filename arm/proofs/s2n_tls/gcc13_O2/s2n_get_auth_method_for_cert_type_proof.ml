(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_get_auth_method_for_cert_type_spec.ml: the    *)
(* 32-bit type t is the low half of X0; the paths are split by the values 0, *)
(* 1 and 2 (the stores) and, for the error reports, by the signed test       *)
(* t > 1 (the lemma S2N_GAM_GT for the condition GT) and the values 3, 4     *)
(* (S2N_GAM_HI) and -1 (S2N_GAM_CMN), which the code tests on the way to the *)
(* two error reports.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_auth_method_for_cert_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_get_auth_method_for_cert_type"; "plt_tls_get_addr"];;

(* The condition GT (Z clear and N = V) after CMP m, n: ival n < ival m (as  *)
(* S2N_CSFI_GT of s2n_cipher_suite_from_iana_proof.ml), and its instance for *)
(* CMP m, #1.                                                                *)

let S2N_GAM_INT3 = prove
 (`!k:int. -- &2 < k /\ k < &2 ==> k = -- &1 \/ k = &0 \/ k = &1`,
  INT_ARITH_TAC);;

let S2N_GAM_GT = prove
 (`!m n:int32.
     (~(val(word_sub m n) = 0) /\
      (ival(word_sub m n) < &0 <=> ~(ival m - ival n = ival(word_sub m n))))
     <=> ival n < ival m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM IVAL_EQ] THEN
  MP_TAC(ISPECL [`m:int32`; `n:int32`] ICONG_WORD_SUB) THEN
  MP_TAC(ISPEC `m:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` IVAL_BOUND) THEN
  MP_TAC(ISPEC `word_sub m n:int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV INT_POW_CONV) THEN
  SPEC_TAC(`ival(word_sub m n:int32)`,`d:int`) THEN
  SPEC_TAC(`ival(m:int32)`,`x:int`) THEN SPEC_TAC(`ival(n:int32)`,`y:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `-- &2 < k /\ k:int < &2` MP_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_GAM_INT3) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC);;

let S2N_GAM_GT1 = prove
 (`!m:int32.
     (~(val(word_sub m (word 1)) = 0) /\
      (ival(word_sub m (word 1)) < &0 <=>
       ~(ival m - &1 = ival(word_sub m (word 1)))))
     <=> &1 < ival m`,
  GEN_TAC THEN MP_TAC(ISPECL [`m:int32`; `word 1:int32`] S2N_GAM_GT) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[]);;

(* The condition HI after SUB w0, w0, #3 and CMP w0, #1, from the instance   *)
(* of S2N_WORD_HI_LEMMA for CMP with #1                                      *)

let S2N_GAM_HI1 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 1:int32`] S2N_WORD_HI_LEMMA));;

let S2N_GAM_HI = prove
 (`!m:int32.
     ~(m = word 3) /\ ~(m = word 4)
     ==> (&(val(word_sub m (word 3))) - &1:int =
          &(val(word_sub (word_sub m (word 3)) (word 1))) /\
          ~(val(word_sub (word_sub m (word 3)) (word 1)) = 0))`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_GAM_HI1] THEN
  REWRITE_TAC[ARITH_RULE `1 < n <=> ~(n = 0) /\ ~(n = 1)`] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(m:int32 = word 4)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub m (word 3):int32 = word 1` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV;
    CONV_TAC WORD_RULE]);;

(* The condition EQ after CMN w0, #1                                         *)

let S2N_GAM_CMN = prove
 (`!x:int32. word_add x (word 1) = word 0 <=> x = word 4294967295`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SPEC_TAC(`val(x:int32)`,`n:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 4294967295` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `n < 4294967296 /\ ~(n = 4294967295) ==> n + 1 < 4294967296`] THEN
  ARITH_TAC);;

let S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; S2N_GAM_GT1;
               S2N_GAM_CMN] in
  let hi_facts =
    TRY(FIRST_ASSUM(fun th3 -> if concl th3 = `~(word_zx(x0:int64) =
                                                  word 3:int32)` then
      FIRST_ASSUM(fun th4 -> if concl th4 = `~(word_zx(x0:int64) =
                                                word 4:int32)` then
        ASSUME_TAC(MATCH_MP S2N_GAM_HI (CONJ th3 th4))
      else NO_TAC)
      else NO_TAC)) in
  let split t = ASM_CASES_TAC t in
  let finish =
    hi_facts THEN run THEN REPEAT_N 6 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[] THEN TRY(CONV_TAC WORD_RULE) in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x0:int64` `read X0` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `t:int32` `x0:int64` in
  let path = start THEN finish in
  MAP_EVERY X_GEN_TAC [`t:int32`; `out:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN STRIP_TAC THEN
  ASM_CASES_TAC `t = word 0 \/ t = word 1 \/ t = word 2:int32` THEN
  ASM_REWRITE_TAC[] THENL
   [start THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
      (DISJ_CASES_THEN ASSUME_TAC) o check (is_disj o concl)) THEN
    finish;
    POP_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    split `&1 < ival(t:int32)` THENL
     [split `t = word 3:int32` THENL
       [path; split `t = word 4:int32` THEN path];
      split `t = word 0xffffffff:int32` THEN path]]);;
