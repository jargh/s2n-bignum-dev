(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_kex_supported_spec.ml: the five error reports *)
(* (a NULL cs, kex, callback pointer f, conn or out; the last four join the  *)
(* code of the first one after their own debug strings) and the call of the  *)
(* callback through its contract.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEX_SUPPORTED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kex_supported"; "plt_tls_get_addr"];;

(* The call of a callback through its contract (an assumption labelled name  *)
(* !args. A ==> ensures ...), with the arguments ilist0 of the state before  *)
(* the call (s) and the state n after it; a W0 result then becomes a fact    *)
(* about the low half of X0, as the branches on it need.                     *)

let S2N_KXS_CALLBACK_TAC ex name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
    LABEL_TAC name th) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KEX_SUPPORTED_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let pre =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let fin = S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let nonnull t =
    SUBGOAL_THEN (mk_comb(`~`,mk_comb(mk_comb(`(=):num->num->bool`,
      mk_comb(`val:int64->num`,t)),`0`))) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] in
  MAP_EVERY X_GEN_TAC [`cs:int64`; `conn:int64`; `out:int64`; `kex:int64`;
    `f:int64`; `csv:num`; `c1:num`; `c2:num`; `xa:int64`; `xl:num`;
    `xv:num`; `r:int32`; `b:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `cs:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL cs *)
    TRY STRIP_TAC THEN pre THEN ARM_STEPS_TAC ex (1--3) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--34) THEN fin;
    ALL_TAC] THEN
  nonnull `cs:int64` THEN
  ASM_CASES_TAC `kex:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL kex *)
    TRY STRIP_TAC THEN pre THEN ARM_STEPS_TAC ex (1--5) THEN
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 6 THEN
    ARM_STEPS_TAC ex (35--37) THEN fin;
    ALL_TAC] THEN
  nonnull `kex:int64` THEN
  ASM_CASES_TAC `f:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL callback *)
    TRY STRIP_TAC THEN pre THEN ARM_STEPS_TAC ex (1--7) THEN
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 8 THEN
    ARM_STEPS_TAC ex (37--39) THEN fin;
    ALL_TAC] THEN
  nonnull `f:int64` THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    TRY STRIP_TAC THEN pre THEN ARM_STEPS_TAC ex (1--8) THEN
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 9 THEN
    ARM_STEPS_TAC ex (38--40) THEN fin;
    ALL_TAC] THEN
  nonnull `conn:int64` THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL out *)
    TRY STRIP_TAC THEN pre THEN ARM_STEPS_TAC ex (1--9) THEN
    S2N_JOINED_ERROR_REPORT_TAC (ex,cs) 10 THEN
    ARM_STEPS_TAC ex (39--41) THEN fin;
    ALL_TAC] THEN
  nonnull `out:int64` THEN
  (* The call of the callback through its contract *)
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term ((=) `s2n_kex_supported_callback_contract_gcc13_O2`))
         (concl th)
    then LABEL_TAC "cb"
          (REWRITE_RULE[s2n_kex_supported_callback_contract_gcc13_O2] th)
    else NO_TAC) THEN
  pre THEN ARM_STEPS_TAC ex (1--10) THEN
  S2N_KXS_CALLBACK_TAC ex "cb" [`out:int64`; `read X30 s`; `read SP s`] 11 THEN
  ARM_STEPS_TAC ex (12--15) THEN
  S2N_FINAL_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[WORD_SUB_0; VAL_EQ_0] THEN COND_CASES_TAC THEN
    CONV_TAC WORD_REDUCE_CONV;
    CONV_TAC WORD_RULE]);;
