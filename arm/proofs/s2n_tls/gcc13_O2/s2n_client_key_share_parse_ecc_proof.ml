(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_key_share_parse_ecc_spec.ml: the error *)
(* report for a NULL curve, and otherwise the calls of the three contracts   *)
(* (the reading of the point, its parsing and, if the library rejects the    *)
(* point, the freeing of the key), with a case split on the verdict pv curve *)
(* b before the simulation. The stack pointer is rebased so that the frames  *)
(* of the function and of its callees are at offsets from one variable.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_key_share_parse_ecc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The share size cs (a byte) as the 32-bit argument of                      *)
(* s2n_ecc_evp_read_params_point, the read cursor after the point, and the   *)
(* blob of the point in the frame (not NULL).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CKS_PARSE_ECC_ZX8 = prove
 (`!x:byte. word_zx(word_zx x:int64):int32 = word_zx x /\
            val(word_zx x:int32) = val x /\ val(word_zx x:int64) = val x /\
            ~bit 31 (word_zx x:int32)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; BIT_WORD_ZX] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 4294967296 = val x /\
                val(x:byte) MOD 18446744073709551616 = val x /\
                val(x:byte) DIV 2 EXP 31 = 0`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC MOD_LT; MATCH_MP_TAC DIV_LT] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[BIT_VAL; ARITH_ODD]]);;

let S2N_CKS_PARSE_ECC_RC = prove
 (`!(rc:int32) (x:byte). word_add rc (word_zx x) = word(val rc + val x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_VAL] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_CKS_PARSE_ECC_ZX8]);;

let S2N_CKS_PARSE_ECC_SP_NONZERO = prove
 (`!sp:int64 k. 2128 <= val(word_add sp (word 2128)) /\ 0 < k /\ k <= 2128
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 2128 MOD 2 EXP 64 = 2128`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 2128 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `2128 <= (val(sp:int64) + 2128) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 2128) MOD 2 EXP 64 = (val sp + 2128) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* The 32-bit argument w1 of s2n_ecc_evp_read_params_point in the state     *)
(* sname, from the byte loaded into x1                                      *)

let S2N_CKS_PARSE_ECC_W1_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(mk_comb(`read W1:armstate->int32`,s),`word_zx(cs:byte):int32`))
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[S2N_CKS_PARSE_ECC_ZX8; WORD_ZX_ZX_32_64];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let c1th = REWRITE_RULE[s2n_client_key_share_read_point_contract_gcc13_O2]
   (ASSUME `s2n_client_key_share_read_point_contract_gcc13_O2
              pc tga tlsb ea el ev`)
  and c2th = REWRITE_RULE[s2n_client_key_share_parse_point_contract_gcc13_O2]
   (ASSUME `s2n_client_key_share_parse_point_contract_gcc13_O2
              pc 2048 tga tlsb ea el ev lr ll pv`)
  and c3th = REWRITE_RULE[s2n_client_key_share_params_free_contract_gcc13_O2]
   (ASSUME `s2n_client_key_share_params_free_contract_gcc13_O2
              pc 2048 tga tlsb ea el ev lr ll`) in
  (* Up to the return of s2n_ecc_evp_parse_params_point, at step 20 *)
  let to_parse =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--13) THEN
    S2N_CKS_PARSE_ECC_W1_TAC "s13" THEN
    sim c1th [`key_share:int64`; `word_zx(cs:byte):int32`;
              `word_add stackpointer (word 2104):int64`; `data:int64`;
              `rc:int32`; `wc:int32`; `read X30 s`; `read SP s`] 14 THEN
    ARM_STEPS_TAC ex (15--19) THEN
    sim c2th [`word_add stackpointer (word 2104):int64`; `ecc_params:int64`;
              `word_add data (word(val(rc:int32))):int64`;
              `word_zx(cs:byte):int32`; `curve:int64`; `b:byte list`;
              `read X30 s`; `read SP s`] 20 in
  MAP_EVERY X_GEN_TAC [`key_share:int64`; `curve:int64`; `ecc_params:int64`;
    `data:int64`; `rc:int32`; `wc:int32`; `cs:byte`; `b:byte list`;
    `pv:int64->byte list->bool`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 2128 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `lr:int64`; `ll:num`] THEN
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
  ASM_CASES_TAC `curve:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL curve: the error report *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                      (fun k -> cs [`pc:num`; `read X30 s`] k)]) THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The facts about the share size, the cursors and the blob of the point *)
  STRIP_TAC THEN
  MP_TAC(SPEC `cs:byte` S2N_CKS_PARSE_ECC_ZX8) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stackpointer:int64`; `2104`]
    S2N_CKS_PARSE_ECC_SP_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; DISCH_TAC] THEN
  SUBGOAL_THEN `val(cs:byte) < 256 /\ val(rc:int32) <= val(wc:int32)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `cs:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(curve:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ASM_CASES_TAC `(pv:int64->byte list->bool) curve b` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The point is accepted: the result of the parse, 0 *)
    to_parse THEN ARM_STEPS_TAC ex (21--25) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_CKS_PARSE_ECC_RC];
    (* It is rejected: NULL curve, the key freed, the result 0 *)
    to_parse THEN ARM_STEPS_TAC ex (21--24) THEN
    sim c3th [`ecc_params:int64`; `read X30 s`; `read SP s`] 25 THEN
    ARM_STEPS_TAC ex (26--30) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_CKS_PARSE_ECC_RC]]);;
