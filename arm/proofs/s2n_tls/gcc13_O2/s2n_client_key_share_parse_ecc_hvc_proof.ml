(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_key_share_parse_ecc_hvc_spec.ml: the   *)
(* proof of s2n_client_key_share_parse_ecc_proof.ml with the contract of the *)
(* decoder of the point with the verdict of the library. The result of the   *)
(* decoder is 0 exactly when the point is valid (ptv (val nid) b), and the   *)
(* key left in the parameters is not NULL exactly then. Then the version on  *)
(* the theorems of the callees, with the lemma of                            *)
(* s2n_client_key_share_callees_hvc_proof.ml.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_hvc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_hvc_proof.ml";;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_key_share_parse_ecc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The share size cs (a byte) as the 32-bit argument of                      *)
(* s2n_ecc_evp_read_params_point, the read cursor after the point, and the   *)
(* blob of the point in the frame (not NULL).                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_PE_ZX8 = prove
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

let S2N_HVC_PE_RC = prove
 (`!(rc:int32) (x:byte). word_add rc (word_zx x) = word(val rc + val x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_VAL] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[S2N_HVC_PE_ZX8]);;

let S2N_HVC_PE_SP_NONZERO = prove
 (`!sp:int64 k. 3200 <= val(word_add sp (word 3200)) /\ 0 < k /\ k <= 3200
                ==> ~(word_add sp (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                                  DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ 3200 MOD 2 EXP 64 = 3200`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(sp:int64) + 3200 < 2 EXP 64` THENL
   [SUBGOAL_THEN `(val(sp:int64) + k) MOD 2 EXP 64 = val sp + k`
     SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `3200 <= (val(sp:int64) + 3200) MOD 2 EXP 64` THEN
  SUBGOAL_THEN
   `(val(sp:int64) + 3200) MOD 2 EXP 64 = (val sp + 3200) - 2 EXP 64`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* The 32-bit argument w1 of s2n_ecc_evp_read_params_point in the state     *)
(* sname, from the byte loaded into x1                                      *)

let S2N_HVC_PE_W1_TAC sname =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(mk_comb(`read W1:armstate->int32`,s),`word_zx(cs:byte):int32`))
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[S2N_HVC_PE_ZX8; WORD_ZX_ZX_32_64];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* AWS-LC's region after a parse that failed and the free of the key that   *)
(* it left: no object has changed.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_PE_FRAME_FREED = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m m' m'' pk.
     evp_kex_frame kv ko m pk m' /\ evp_kex_frame kv ko m' pk m'' /\
     (~(pk = word 0) ==> kv m pk = NONE /\ kv m'' pk = NONE) /\
     (pk = word 0 ==> m'' = m')
     ==> evp_kex_frame kv ko m (word 0) m''`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

(* The precondition of the free from the postcondition of the parse         *)

let S2N_HVC_PE_FREEABLE = prove
 (`!(kv:num->int64->kex_obj option) m m' pk.
     (~(pk = word 0) ==> kv m pk = NONE /\ ?v. kv m' pk = SOME(Kex_pkey v))
     ==> pk = word 0 \/ ?v. kv m' pk = SOME(Kex_pkey v)`,
  MESON_TAC[]);;

(* The verdict of the decoder of the point (its result is 0 exactly when    *)
(* the point is valid: ptv (val nid) b) as the fact about the case of the   *)
(* result; the equivalence itself is dropped, so that the simulation does   *)
(* not rewrite the result with it                                            *)

let S2N_HVC_PE_VERDICT_TAC : tactic = fun (asl,w) ->
  let x0 = `read X0 s20 = word 0:int64` in
  let iff = snd(find (fun (_,th) -> let c = concl th in
    is_eq c && type_of(lhs c) = bool_ty && lhs c = x0) asl) in
  (FIRST_X_ASSUM(fun th -> if concl th = concl iff then ALL_TAC else NO_TAC)
   THEN ASM_CASES_TAC x0 THENL
    [ASSUME_TAC(EQ_MP iff (ASSUME x0));
     ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg x0)] iff)]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let c1th = REWRITE_RULE[s2n_ks_read_point_contract_gcc13_O2]
   (ASSUME `s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev`)
  and c2th = REWRITE_RULE[s2n_ks_parse_point_vc_contract_gcc13_O2]
   (ASSUME `s2n_ks_parse_point_vc_contract_gcc13_O2 pc 3120 tga pnf stf s1f
              cnf pif scf pgf cff tlsb ea el ev ka kl
              (kv:num->int64->kex_obj option) (ko:num->K) pt
              (ptv:num->byte list->bool) (ssz:num->num)`)
  and c3th = REWRITE_RULE[s2n_ks_params_free_contract_gcc13_O2]
   (ASSUME `s2n_ks_params_free_contract_gcc13_O2 pc 3104 pff ea el ev ka kl
              (kv:num->int64->kex_obj option) (ko:num->K)`) in
  MAP_EVERY X_GEN_TAC [`key_share:int64`; `curve:int64`; `ecc_params:int64`;
    `data:int64`; `rc:int32`; `wc:int32`; `cs:byte`; `nid:int32`;
    `b:byte list`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 3200 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `pnf:int64`;
    `stf:int64`; `s1f:int64`; `cnf:int64`; `pif:int64`; `scf:int64`;
    `pgf:int64`; `cff:int64`; `pff:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pt:num->byte list->byte list`; `ptv:num->byte list->bool`;
    `ssz:num->num`] THEN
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
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (* the share size in the direction that keeps val cs, which the facts of *)
  (* the point are about, as it is (the simulation rewrites with it)       *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `val(cs:byte) = ssz (val(nid:int32))`
    then ASSUME_TAC(SYM th) else NO_TAC) THEN
  MP_TAC(SPEC `cs:byte` S2N_HVC_PE_ZX8) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`stackpointer:int64`; `3176`]
    S2N_HVC_PE_SP_NONZERO) THEN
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
  (* Up to the return of s2n_ecc_evp_parse_params_point, at step 20 *)
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--13) THEN
  S2N_HVC_PE_W1_TAC "s13" THEN
  sim c1th [`key_share:int64`; `word_zx(cs:byte):int32`;
            `word_add stackpointer (word 3176):int64`; `data:int64`;
            `rc:int32`; `wc:int32`; `read X30 s`; `read SP s`] 14 THEN
  ARM_STEPS_TAC ex (15--19) THEN
  sim c2th [`word_add stackpointer (word 3176):int64`; `ecc_params:int64`;
            `word_add data (word(val(rc:int32))):int64`;
            `word_zx(cs:byte):int32`; `b:byte list`; `curve:int64`;
            `nid:int32`; `cs:byte`; `m:num`; `read X30 s`; `read SP s`]
   20 THEN
  S2N_HVC_PE_VERDICT_TAC THENL
   [(* The parse succeeds: the result 0 *)
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ARM_STEPS_TAC ex (21--25) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_HVC_PE_RC] THEN
    MAP_EVERY EXISTS_TAC [`pk:int64`; `m':num`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `pk:int64` (concl th) && is_imp(concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    (* It fails: NULL curve, the key freed, the result 0 *)
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HVC_PE_FREEABLE o
      check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)) &&
                       free_in `pk:int64` (concl th))) THEN
    ARM_STEPS_TAC ex (21--24) THEN
    sim c3th [`ecc_params:int64`; `pk:int64`; `m':num`; `read X30 s`;
              `read SP s`] 25 THEN
    ARM_STEPS_TAC ex (26--30) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_HVC_PE_RC] THEN
    MAP_EVERY EXISTS_TAC [`word 0:int64`; `m'':num`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HVC_PE_FRAME_FREED THEN
    MAP_EVERY EXISTS_TAC [`m':num`; `pk:int64`] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `pk:int64` (concl th) &&
      (is_imp(concl th) ||
       name_of(fst(strip_comb(concl th))) = "evp_kex_frame")))) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees. S2N_CKS_STACK_TAC n k lemma   *)
(* proves a contract with the stack n from the lemma that gives it with the  *)
(* stack sk + k, for sk = n - k (3072).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CKS_STACK_TAC n k lemma =
  GEN_REWRITE_TAC ONCE_DEPTH_CONV
   [ARITH_RULE(mk_eq(mk_small_numeral n,
                     mk_binop `(+):num->num->num` (mk_small_numeral(n - k))
                       (mk_small_numeral k)))] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];;

let S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
  (S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_VC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT THEN
  REPEAT(W(fun (asl,w) ->
    if is_exists w then EXISTS_TAC(fst(dest_exists w)) else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_KS_READ_POINT_CONTRACT_GCC13_O2 THEN
         ASM_REWRITE_TAC[];
         S2N_CKS_STACK_TAC 3120 48 S2N_KS_PARSE_POINT_VC_CONTRACT_GCC13_O2;
         S2N_CKS_STACK_TAC 3104 32 S2N_KS_PARAMS_FREE_CONTRACT_GCC13_O2]);;
