(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_hash_block_size_spec.ml: the error       *)
(* report for a NULL out, then the nine algorithms, one path each with alg a *)
(* numeral, and the error report for an algorithm above 8, whose branches    *)
(* are resolved from 8 < val alg (as in s2n_hash_digest_size_proof.ml; the   *)
(* second compares alg - 7 with 1, S2N_HMAC_HASH_BLOCK_SIZE_LS).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_block_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_hash_block_size"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The algorithms 0 to 8, and the branches for an algorithm a above 8: the   *)
(* flags of CMP with a constant k at most 8 (Z: a = word k; C and not Z:     *)
(* k < val a, S2N_WORD_HI_LEMMA for the constant).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_HASH_BLOCK_SIZE_CASES = prove
 (`!alg:int32. ~(8 < val alg)
     ==> alg = word 0 \/ alg = word 1 \/ alg = word 2 \/ alg = word 3 \/
         alg = word 4 \/ alg = word 5 \/ alg = word 6 \/ alg = word 7 \/
         alg = word 8`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(8 < n) <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/
                          n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[th] (ISPEC `alg:int32` WORD_VAL))]));;

let S2N_HMAC_HASH_BLOCK_SIZE_NE = prove
 (`!a:int32 k. 8 < val a /\ k <= 8 ==> (a = word k <=> F)`,
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN UNDISCH_TAC `8 < val(a:int32)` THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_ARITH_TAC);;

let S2N_HMAC_HASH_BLOCK_SIZE_LT = prove
 (`!k n. 8 < n /\ k <= 8 ==> (k < n <=> T)`,
  ARITH_TAC);;

(* The condition LS after the code subtracts 7 from an algorithm x above 8   *)
(* and compares the result with 1 (false).                                   *)

let S2N_HMAC_HASH_BLOCK_SIZE_LS = prove
 (`!x:int32. 8 < val x
     ==> ((&(val(word_sub x (word 7))) - &1:int =
           &(val(word_sub (word_sub x (word 7)) (word 1))) /\
           ~(word_sub x (word 7) = word 1)) <=> T)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_sub x (word 7):int32`; `word 1:int32`]
    S2N_WORD_HI_LEMMA) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_SIMP_TAC[ARITH_RULE `8 < n ==> 7 <= n`] THEN ASM_ARITH_TAC);;

let S2N_HMAC_HASH_BLOCK_SIZE_HI k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
     S2N_WORD_HI_LEMMA));;

(* The branch at the current state, by ASM_SIMP_TAC with ths; the path for   *)
(* an algorithm above 8 has two branches.                                    *)

let S2N_HMAC_HASH_BLOCK_SIZE_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

let S2N_HMAC_HASH_BLOCK_SIZE_BRANCH_TAC =
  TRY(S2N_HMAC_HASH_BLOCK_SIZE_PC_TAC
       [S2N_HMAC_HASH_BLOCK_SIZE_HI 6;
        S2N_HMAC_HASH_BLOCK_SIZE_LT; ARITH]) THEN
  TRY(S2N_HMAC_HASH_BLOCK_SIZE_PC_TAC
       [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
        S2N_HMAC_HASH_BLOCK_SIZE_LS]);;

(* The fact word_zx x0 = word k from read W0 s0 = word k, for a numeral k.   *)

let S2N_HMAC_HASH_BLOCK_SIZE_WARG_TAC =
  let state_fact t th = is_eq(concl th) && lhand(concl th) = t in
  FIRST_ASSUM(fun th ->
    if state_fact `read W0 s0` th then
      FIRST_ASSUM(fun xth ->
        if state_fact `read X0 s0` xth then
          ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES;
            READ_COMPONENT_COMPOSE; READ_ZEROTOP_32; xth] th)
        else NO_TAC)
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x0:int64` `read X0` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and finish = S2N_FINAL_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`alg:int32`; `out:int64`; `pc:num`;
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
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL out *)
    init THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THENL
   [(* An algorithm above 8 *)
    init THEN S2N_WARG_TAC `alg:int32` `x0:int64` THEN
    run THEN
    MAP_EVERY (fun _ -> S2N_HMAC_HASH_BLOCK_SIZE_BRANCH_TAC THEN run)
              (1--2) THEN
    finish;
    ALL_TAC] THEN
  (* The algorithms 0 to 8 *)
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HMAC_HASH_BLOCK_SIZE_CASES) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[s2n_hmac_hash_block_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  init THEN S2N_HMAC_HASH_BLOCK_SIZE_WARG_TAC THEN run THEN finish);;
