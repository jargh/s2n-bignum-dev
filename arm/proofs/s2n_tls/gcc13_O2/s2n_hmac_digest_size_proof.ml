(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_digest_size_spec.ml: the error report    *)
(* for an algorithm above 8, whose branches are resolved from 8 < val alg,   *)
(* and for each of the nine algorithms, with out NULL or not, the call of    *)
(* s2n_hash_digest_size, whose theorem is specialized to the hash algorithm. *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HMAC_DIGEST_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_hmac_digest_size_fn"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The algorithms 0 to 8, and the branches for an algorithm a above 8 (as in *)
(* s2n_hash_digest_size_proof.ml): the flags of CMP with a constant k at     *)
(* most 8.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SIZE_ALG_CASES = prove
 (`!alg:int32. ~(8 < val alg)
     ==> alg = word 0 \/ alg = word 1 \/ alg = word 2 \/ alg = word 3 \/
         alg = word 4 \/ alg = word 5 \/ alg = word 6 \/ alg = word 7 \/
         alg = word 8`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(8 < n) <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/
                          n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[th] (ISPEC `alg:int32` WORD_VAL))]));;

let S2N_HMAC_DIGEST_SIZE_NE = prove
 (`!a:int32 k. 8 < val a /\ k <= 8 ==> (a = word k <=> F)`,
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN UNDISCH_TAC `8 < val(a:int32)` THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_ARITH_TAC);;

let S2N_HMAC_DIGEST_SIZE_LT = prove
 (`!k n. 8 < n /\ k <= 8 ==> (k < n <=> T)`,
  ARITH_TAC);;

let S2N_HMAC_DIGEST_SIZE_HI k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
     S2N_WORD_HI_LEMMA));;

let S2N_HMAC_DIGEST_SIZE_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_SIMP_TAC ths THEN DISCH_TAC);;

let S2N_HMAC_DIGEST_SIZE_BRANCH_TAC =
  TRY(S2N_HMAC_DIGEST_SIZE_PC_TAC
       [S2N_HMAC_DIGEST_SIZE_HI 4; S2N_HMAC_DIGEST_SIZE_HI 7;
        S2N_HMAC_DIGEST_SIZE_LT; ARITH]) THEN
  TRY(S2N_HMAC_DIGEST_SIZE_PC_TAC
       [VAL_EQ_0; WORD_SUB_EQ_0; S2N_HMAC_DIGEST_SIZE_NE; ARITH]);;

(* The fact word_zx x0 = word k from read W0 s0 = word k, for a numeral k.   *)

let S2N_HMAC_DIGEST_SIZE_WARG_TAC =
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
(* The theorem of s2n_hash_digest_size for the hash algorithm h (a numeral), *)
(* with its conditions on the algorithm and its digest length evaluated.     *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SIZE_HASH_TH h =
  let th = SPEC (mk_comb(`word:num->int32`,mk_small_numeral h))
                S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  REWRITE_RULE[] (CONV_RULE(ONCE_DEPTH_CONV EL_CONV THENC
                            DEPTH_CONV NUM_LT_CONV)
   (REWRITE_RULE[s2n_hash_digest_sizes_gcc13_O2]
     (CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th)));;

(* The path for the HMAC algorithm k (read from the precondition), whose     *)
(* hash algorithm is passed in w0 to s2n_hash_digest_size.                   *)

let S2N_HMAC_DIGEST_SIZE_RUN_TAC =
  let ex = S2N_HMAC_DIGEST_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let hashalgs = [0; 1; 2; 3; 4; 5; 6; 1; 2] in
  fun k ->
    let h = el k hashalgs in
    let hw = mk_comb(`word:num->int32`,mk_small_numeral h) in
    let sim = S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
       S2N_HMAC_DIGEST_SIZE_HASH_TH h) in
    S2N_RUN_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k);
      layout "s2n_hash_digest_size_fn",
      (fun k ->
        let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
        SUBGOAL_THEN (mk_eq(mk_comb(`read W0`,s),hw)) ASSUME_TAC THENL
         [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
          ALL_TAC] THEN
        sim [`out:int64`; `pc:num`; `read X30 s`; `read SP s`;
             `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_DIGEST_SIZE_GCC13_O2_EXEC in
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
  let alg_of w =
    let t = find_term (fun t -> is_eq t &&
              (match lhand t with
                 Comb(Comb(Const("read",_),Const("W0",_)),_) -> true
               | _ -> false)) w in
    dest_small_numeral(rand(rand t)) in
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
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `8 < val(alg:int32)` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* An algorithm above 8 *)
    init THEN S2N_WARG_TAC `alg:int32` `x0:int64` THEN
    run THEN
    MAP_EVERY (fun _ -> S2N_HMAC_DIGEST_SIZE_BRANCH_TAC THEN run) (1--5) THEN
    finish;
    ALL_TAC] THEN
  (* The algorithms 0 to 8, with out NULL or not *)
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HMAC_DIGEST_SIZE_ALG_CASES) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  (ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
    [ALL_TAC;
     FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC]) THEN
  W(fun (_,w) ->
    init THEN S2N_HMAC_DIGEST_SIZE_WARG_TAC THEN
    S2N_HMAC_DIGEST_SIZE_RUN_TAC (alg_of w) THEN finish));;
