(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_pkey_sign_spec.ml: the cases of the sign      *)
(* function (NULL, with the error report, or s2n_pkey_evp_sign) and of the   *)
(* key of AWS-LC (on which the frame depends), split before the simulation,  *)
(* and the tail call, simulated with the theorem of                          *)
(* s2n_pkey_evp_sign_spec.ml for the same stack pointer and return address.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_sign_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PKEY_SIGN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_pkey_sign"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_SIGN_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PKEY_SIGN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PKEY_SIGN_SUBSUMED_TAC;;

(* A part of a region at its start is apart from what the region is apart  *)
(* from                                                                      *)

let S2N_PKEY_SIGN_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The pointer word(pc + k) of the image is not NULL, for a numeral k that  *)
(* is not a multiple of 4096 (as in s2n_hash_digest_proof.ml).              *)

let S2N_PKEY_SIGN_PC_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 4096 (word pc:int64)`,
    mk_neg(mk_eq(mk_comb(`word:num->int64`,
                         mk_binop `(+):num->num->num` `pc:num` kt),
                 `word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`word pc:int64`,mk_comb(`word:num->int64`,n)))
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[WORD_ADD] THEN
      DISCH_THEN(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 4096:int64->bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PKEY_SIGN_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let callee k =
    let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (subst [sv,`s:armstate`]
                   `read W1 s = word_zx(x1:int64):int32`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (REWRITE_RULE[s2n_hash_state_gcc13_O2]
         S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))
     [`pkey:int64`; `word_zx(x1:int64):int32`; `st:int64`; `sig:int64`;
      `epk:int64`; `k:num`; `ctx:int64`; `alg:num`; `bs:byte list`;
      `sd:int64`; `ssz:int32`; `fips:byte`; `mds:num->int64`;
      `H:num->byte list->byte list`; `HL:num->num`;
      `SIGN:evp_sign_ctx->byte list->num->byte list`;
      `dps:num->int32#int32`; `m:num`; `pc:num`; `read X30 s`;
      `stackpointer:int64`; `tga:int64`; `cnf:int64`; `cff:int64`;
      `sif:int64`; `sgf:int64`; `smf:int64`; `spf:int64`; `slf:int64`;
      `mpf:int64`; `dsf:int64`; `mdf:int64`; `szf:int64`; `fnf:int64`;
      `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
      `pkv:num->int64->num option`;
      `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
      `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_pkey_evp_sign", callee]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0] in
  let final_tac =
    TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          is_eq(concl th) && is_var(lhs(concl th)) &&
          fst(dest_var(lhs(concl th))) = "sg"))) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [S2N_PKEY_SIGN_FRAME_TAC; ASM_REWRITE_TAC[] THEN NO_TAC;
           DISJ1_TAC THEN
           W(fun (asl,w) ->
             let sg = find_term (fun t -> match strip_comb t with
                 (Var("SIGN",_),[_;_;Var("rnd",_)]) -> true
               | _ -> false) w in
             EXISTS_TAC sg THEN EXISTS_TAC `rnd:num`) THEN
           ASM_REWRITE_TAC[] THEN NO_TAC;
           DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC] in
  let assume_tac =
    DISCH_THEN(fun th ->
      let aligned,rest = CONJ_PAIR th in
      let size,rest = CONJ_PAIR rest in
      let spal,rest = CONJ_PAIR rest in
      let contract,rest = CONJ_PAIR rest in
      ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
      ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) in
  let rest_vars =
   [`stackpointer:int64`; `tga:int64`; `cnf:int64`; `cff:int64`;
    `sif:int64`; `sgf:int64`; `smf:int64`; `spf:int64`; `slf:int64`;
    `mpf:int64`; `dsf:int64`; `mdf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `pkv:num->int64->num option`; `scv:num->int64->evp_sign_ctx option`;
    `mpc:num->int64->int64`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  MAP_EVERY X_GEN_TAC
   [`pkey:int64`; `sig_alg:int32`; `st:int64`; `sig:int64`; `signfn:int64`;
    `epk:int64`; `k:num`; `ctx:int64`; `alg:num`; `bs:byte list`;
    `sd:int64`; `ssz:int32`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`;
    `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  (* The cases of the frame: a NULL sign function, a NULL key of AWS-LC *)
  ASM_CASES_TAC `signfn:int64 = word 0` THENL
   [(* The error report, with the frame of 16 bytes at the bottom of the  *)
    (* stack region (WORD_FORALL_OFFSET_TAC and ALLOC_STACK_TAC)           *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ARITH_RULE `sk + 224 = (sk + 208) + 16`] THEN
    WORD_FORALL_OFFSET_TAC 16 THEN MAP_EVERY X_GEN_TAC rest_vars THEN
    REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    assume_tac THEN ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN final_tac;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC rest_vars THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  assume_tac THEN
  MP_TAC(S2N_PKEY_SIGN_PC_NZ (layout "s2n_pkey_evp_sign")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
    lhand(concl th) = `signfn:int64 = word 0`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping (pkey:int64,24)
                     (word_sub stackpointer (word(sk + 224)),sk + 224)`
    then ASSUME_TAC(MATCH_MP S2N_PKEY_SIGN_SUBREGION
           (CONJ th (ARITH_RULE `8 <= 24`)))
    else NO_TAC) THEN
  ASM_CASES_TAC `epk:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `sig_alg:int32` `x1:int64` THEN
  run THEN TRY(pc_tac THEN run) THEN final_tac);;
