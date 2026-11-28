(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_select_certs_for_server_auth_spec.ml: the     *)
(* error reports for a NULL conn and a NULL scheme, then the two ways to the *)
(* type of certificate (s2n_null_sig_scheme, or the call of                  *)
(* s2n_signature_algorithm_get_pkey_type, which may fail) and the call of    *)
(* s2n_get_compatible_cert_chain_and_key, with the error report for a NULL   *)
(* certificate. The paths are simulated by S2N_RUN_TAC, after case splits on *)
(* the conditions of the frame.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_certs_for_server_auth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_select_certs_for_server_auth"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: an address in a region apart from 0 is not 0; the zero extension  *)
(* of a 64-bit numeral to 32 bits; the key types are at most 4.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SCFSA_NONZERO = prove
 (`!(a:int64) n k. nonoverlapping (word 0,1) (a,n) /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `k:num`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ARITH_TAC);;

let S2N_SCFSA_ZX_WORD = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCFSA_PKEY_TYPE_LE = prove
 (`!alg. s2n_sig_alg_pkey_type_gcc13_O2 alg <= 4`,
  GEN_TAC THEN REWRITE_TAC[s2n_sig_alg_pkey_type_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV);;

(* s2n_get_compatible_cert_chain_and_key for the type 0                      *)

let S2N_SCFSA_COMPATIBLE_0 =
  let th =
    S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  REWRITE_RULE[VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES; ARITH_RULE `0 < 4`]
   (SPEC `word 0:int32` (ONCE_REWRITE_RULE[SWAP_FORALL_THM] th));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let state k = mk_var("s"^string_of_int k,`:armstate`) in
  (* A 32-bit argument register from the 64-bit one, in the state sK *)
  let wreg_tac k tm =
    SUBGOAL_THEN (subst [state k,`s:armstate`] tm) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_SCFSA_ZX_WORD];
      ALL_TAC] in
  let pkey_tac k =
    wreg_tac (k - 1) `read W0 s = alg:int32` THEN
    sim S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`alg:int32`;
      `word_add (word_sub stackpointer (word 48)) (word 44):int64`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k
  and compat_tac k =
    wreg_tac (k - 1) `read W1 s = word ty:int32` THEN
    sim S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`conn:int64`; `word ty:int32`; `ex:byte`; `wc:byte`; `em:int64`;
      `wm:int64`; `config:int64`; `dc:int64`; `pc:num`; `read X30 s`] k
  and compat0_tac k =
    wreg_tac (k - 1) `read W1 s = word 0:int32` THEN
    sim S2N_SCFSA_COMPATIBLE_0
     [`conn:int64`; `ex:byte`; `wc:byte`; `em:int64`; `wm:int64`;
      `config:int64`; `dc:int64`; `pc:num`; `read X30 s`] k in
  let run subs =
    S2N_RUN_TAC (ex,
     (layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k)) :: subs) in
  (* S2N_RUN_TAC, and S2N_PC_TAC for the branches on the case facts that  *)
  (* the simulation does not decide, until the return                     *)
  let pc_is_cond (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    try is_cond(rand(concl(snd(find (fun (_,th) ->
          is_eq(concl th) && lhand(concl th) = pct) asl))))
    with Failure _ -> false in
  let rec run_all subs gl =
    (run subs THEN
     W(fun gl' ->
       if pc_is_cond gl' then
         S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
         W(fun gl'' -> if pc_is_cond gl'' then FAIL_TAC "run_all: branch"
                       else run_all subs)
       else ALL_TAC)) gl in
  let finish_tac subs =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run_all subs THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let disch_tac =
    REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    DISCH_THEN(fun th ->
      let aligned,rest = CONJ_PAIR th in
      let size,rest = CONJ_PAIR rest in
      let spal,rest = CONJ_PAIR rest in
      let contract,rest = CONJ_PAIR rest in
      ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
      ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
      STRIP_ASSUME_TAC rest) in
  let preserve_tac =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `scheme:int64`;
    `alg:int32`; `ex:byte`; `wc:byte`; `em:int64`; `wm:int64`;
    `config:int64`; `dc:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    disch_tac THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN finish_tac [];
    ALL_TAC] THEN
  ASM_CASES_TAC `scheme:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL scheme *)
    disch_tac THEN preserve_tac THEN finish_tac [];
    ALL_TAC] THEN
  disch_tac THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 48)) (word 44):int64 = word 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word 64):int64`; `64`; `60`]
      S2N_SCFSA_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `scheme:int64 = word(pc + data_s2n_null_sig_scheme)` THENL
   [(* s2n_null_sig_scheme: the type 0 *)
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[s2n_scfsa_cert_type_gcc13_O2; EQT_INTRO th] THEN
      ASSUME_TAC(REWRITE_RULE[th] (ASSUME `~(scheme:int64 = word 0)`))) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ARITH_RULE `~(4 <= 0)`] THEN
    ASM_CASES_TAC `s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0` THEN
    ASM_REWRITE_TAC[] THEN preserve_tac THEN
    finish_tac [layout "s2n_get_compatible_cert_chain_and_key",compat0_tac];
    ALL_TAC] THEN
  (* Another scheme: the key type of its signature algorithm *)
  FIRST_ASSUM(fun th -> REWRITE_TAC[s2n_scfsa_cert_type_gcc13_O2; th]) THEN
  ABBREV_TAC `ty = s2n_sig_alg_pkey_type_gcc13_O2 alg` THEN
  SUBGOAL_THEN `ty <= 4` ASSUME_TAC THENL
   [EXPAND_TAC "ty" THEN REWRITE_TAC[S2N_SCFSA_PKEY_TYPE_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `4 <= ty` THEN ASM_REWRITE_TAC[] THENL
   [(* No key type: the error of s2n_signature_algorithm_get_pkey_type *)
    SUBGOAL_THEN `~(ty < 4)` ASSUME_TAC THENL
     [UNDISCH_TAC `4 <= ty` THEN ARITH_TAC; ALL_TAC] THEN
    preserve_tac THEN
    finish_tac [layout "s2n_signature_algorithm_get_pkey_type",pkey_tac];
    ALL_TAC] THEN
  SUBGOAL_THEN `ty < 4 /\ val(word ty:int32) = ty` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(4 <= ty)` THEN ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `ty <= 4` THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0` THEN
  ASM_REWRITE_TAC[] THEN preserve_tac THEN
  finish_tac [layout "s2n_signature_algorithm_get_pkey_type",pkey_tac;
              layout "s2n_get_compatible_cert_chain_and_key",compat_tac]);;
