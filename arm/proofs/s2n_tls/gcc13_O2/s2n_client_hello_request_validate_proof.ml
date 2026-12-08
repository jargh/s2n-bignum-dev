(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_hello_request_validate_spec.ml: the    *)
(* conditions of the conditional frame (NULL conn, the flag NEGOTIATED with  *)
(* a version above TLS 1.2, the mode) are split first, in the order in which *)
(* the code tests them; then each of the six paths is run with S2N_RUN_TAC.  *)
(* The call of s2n_handshake_type_check_flag is resolved in its handler by   *)
(* the case on bit 0 of the handshake type, the comparison of the version    *)
(* with 33 (B.HI) by a case assumption on the version, and the one of the    *)
(* mode with 1 (B.NE) by the assumption about the mode.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_request_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_hello_request_validate"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the flag NEGOTIATED (the test of s2n_handshake_type_check_flag    *)
(* with the flag 1 is bit 0), the double zero extension of a value through a *)
(* wider one, and the condition HI after a CMP with 33.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRV_FLAG = prove
 (`!x:int32. word_and (word 1) x = word 0 <=> ~bit 0 x`,
  BITBLAST_TAC);;

let S2N_CHRV_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_CHRV_VAL_CONV =
  let conv = SIMP_CONV[S2N_CHRV_ZX_GEN; VAL_WORD_ZX; DIMINDEX_8;
                       DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] in
  ONCE_DEPTH_CONV(fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "val"
    then conv t else failwith "S2N_CHRV_VAL_CONV");;

let S2N_CHRV_HI33 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The facts ~(val p = 0) for the pointers that are not NULL, which the      *)
(* simulation needs to resolve CBZ.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRV_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The result of s2n_handshake_type_check_flag in X0 at the state sk after   *)
(* the call, resolved by the case assumptions (NULL conn, bit 0 of the       *)
(* handshake type).                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRV_RESOLVE_X0_TAC k =
  let x0 = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = x0)) THEN
  ASM_REWRITE_TAC[S2N_CHRV_FLAG] THEN DISCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A branch on a comparison that the simulation could not resolve: the PC    *)
(* fact is rewritten, either with the HI33 lemma (the version, B.HI) or with *)
(* the zero-extension identities and the case assumptions (the mode, B.NE);  *)
(* the tactic fails if the PC stays conditional (so that the loop of the     *)
(* proof cannot run forever).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHRV_PC_THS = [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

let s2n_chrv_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_CHRV_PC_REWRITE_TAC rtac =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    rtac THEN DISCH_TAC THEN
    W(fun g -> if is_cond(s2n_chrv_pc g)
               then FAIL_TAC "S2N_CHRV_PC_REWRITE_TAC: unresolved"
               else ALL_TAC));;

let S2N_CHRV_BRANCH_TAC =
  FIRST
   [S2N_CHRV_PC_REWRITE_TAC
     (REWRITE_TAC[S2N_CHRV_HI33] THEN CONV_TAC S2N_CHRV_VAL_CONV THEN
      ASM_REWRITE_TAC[]);
    S2N_CHRV_PC_REWRITE_TAC (ASM_REWRITE_TAC S2N_CHRV_PC_THS)];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cf = sim S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let cfcall k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W1 s = word 1`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    cf [`conn:int64`; `word 1:int32`; `htype:int32`; `pc:num`;
        `read X30 s`] k THEN
    S2N_CHRV_RESOLVE_X0_TAC k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_handshake_type_check_flag", cfcall]) in
  let rec go g =
    (run THEN
     W(fun g' ->
       if is_cond(s2n_chrv_pc g')
       then S2N_CHRV_BRANCH_TAC THEN go
       else S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
            TRY(CONV_TAC WORD_RULE))) g in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    STRIP_TAC THEN S2N_CHRV_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN go in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `mode:int32`; `htype:int32`;
    `v:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `bit 0 (htype:int32)` THENL
   [split `33 < val(v:byte)` THENL
     [path; split `mode:int32 = word 1` THENL [path; path]];
    split `mode:int32 = word 1` THENL [path; path]]);;
