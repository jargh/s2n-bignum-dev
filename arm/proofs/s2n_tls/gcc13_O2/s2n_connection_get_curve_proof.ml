(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_get_curve_spec.ml: the three error *)
(* reports (conn, sec or cs NULL), the path for a NULL curve, and the paths  *)
(* through the calls of s2n_kex_includes and s2n_handshake_type_check_flag,  *)
(* split before them on their results (and on kex being NULL, so that the    *)
(* facts about its fields are unconditional), with S2N_RUN_TAC; the results  *)
(* of the calls are resolved in their handlers, and the comparison of the    *)
(* version with 33 when the run stops at it.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_curve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_GET_CURVE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_get_curve"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the address of s2n_ecdhe is not NULL (it is not a multiple of     *)
(* 4096 apart from the image), zero extensions, the condition HI after a CMP *)
(* with 33, and the flag FULL_HANDSHAKE as bit 1.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_GC_ECDHE_NZ = prove
 (`!pc. aligned 4096 (word pc:int64)
        ==> ~(word(pc + data_s2n_ecdhe):int64 = word 0) /\
            ~(word 0 = word(pc + data_s2n_ecdhe):int64)`,
  GEN_TAC THEN
  REWRITE_TAC[MESON[] `~(a:int64 = b) /\ ~(b = a) <=> ~(a = b)`] THEN
  REWRITE_TAC[WORD_ADD; WORD_RULE
   `word_add x y = word 0 <=> x = word_neg y:int64`] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[]);;

let S2N_GC_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_GC_VAL_CONV =
  let conv = SIMP_CONV[S2N_GC_ZX_GEN; VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_16;
                       DIMINDEX_32; DIMINDEX_64; ARITH] in
  ONCE_DEPTH_CONV(fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "val"
    then conv t else failwith "S2N_GC_VAL_CONV");;

let S2N_GC_HI33 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_GC_FLAG2 = prove
 (`!h:int32. word_and (word 2) h = word 0 <=> ~bit 1 h`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_GC_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* The branch on the version (B.HI after CMP with 33)                        *)

let S2N_GC_BRANCH_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[S2N_GC_HI33] THEN CONV_TAC S2N_GC_VAL_CONV THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

(* The result of a call in X0 at the state s(k-1), resolved by the case      *)
(* assumptions                                                               *)

let S2N_GC_RESOLVE_X0_TAC k =
  let x0 = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = x0)) THEN
  ASM_REWRITE_TAC[S2N_GC_FLAG2] THEN DISCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_GET_CURVE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ki = sim S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cf = sim S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  in
  let cfcall k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W1 s = word 2`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    cf [`conn:int64`; `word 2:int32`; `htype:int32`; `pc:num`;
        `read X30 s`] k THEN
    S2N_GC_RESOLVE_X0_TAC k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_kex_includes",
    (fun k -> ki [`kex:int64`; `word(pc + data_s2n_ecdhe):int64`;
                  `h0:int64`; `h1:int64`; `pc:num`; `read X30 s`] k THEN
              S2N_GC_RESOLVE_X0_TAC k);
    layout "s2n_handshake_type_check_flag", cfcall]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let path =
    STRIP_TAC THEN S2N_GC_VALS_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    TRY(S2N_GC_BRANCH_TAC THEN run) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sec:int64`; `cs:int64`;
    `kex:int64`; `h0:int64`; `h1:int64`; `curve:int64`; `cname:int64`;
    `v:byte`; `htype:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_gc_named_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_GC_ECDHE_NZ aligned) THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  split `conn:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `sec:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `cs:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `curve:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `kex:int64 = word 0` THENL
   [split `33 < val(v:byte)` THEN path;
    split `kex = word(pc + data_s2n_ecdhe):int64 \/
           h0:int64 = word(pc + data_s2n_ecdhe) \/
           h1:int64 = word(pc + data_s2n_ecdhe)` THENL
     [split `bit 1 (htype:int32)` THENL
       [path; split `33 < val(v:byte)` THEN path];
      split `33 < val(v:byte)` THEN path]]);;
