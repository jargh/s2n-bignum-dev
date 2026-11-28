(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_check_io_status_spec.ml: for a     *)
(* connection that is not NULL, the two calls of s2n_atomic_flag_test, then  *)
(* the paths by the source of the protocol version (the actual one, or the   *)
(* client's or the server's), the version up to TLS 1.2 or not, and the      *)
(* status 0 to 3 (one path each, the status a numeral) or above 3 (the       *)
(* branches resolved from 3 < val status). The result, a combination of the  *)
(* flags tested, is checked at the end for the four values of the flags.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_check_io_status"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the statuses 0 to 3; the branches for a status above 3 (the flags *)
(* of CMP with a constant k at most 3); the condition HI of CMP with 33; the *)
(* zero extensions of a byte; no status above 3 holds.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CCIS_STATUS_CASES = prove
 (`!status:int32. ~(3 < val status)
     ==> status = word 0 \/ status = word 1 \/ status = word 2 \/
         status = word 3`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `~(3 < n) <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[GSYM(REWRITE_RULE[th] (ISPEC `status:int32` WORD_VAL))]));;

let S2N_CCIS_NE = prove
 (`!a:int32 k. 3 < val a /\ k <= 3 ==> (a = word k <=> F)`,
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN UNDISCH_TAC `3 < val(a:int32)` THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_ARITH_TAC);;

let S2N_CCIS_LT = prove
 (`!k n. 3 < n /\ k <= 3 ==> (k < n <=> T) /\ (n <= k <=> F)`,
  ARITH_TAC);;

let S2N_CCIS_HI k =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; mk_comb(`word:num->int32`,mk_small_numeral k)]
     S2N_WORD_HI_LEMMA));;

let S2N_CCIS_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_CCIS_ZX8 = prove
 (`(!x:byte. val(word_zx x:int32) = val x) /\
   (!x:byte. word_zx x:int32 = word 0 <=> x = word 0) /\
   (!x:byte. word_zx(word_zx x:int64):int32 = word_zx x)`,
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC;
    CONV_TAC WORD_BLAST;
    GEN_TAC THEN MATCH_MP_TAC S2N_CCIS_ZX_ZX THEN
    REWRITE_TAC[DIMINDEX_8; DIMINDEX_64] THEN ARITH_TAC]);;

let S2N_CCIS_ABOVE = prove
 (`!status r w v. 3 < val status ==> ~s2n_io_status_gcc13_O2 status r w v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_io_status_gcc13_O2] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[COND_ID;
               ARITH_RULE `3 < n ==> ~(n <= 2) /\ ~(n = 0) /\ ~(n = 1) /\
                                    ~(n = 2) /\ ~(n = 3)`]);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls of s2n_atomic_flag_test for read_closed and     *)
(* write_closed (told apart by the address in x0), and the branches, by the  *)
(* case assumptions; S2N_CCIS_BRANCH_TAC fails if there is no branch or it   *)
(* is not resolved.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CCIS_RUN_TAC =
  let ex = S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_EXEC in
  let ft = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rcaddr = `word_add (conn:int64) (word s2n_connection__read_closed)` in
  S2N_RUN_TAC (ex,
   [layout "s2n_atomic_flag_test",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      let x0 = mk_comb(`read X0:armstate->int64`,s) in
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = x0 then
          if rand(concl th) = rcaddr then
            ft [rcaddr; `rc:int32`; `pc:num`; `read X30 s`] k
          else
            ft [`word_add (conn:int64) (word s2n_connection__write_closed)`;
                `wc:int32`; `pc:num`; `read X30 s`] k
        else NO_TAC))]);;

let S2N_CCIS_BRANCH_TAC =
  let pcfact w (_,th) =
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read PC:armstate->int64`,rand w) in
  let conditional_pc (asl,w) =
    try is_cond(rand(concl(snd(find (pcfact w) asl))))
    with Failure _ -> false in
  let resolved = W(fun gl ->
    if conditional_pc gl then FAIL_TAC "S2N_CCIS_BRANCH_TAC" else ALL_TAC)
  and simp_pc ths =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = pct)) THEN
      ASM_SIMP_TAC ths THEN DISCH_TAC) in
  W(fun gl ->
    if not(conditional_pc gl) then FAIL_TAC "S2N_CCIS_BRANCH_TAC"
    else
      TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CCIS_ZX8; NOT_LT; S2N_CCIS_HI 2;
                     S2N_CCIS_HI 3; S2N_CCIS_HI 33]) THEN
      TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_CCIS_ZX8; VAL_EQ_0;
                     WORD_SUB_EQ_0]) THEN
      (resolved ORELSE
       (simp_pc[S2N_CCIS_LT; S2N_CCIS_NE; ARITH] THEN resolved)));;

(* The result for the four values of the flags read_closed and write_closed. *)

let S2N_CCIS_RESULT_TAC =
  ASM_CASES_TAC `rc:int32 = word 0` THEN ASM_CASES_TAC `wc:int32 = word 0` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN
    (S2N_WARG_TAC `status:int32` `x1:int64` ORELSE
     FIRST_ASSUM(fun th ->
       if is_eq(concl th) && lhand(concl th) = `read W1 s0` then
         FIRST_ASSUM(fun xth ->
           if is_eq(concl xth) && lhand(concl xth) = `read X1 s0` then
             ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES;
               READ_COMPONENT_COMPOSE; READ_ZEROTOP_32; xth] th)
           else NO_TAC)
       else NO_TAC))
  and paths = S2N_CCIS_RUN_TAC THEN
              REPEAT(S2N_CCIS_BRANCH_TAC THEN S2N_CCIS_RUN_TAC)
  and finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    S2N_CCIS_RESULT_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `status:int32`; `rc:int32`;
    `wc:int32`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_connection_protocol_version_gcc13_O2] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_RUN_TAC (S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_EXEC,[]) THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The source of the protocol version, and the version up to TLS 1.2 *)
  (ASM_CASES_TAC `actual:byte = word 0` THENL
    [ASM_CASES_TAC `mode:int32 = word 1` THENL
      [ASM_CASES_TAC `val(cv:byte) <= 33`;
       ASM_CASES_TAC `val(sv:byte) <= 33`];
     ASM_CASES_TAC `val(actual:byte) <= 33`]) THEN
  ASM_REWRITE_TAC[] THEN
  (* The status *)
  (ASM_CASES_TAC `3 < val(status:int32)` THENL
    [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_CCIS_ABOVE th]);
     FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CCIS_STATUS_CASES) THEN
     STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
     REWRITE_TAC[s2n_io_status_gcc13_O2] THEN
     CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
     ASM_REWRITE_TAC[ARITH]]) THEN
  init THEN paths THEN finish);;
