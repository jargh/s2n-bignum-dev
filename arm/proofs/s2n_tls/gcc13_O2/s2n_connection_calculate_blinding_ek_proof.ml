(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_calculate_blinding_ek_spec.ml: the *)
(* proof of the committed theorem (s2n_connection_calculate_blinding_        *)
(* proof.ml: the four tests for NULL, each with its error report, and the    *)
(* two ways of computing the bounds, with a multiplication by a magic        *)
(* constant for the lower bound), with the error code carried as a fact of   *)
(* the precondition: the two stores of the bounds are in regions that the    *)
(* statement keeps apart from the thread-local block, and the paths that     *)
(* report an error are those of the committed proof.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_calculate_blinding"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The lower bound: the high half of the product of n < 2^64 with            *)
(* 0xaaaaaaaaaaaaaaab, shifted right by one, is n DIV 3.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CBK_DIV3_NUM = prove
 (`!n. n < 18446744073709551616
       ==> ((n * 12297829382473034411) DIV 18446744073709551616) DIV 2 =
           n DIV 3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_DIV] THEN
  MP_TAC(SPECL [`n:num`; `3`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = n DIV 3` THEN ABBREV_TAC `r = n MOD 3` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `r * 12297829382473034411 + q` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_CBK_DIV3 = prove
 (`!n. n < 2 EXP 64
       ==> word_ushr (word((val(word n:int64) * 12297829382473034411) DIV
                           2 EXP 64):int64) 1 =
           (word(n DIV 3):int64)`,
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word n:int64) = n` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `(n * 12297829382473034411) DIV 18446744073709551616
                < 18446744073709551616` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; S2N_CBK_DIV3_NUM] THEN
  MATCH_MP_TAC(GSYM MOD_LT) THEN ASM_ARITH_TAC);;

(* The 32-bit field times 10^9 fits in 64 bits *)

let S2N_CBK_MBD_BOUND = prove
 (`!mbd:int32. val mbd * 1000000000 < 2 EXP 64`,
  GEN_TAC THEN MP_TAC(ISPEC `mbd:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

(* The result -1 of a failure is not 0: the clause of the EK variant (result *)
(* 0 ==> the code is kept) is vacuous on the error paths.                    *)

let S2N_CBK_M1_NZ = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The simulation: the error reports (S2N_RUN_TAC, with the call of          *)
(* s2n_calculate_stacktrace) and the branches on the four pointers and the   *)
(* flag.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CBK_RUN_TAC =
  let ex = S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

let S2N_CBK_DRIVE_TAC =
  let rec loop k =
    if k = 0 then ALL_TAC else
    S2N_CBK_RUN_TAC THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN loop (k - 1)) in
  loop 6;;

let S2N_CBK_PREP_TAC =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ASSUME_TAC S2N_CBK_M1_NZ;;

(* The end of a path: the frame, and the bounds from the configuration *)

let S2N_CBK_FINAL_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; ADD_CLAUSES] THEN
  TRY(MATCH_MP_TAC S2N_CBK_DIV3 THEN
      REWRITE_TAC[S2N_CBK_MBD_BOUND]);;

let S2N_CBK_PATH_TAC =
  S2N_CBK_PREP_TAC THEN S2N_CBK_DRIVE_TAC THEN S2N_CBK_FINAL_TAC;;

let S2N_CBK_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `minp:int64`; `maxp:int64`; `cfg:int64`; `cfw:int32`;
    `mbd:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `e0:int32`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest);;

let S2N_CBK_MAIN_TAC =
  S2N_CBK_INTRO_TAC THEN
  (* The four tests for NULL, in the order of the code *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CBK_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `minp:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CBK_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `maxp:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CBK_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_CBK_PATH_TAC; ALL_TAC] THEN
  (* The bounds: the defaults or those of the configuration *)
  ASM_CASES_TAC `bit 19 (cfw:int32)` THEN
  ASM_REWRITE_TAC[s2n_blinding_min_gcc13_O2; s2n_blinding_max_gcc13_O2] THEN
  S2N_CBK_PATH_TAC;;

let S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CBK_MAIN_TAC);;
