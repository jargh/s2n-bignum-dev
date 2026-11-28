(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_is_consumed_spec.ml: the test for     *)
(* NULL, the comparison of the cursors (resolved by S2N_PC_TAC from the case *)
(* facts, with the zero extensions of the loaded fields removed), and the    *)
(* negated tainted bit computed by EOR and UBFX.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_is_consumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_IS_CONSUMED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_is_consumed"];;

let S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_RUN_TAC (S2N_STUFFER_IS_CONSUMED_GCC13_O2_EXEC,[]) in
  (* The result from the tainted bit, with the case fact about it          *)
  let tainted =
    W(fun (asl,w) ->
      MAP_EVERY (fun (_,th) ->
        let c = concl th in
        if c = `bit 2 (fl:byte)` || c = `~bit 2 (fl:byte)`
        then MP_TAC th else ALL_TAC) asl) THEN
    BITBLAST_TAC in
  let finish =
    ENSURES_INIT_TAC "s0" THEN run THEN
    TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN run) THEN
    S2N_FINAL_TAC THEN TRY tainted in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `rc:int32`; `wc:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `rc:int32 = wc` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `bit 2 (fl:byte)` THEN ASM_REWRITE_TAC[] THEN finish;
    finish]);;
