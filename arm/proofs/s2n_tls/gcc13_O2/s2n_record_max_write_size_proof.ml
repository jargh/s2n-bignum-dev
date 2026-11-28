(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_max_write_size_spec.ml: the error      *)
(* reports for a NULL conn and a NULL out, and the call of                   *)
(* s2n_handshake_type_check_flag, with the cases of its result and of the    *)
(* actual protocol version split before the simulation.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_max_write_size"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: bit 0 of the handshake type as s2n_handshake_type_check_flag      *)
(* tests it, the condition HI of CMP with 33, and the version byte           *)
(* zero-extended.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RMWS_BIT0 = BITBLAST_RULE
 `!h:int32. bit 0 h <=> ~(word_and (word 1) h = word 0)`;;

let S2N_RMWS_HI33 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_RMWS_VAL_ZX = prove
 (`!v:byte. val(word_zx v:int32) = val v`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

(* The value stored, an identity of 16-bit values computed in 32-bit and     *)
(* 64-bit registers, by val arithmetic modulo powers of 2 (WORD_BLAST takes  *)
(* too long on it).                                                          *)

let S2N_RMWS_ZX_ARITH_TAC =
  let mins =
    REWRITE_TAC[MOD_MOD_EXP_MIN; MIN] THEN
    CONV_TAC(DEPTH_CONV NUM_LE_CONV) THEN REWRITE_TAC[] in
  REWRITE_TAC[GSYM VAL_EQ; ARITH_RULE `65535 = 2 EXP 16 - 1`] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD; VAL_WORD;
              DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  mins THEN mins THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and cf = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_handshake_type_check_flag",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = word 1`)
       ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      cf [`conn:int64`; `word 1:int32`; `htype:int32`; `pc:num`;
          `read X30 s`] k)])
  and init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `mfl:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                      DIMINDEX_16] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
      ALL_TAC]
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RMWS_HI33; S2N_RMWS_VAL_ZX]
  and finish = S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE)
  and store =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    S2N_RMWS_ZX_ARITH_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `mfl:int16`; `out:int64`;
    `htype:int32`; `version:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_record_max_write_extra_gcc13_O2; S2N_RMWS_BIT0] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  (* A NULL conn or out: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  (* Not NEGOTIATED; otherwise TLS 1.3 or not *)
  ASM_CASES_TAC `word_and (word 1:int32) htype = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [init THEN run THEN store;
    ASM_CASES_TAC `33 < val(version:byte)` THEN ASM_REWRITE_TAC[] THEN
    init THEN run THEN branch THEN run THEN store]);;
