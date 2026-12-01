(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_early_data_io_spec.ml: the call of         *)
(* s2n_conn_get_current_message_type, whose result mt (abbreviated, below    *)
(* 2^32 by S2N_IEDIO_TYPE_BOUND, as in s2n_is_hello_retry_message_proof.ml)  *)
(* is compared with APPLICATION_DATA, then the branches on the flag, the     *)
(* mode and the state, each resolved by a case split, and the final TST and  *)
(* CSET (S2N_IEDIO_TST, by BITBLAST_TAC).                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_early_data_io_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_EARLY_DATA_IO_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_is_early_data_io"];;

(* ------------------------------------------------------------------------- *)
(* The bound of the message types, their comparison with 20, and the test of *)
(* the states 3 and 5.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_IEDIO_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_IEDIO_EQ20 = prove
 (`!e. e < 2 EXP 32
       ==> (val(word_sub (word_zx (word e:int64):int32) (word 20)) = 0 <=>
            e = 20)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_IEDIO_TST = prove
 (`!eds:int32. word_and (word_sub eds (word 3)) (word 4294967293) = word 0 <=>
               eds = word 3 \/ eds = word 5`,
  BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IS_EARLY_DATA_IO_GCC13_O2_EXEC in
  let mtype = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex, [layout "s2n_conn_get_current_message_type",
     (fun k -> mtype [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
                      `hs12:num`; `pc:num`; `read X30 s`] k)]) in
  let pc = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] in
  let final =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[s2n_early_data_io_gcc13_O2; WORD_ZX_ZX_32_64; VAL_EQ_0;
                S2N_IEDIO_TST] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[COND_SWAP] THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `mode:int32`; `eds:int32`;
    `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `mt = s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
          (val(mn:int32))` THEN
  SUBGOAL_THEN `mt < 2 EXP 32` ASSUME_TAC THENL
   [EXPAND_TAC "mt" THEN MATCH_MP_TAC S2N_IEDIO_TYPE_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN
  run THEN
  ASM_CASES_TAC `mt = APPLICATION_DATA` THENL
   [(* The handshake is over *)
    S2N_PC_TAC[MATCH_MP S2N_IEDIO_EQ20 (ASSUME `mt < 2 EXP 32`)] THEN
    run THEN final;
    ALL_TAC] THEN
  S2N_PC_TAC[MATCH_MP S2N_IEDIO_EQ20 (ASSUME `mt < 2 EXP 32`)] THEN
  run THEN
  ASM_CASES_TAC `bit 9 (fl:int32)` THENL
   [(* Early data expected *)
    pc THEN run THEN final;
    ALL_TAC] THEN
  pc THEN run THEN
  ASM_CASES_TAC `mode:int32 = word S2N_CLIENT` THENL
   [(* A client *)
    pc THEN run THEN
    ASM_CASES_TAC `eds:int32 = word 1` THEN pc THEN run THEN final;
    (* A server *)
    pc THEN run THEN final]);;
