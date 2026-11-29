(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_reserve_uint24_spec.ml: the move of   *)
(* the length 3 into w2 and the tail call of s2n_stuffer_reserve, whose      *)
(* statement for the length 3 gives the result.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint24_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RESERVE_UINT24_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_reserve_uint24"];;

(* The statement of s2n_stuffer_reserve for the length 3                     *)

let S2N_STUFFER_RESERVE_UINT24_RESERVE3 =
  let nums = prove
   (`val(word 3:byte) = 3 /\ ~(word 3:byte = word 0) /\
     word_zx(word 3:byte):int32 = word 3 /\
     REPLICATE 3 (word 0x77:byte) = [word 0x77; word 0x77; word 0x77]`,
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; REPLICATE]) in
  let th = S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`stuffer:int64`; `reservation:int64`]
   (REWRITE_RULE[nums]
     (SPEC `word 3:byte`
       (SPECL [`stuffer:int64`; `reservation:int64`] th)));;

let S2N_STUFFER_RESERVE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RESERVE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RESERVE_UINT24_GCC13_O2_EXEC in
  let rs = S2N_SUBROUTINE_SIM_TAC
            (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_STUFFER_RESERVE_UINT24_RESERVE3) in
  let tailcall =
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    SUBGOAL_THEN `read (W2 :> bottom_16 :> bottom_8) s2 = word 3`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rs [`stuffer:int64`; `reservation:int64`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] 3 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `reservation:int64`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [tailcall; ALL_TAC] THEN
  ASM_CASES_TAC `reservation:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [tailcall; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    tailcall;
    tailcall]);;
