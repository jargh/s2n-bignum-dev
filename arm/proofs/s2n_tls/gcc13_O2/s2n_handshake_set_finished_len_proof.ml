(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_set_finished_len_spec.ml: the cases *)
(* of conn, of len and of the recorded length, each a path simulated with    *)
(* S2N_HSFL_RUN_TAC, which steps with S2N_RUN_TAC and resolves the branches  *)
(* with the lemmas below. The length is the low byte of the ghost x1 of X1,  *)
(* and the code's 32-bit copy of it (and w1, w1, #0xff) is rewritten to the  *)
(* zero extension of that byte.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_set_finished_len_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_handshake_set_finished_len"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at with S2N_PC_TAC ths.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSFL_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HSFL_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HSFL_PC_COND g then
          (S2N_PC_TAC ths THEN
           (fun g' -> if S2N_HSFL_PC_COND g' then ALL_TAC g' else tac g')) g
        else ALL_TAC g)) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The length byte in its 32-bit and 64-bit copies, and the conditions of    *)
(* the branches on it.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HSFL_AND255 = prove
 (`!x:int64. word_and (word_zx x:int32) (word 255) =
             word_zx(word_zx(word_zx x:int32):byte):int32`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_HSFL_ZX8_EQ0 = prove
 (`!b:byte. (word_zx b:int32 = word 0 <=> b = word 0)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_HSFL_ZX8 = prove
 (`(!b:byte. word_zx(word_zx b:int32):byte = b) /\
   (!b:byte. word_zx(word_zx b:int64):byte = b) /\
   (!b:byte. word_zx(word_zx(word_zx b:int32):int64):byte = b) /\
   (!b:byte. val(word_zx b:int32) = val b) /\
   (!b:byte. val(word_zx b:int64) = val b)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN
  MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_HSFL_SUB_EQ0 = prove
 (`!a b:byte. (word_sub (word_zx a:int32) (word_zx b) = word 0 <=> a = b)`,
  REWRITE_TAC[WORD_SUB_EQ_0; GSYM VAL_EQ; S2N_HSFL_ZX8]);;

let S2N_HSFL_HI48 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 48:int32`] S2N_WORD_HI_LEMMA));;

let S2N_HSFL_THS =
  [VAL_EQ_0; S2N_HSFL_ZX8_EQ0; WORD_ZX_ZX_32_64; S2N_HSFL_HI48;
   S2N_HSFL_ZX8; S2N_HSFL_SUB_EQ0];;

(* ------------------------------------------------------------------------- *)
(* A path, once the cases are fixed.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HSFL_PATH_TAC =
  let ex = S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `len:byte = word_zx(word_zx (x1:int64):int32)`
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                    READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  S2N_HSFL_RUN_TAC run [VAL_EQ_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HSFL_AND255; WORD_ZX_ZX_32_64]) THEN
  S2N_HSFL_RUN_TAC run S2N_HSFL_THS THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; S2N_HSFL_ZX8]) THEN
  S2N_HSFL_RUN_TAC run S2N_HSFL_THS THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `len:byte`; `fl:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [S2N_HSFL_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `len:byte = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HSFL_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `48 < val(len:byte)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HSFL_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `fl:byte = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_HSFL_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `fl:byte = len` THEN ASM_REWRITE_TAC[] THEN
  S2N_HSFL_PATH_TAC);;
