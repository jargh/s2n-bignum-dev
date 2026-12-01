(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_array_get_spec.ml: the paths split before the *)
(* simulation by the outcome of s2n_array_validate, a NULL pointer ep and an *)
(* index out of range, each simulated with S2N_RUN_TAC and the call of       *)
(* s2n_array_validate (the 32-bit index as the low half of the ghost x1 of   *)
(* X1, so that the comparison resolves), and the address of the element from *)
(* the 32-bit product, which the checks keep below 2^32.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ARRAY_GET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_array_get"; "plt_tls_get_addr"];;

(* The simulation of a path, with the calls keyed by their entry addresses   *)
(* and the branches resolved with the theorems ths (at most 4 of them)       *)

let S2N_AG_RUN_TAC =
  let ex = S2N_ARRAY_GET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and av = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run =
    S2N_RUN_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k);
      layout "s2n_array_validate",
      (fun k -> av [`array:int64`; `size:int32`; `g:byte`; `len:int32`;
                    `es:int32`; `pc:num`; `read X30 s`; `read SP s`;
                    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                    `ev:num`] k)]) in
  fun ths ->
    let rec loop n =
      if n = 0 then ALL_TAC else
      W(fun (asl,w) ->
        let pct = mk_comb(`read PC:armstate->int64`,rand w) in
        let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = pct) asl))) in
        if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
        else ALL_TAC) in
    run THEN loop 4;;

(* The address of the element                                                *)

let S2N_AG_ADDR = prove
 (`!n (d:int64). n < 2 EXP 32
                 ==> word_add d (word_zx(word n:int32)) = word_add d (word n)`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `n < 2 EXP 32` THEN ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

(* The condition HI of the comparison of the length with the index           *)

let S2N_AG_HI = prove
 (`!a b:int32. val b <= val a /\ ~(a = b) <=> val b < val a`,
  REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC);;

let S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path ths =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `idx:int32` `x1:int64` THEN
    S2N_AG_RUN_TAC ths THEN S2N_FINAL_TAC in
  let bth = [WORD_ZX_ZX_32_64; VAL_EQ_0; NOCARRY_WORD_SUB; NOT_LE; NOT_LT;
             WORD_SUB_EQ_0; S2N_AG_HI; DIMINDEX_32; DIMINDEX_64; ARITH] in
  MAP_EVERY X_GEN_TAC
   [`array:int64`; `idx:int32`; `ep:int64`; `data:int64`;
    `size:int32`; `g:byte`; `len:int32`; `es:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  (* The errors of s2n_array_validate *)
  ASM_CASES_TAC `array:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path []; ALL_TAC] THEN
  STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(array:int64 = word 0)`))
  THEN
  ASM_CASES_TAC `es:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path bth; ALL_TAC] THEN
  ASM_CASES_TAC `2 EXP 32 <= val(len:int32) * val(es:int32)` THEN
  ASM_REWRITE_TAC[] THENL [path bth; ALL_TAC] THEN
  ASM_CASES_TAC `val(size:int32) < val(len:int32) * val(es:int32) \/
                 ~(size = word 0) /\ ~bit 0 (g:byte)` THEN
  ASM_REWRITE_TAC[] THENL [path bth; ALL_TAC] THEN
  (* A NULL ep, an index out of range, or the element *)
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path bth; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(ep:int64 = word 0)`))
  THEN
  ASM_CASES_TAC `val(len:int32) <= val(idx:int32)` THEN
  ASM_REWRITE_TAC[] THENL [path bth; ALL_TAC] THEN
  SUBGOAL_THEN `val(idx:int32) * val(es:int32) < 2 EXP 32` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN
    EXISTS_TAC `val(len:int32) * val(es:int32)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC[LE_REFL] THEN
      UNDISCH_TAC `~(val(len:int32) <= val(idx:int32))` THEN ARITH_TAC;
      UNDISCH_TAC `~(2 EXP 32 <= val(len:int32) * val(es:int32))` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  path bth THEN REWRITE_TAC[WORD_ZX_ZX_32_64; ADD_CLAUSES] THEN
  MATCH_MP_TAC S2N_AG_ADDR THEN ASM_REWRITE_TAC[]);;
