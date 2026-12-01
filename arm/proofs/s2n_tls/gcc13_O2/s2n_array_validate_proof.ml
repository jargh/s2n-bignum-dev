(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_array_validate_spec.ml: the paths split       *)
(* before the simulation (a NULL array, a zero element size, an overflow of  *)
(* the product, a size below it, a nonzero size without the growable flag,   *)
(* and the valid arrays with and without a zero size), each simulated with   *)
(* S2N_RUN_TAC and the calls of s2n_blob_validate and s2n_mul_overflow (the  *)
(* 32-bit arguments of the latter in W0 and W1), with the branches resolved  *)
(* by the case facts.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ARRAY_VALIDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_array_validate"; "plt_tls_get_addr"];;

(* The address of the product in the frame is not NULL                       *)

let S2N_AV_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The simulation of a path, with the calls keyed by their entry addresses   *)
(* and the branches resolved with the theorems ths (at most n of them)       *)

let S2N_AV_RUN_TAC =
  let ex = S2N_ARRAY_VALIDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and mo = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let wregs k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read W0 s = len /\ read W1 s = es`)
     STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
      ALL_TAC] in
  let run =
    S2N_RUN_TAC (ex,
     [layout "s2n_calculate_stacktrace",
      (fun k -> cs [`pc:num`; `read X30 s`] k);
      layout "s2n_blob_validate",
      (fun k -> bv [`array:int64`; `pc:num`; `read X30 s`; `read SP s`;
                    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                    `ev:num`] k);
      layout "s2n_mul_overflow",
      (fun k -> wregs k THEN
                mo [`len:int32`; `es:int32`; `read X2 s`; `pc:num`;
                    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                    `ea:int64`; `el:num`; `ev:num`] k)]) in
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

let S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path ths =
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_AV_RUN_TAC ths THEN S2N_FINAL_TAC in
  let bth = [WORD_ZX_ZX_32_64; VAL_EQ_0; NOCARRY_WORD_SUB; NOT_LE;
             BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] in
  MAP_EVERY X_GEN_TAC
   [`array:int64`; `size:int32`; `g:byte`; `len:int32`; `es:int32`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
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
  (* A NULL array: the error report *)
  ASM_CASES_TAC `array:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN path []; ALL_TAC] THEN
  STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] (ASSUME `~(array:int64 = word 0)`))
  THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64)
                     (val(stackpointer:int64),64) (0,1)`
    then ASSUME_TAC(MATCH_MP (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_AV_NZ)
                      (CONJ th (ARITH_RULE `60 < 64`)))
    else NO_TAC) THEN
  (* A zero element size *)
  ASM_CASES_TAC `es:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path bth; ALL_TAC] THEN
  (* An overflow of the product *)
  ASM_CASES_TAC `2 EXP 32 <= val(len:int32) * val(es:int32)` THEN
  ASM_REWRITE_TAC[] THENL [path bth; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_mul (len:int32) (es:int32)) = val len * val es`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_MUL; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* The size against the product, then the growable flag *)
  ASM_CASES_TAC `val(size:int32) < val(len:int32) * val(es:int32)` THEN
  ASM_REWRITE_TAC[] THENL [path bth; ALL_TAC] THEN
  ASM_CASES_TAC `size:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `word_mul (len:int32) (es:int32) = word 0` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(size:int32) < val(len:int32) * val(es:int32))` THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      path ([VAL_WORD_0; WORD_SUB_REFL; INT_SUB_REFL] @ bth)];
    ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (g:byte)` THEN ASM_REWRITE_TAC[] THEN path bth);;
