(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_set_max_fragment_length_spec.ml:   *)
(* the paths for a NULL conn and a code above 4 (error reports), the code 0  *)
(* (the length unchanged) and the codes 1 to 4, split into their values, for *)
(* which the entry of the table is loaded through the GOT slot and the       *)
(* smaller of it and the length is stored (CSEL). The output buffer is not   *)
(* allocated, so the function returns after the store.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_max_fragment_length_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_set_max_fragment_length"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the zero extensions of the byte code, the condition HI after CMP  *)
(* with 4, the 16-bit length masked in a 32-bit register, the value stored   *)
(* after the CSEL (LS: the entry t at most the length), the length stored    *)
(* for the code 0, and the address of an entry of the table.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CSMFL_HI4 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA));;

let S2N_CSMFL_ZX8 = prove
 (`!b:byte. word_zx(word_zx(word_zx b:int32):int64):int32 = word_zx b /\
            word_zx(word_zx b:int32):int64 = word_zx b /\
            val(word_zx b:int32) = val b /\
            val(word_zx b:int64) = val b`,
  GEN_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64; GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 32`;
           ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 64`]);;

let S2N_CSMFL_MASK16 = prove
 (`!x:int64. val(word_and (word_zx x:int32) (word 65535)) =
             val(word_zx x:int16)`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `65535 = 2 EXP 16 - 1`; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSMFL_STORE = prove
 (`!(w:int32) t.
     val w < 65536 /\ t < 65536
     ==> word_zx(word_and (if ~(val w < t) then word t else w)
                          (word 65535)):int16 =
         word(MIN t (val w))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; ARITH_RULE `65535 = 2 EXP 16 - 1`] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_AND_MASK_WORD; VAL_WORD;
                  DIMINDEX_16; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `t < 65536 ==> t < 4294967296`;
               ARITH_RULE `~(w < t) ==> MIN t w = t`;
               ARITH_RULE `w < t ==> MIN t w = w`] THEN
  ASM_ARITH_TAC);;

let S2N_CSMFL_LEN = prove
 (`!x:int64. word_zx(word_zx(word_zx(word_and (word_zx x:int32) (word 65535))
                           :int64):int32):int16 = word_zx x`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; ARITH_RULE `65535 = 2 EXP 16 - 1`] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_AND_MASK_WORD; DIMINDEX_16;
              DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CSMFL_ADDR = prove
 (`!pc a b. word(pc + a + b):int64 = word_add (word(pc + a)) (word b)`,
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_CSMFL_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The path for a code k from 1 to 4. TABLE: the entry k of the table, from  *)
(* the precondition, at the address that the load computes. FIX: the value   *)
(* stored, the smaller of the entry t and the length (the condition LS of    *)
(* the CSEL after CMP is not HI).                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CSMFL_TABLE_TAC k =
  let kt = mk_small_numeral k in
  FIRST_ASSUM(MP_TAC o SPEC kt o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `s0:armstate`)) (concl th))) THEN
  REWRITE_TAC[S2N_CSMFL_ADDR] THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV)) THEN
  REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_CSMFL_FIX_TAC tm =
  let hi = GEN `b:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
             (ISPECL [mk_comb(`word:num->int32`, tm); `b:int32`]
                     S2N_WORD_HI_LEMMA)) in
  W(fun (asl,w) ->
    let s = rand w in
    let lhs = subst [s,`s:armstate`]
      `read (memory :> bytes16 (word_add conn (word 2064))) s` in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = lhs)) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; hi] THEN
    MP_TAC(ISPECL [`word_and (word_zx (x1:int64):int32) (word 65535)`; tm]
      S2N_CSMFL_STORE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[S2N_CSMFL_MASK16] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(ISPEC `word_zx (x1:int64):int16` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[S2N_CSMFL_MASK16] THEN DISCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1`
  and init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `len:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                      DIMINDEX_16] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
      ALL_TAC]
  and finish = S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE)
  and pcths = [S2N_CSMFL_ZX8; S2N_CSMFL_HI4] in
  let ktac k =
    let t = mk_small_numeral(el k [8087; 512; 1024; 2048; 4096]) in
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[s2n_mfl_code_to_length_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC EL_CONV)) THEN
    preserved THEN init THEN S2N_CSMFL_TABLE_TAC k THEN run THEN
    S2N_CSMFL_FIX_TAC t THEN finish in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `len:int16`; `code:byte`; `pc:num`;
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
  (* A NULL conn: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN preserved THEN init THEN run THEN finish; ALL_TAC] THEN
  STRIP_TAC THEN S2N_CSMFL_VALS_TAC THEN
  (* A code above 4: the error report *)
  ASM_CASES_TAC `4 < val(code:byte)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(val(code:byte) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `4 < val(code:byte)` THEN ARITH_TAC; ALL_TAC] THEN
    preserved THEN init THEN run THEN
    S2N_PC_TAC pcths THEN run THEN S2N_PC_TAC pcths THEN run THEN finish;
    ALL_TAC] THEN
  (* The code 0: the length is stored *)
  ASM_CASES_TAC `code:byte = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserved THEN init THEN run THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_CSMFL_LEN] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The codes 1 to 4 *)
  SUBGOAL_THEN
   `code:byte = word 1 \/ code = word 2 \/ code = word 3 \/ code = word 4`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(4 < val(code:byte))`; `~(code:byte = word 0)`] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THENL
   (map ktac [1; 2; 3; 4]));;
