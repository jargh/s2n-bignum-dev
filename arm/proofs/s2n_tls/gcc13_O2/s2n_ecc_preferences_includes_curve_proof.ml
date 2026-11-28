(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ecc_preferences_includes_curve_spec.ml: the   *)
(* returns for a NULL prefs and an empty array, and the search loop, proved  *)
(* by the lemma S2N_ECCP_LOOP from its header (the label loop1), for an      *)
(* index i below the count whose predecessors do not match, by induction on  *)
(* the number of entries left: the entry i either matches (the result is 1), *)
(* or is the last one (the result is 0), or the loop comes back to the       *)
(* header with i + 1, from where the induction hypothesis is a big step. The *)
(* function writes no memory, so the array and the curves are given by the   *)
(* contents mem0 of the memory.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_preferences_includes_curve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_ecc_preferences_includes_curve"];;

(* ------------------------------------------------------------------------- *)
(* Zero extensions and the conditions of the branches.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCP_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_ECCP_ZX_CONV =
  SIMP_CONV[S2N_ECCP_ZX_GEN; VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_16;
            DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_ECCP_ZX_EQ = prove
 (`!x y:int16. word_zx x:int32 = word_zx y <=> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

(* The comparison of the code of a curve with iana (cmp w2, w1)              *)

let S2N_ECCP_CMP = prove
 (`!x y:int16.
     val(word_sub (word_zx(word_zx(word_zx x:int32):int64):int32)
                  (word_zx(word_zx(word_zx y:int32):int64):int32)) = 0 <=>
     x = y`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  SIMP_TAC[S2N_ECCP_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[S2N_ECCP_ZX_EQ]);;

(* The comparison of the next index with the count (cmp x0, x4)              *)

let S2N_ECCP_CMP2 = prove
 (`!i (c:byte).
     i < val c
     ==> (val(word_sub (word_add (word i) (word 1))
                       (word_zx(word_zx c:int32):int64)) = 0 <=>
          i + 1 = val c)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[S2N_ECCP_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(i + 1) MOD 2 EXP 64 = i + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

(* The 16-bit argument after "and w1, w1, #0xffff"                           *)

let S2N_ECCP_AND = prove
 (`!x1:int64.
     word_zx(word_and (word_zx x1:int32) (word 65535)):int64 =
     word_zx(word_zx(word_subword (word_zx x1:int32) (0,16):int16):int32)`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* No entry matches when the last one does not and those before it do not    *)

let S2N_ECCP_NOMATCH = prove
 (`!n i (ids:num->A) iana.
     (!j. j < i ==> ~(ids j = iana)) /\ ~(ids i = iana) /\ i + 1 = n
     ==> ~(?j. j < n /\ ids j = iana)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_ECCP_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header with the index i in x0, the code in x1 (zero    *)
(* extended), the array in x3 and the count in x4, to the return.            *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCP_LOOP_STMT =
 `!pc iana cnt curves cv ids returnaddress mem0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     (!i. i < val cnt
          ==> read (bytes64 (word_add curves (word(8 * i)))) mem0 = cv i /\
              read (bytes16(cv i)) mem0 = ids i)
     ==> !n i. i < val(cnt:byte) /\ val cnt <= i + n /\
               (!j. j < i ==> ~(ids j = iana))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s =
                   word(pc + s2n_ecc_preferences_includes_curve_loop1) /\
                   read X30 s = returnaddress /\
                   read X0 s = word i /\
                   read X1 s = word_zx(word_zx(iana:int16):int32) /\
                   read X3 s = curves /\
                   read X4 s = word_zx(word_zx cnt:int32) /\
                   read memory s = mem0)
              (\s. read PC s = returnaddress /\
                   read X0 s =
                   (if ?i. i < val cnt /\ ids i = iana then word 1
                    else word 0))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_ECCP_LOOP = prove
 (S2N_ECCP_LOOP_STMT,
  let ex = S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  (* The entry i of the array and the code of its curve *)
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `mem0:int64->byte`)) (concl th) &&
    not(S2N_ECCP_IS_ENSURES th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(word i:int64) = i` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `cnt:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    UNDISCH_TAC `i < val(cnt:byte)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add curves (word (8 * i)))) s0 = cv i /\
    read (memory :> bytes16 (cv i)) s0 = ids i`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--5) THEN
  ASM_CASES_TAC `ids(i:num) = iana:int16` THENL
   [(* A match: the result is 1 *)
    S2N_PC_TAC[S2N_ECCP_CMP] THEN
    ARM_STEPS_TAC ex (6--7) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  S2N_PC_TAC[S2N_ECCP_CMP] THEN ARM_STEPS_TAC ex (6--7) THEN
  MP_TAC(SPECL [`i:num`; `cnt:byte`] S2N_ECCP_CMP2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `i + 1 = val(cnt:byte)` THENL
   [(* The last entry: the result is 0 *)
    S2N_PC_TAC[] THEN
    ARM_STEPS_TAC ex (8--9) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`val(cnt:byte)`; `i:num`; `ids:num->int16`; `iana:int16`]
      S2N_ECCP_NOMATCH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* Back at the header with i + 1: the induction hypothesis *)
  S2N_PC_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check S2N_ECCP_IS_ENSURES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`prefs:int64`; `iana:int16`; `cnt:byte`;
    `curves:int64`; `cv:num->int64`; `ids:num->int16`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ASM_CASES_TAC `prefs:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL prefs *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(prefs:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The 16-bit argument as the low half of x1 *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `W1`)) (concl th))) THEN
  ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
  DISCH_TAC THEN
  ARM_STEPS_TAC ex (1--4) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV(fun t ->
    if is_eq t && is_comb(lhand t) && is_const(rator(lhand t)) &&
       fst(dest_const(rator(lhand t))) = "val"
    then S2N_ECCP_ZX_CONV t else failwith ""))) THEN
  ASM_CASES_TAC `val(cnt:byte) = 0` THENL
   [(* An empty array *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (5--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (5--7) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ECCP_AND]) THEN ASM_REWRITE_TAC[] THEN
  (* The search, from the header with the index 0 *)
  MP_TAC(SPECL [`pc:num`; `iana:int16`; `cnt:byte`; `curves:int64`;
                `cv:num->int64`; `ids:num->int16`; `returnaddress:int64`;
                `read memory s7`] S2N_ECCP_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`val(cnt:byte)`; `0`]) THEN
  ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
