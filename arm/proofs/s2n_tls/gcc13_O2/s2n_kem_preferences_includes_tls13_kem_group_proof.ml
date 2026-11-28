(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_kem_preferences_includes_tls13_kem_group_spec.ml. The search loop is  *)
(* proved by the lemma S2N_KPI_LOOP from its header (the label loop1), by    *)
(* induction on the number of groups left, as S2N_SPS_LOOP2 of               *)
(* s2n_security_policy_supports_tls13_proof.ml: an iteration either finds    *)
(* the identifier, or ends the search at the last group, or comes back to    *)
(* the header with the next index, from where the induction hypothesis is    *)
(* used as a big step. The function writes no memory, so the lemma takes the *)
(* facts about the memory as facts about its contents mem0.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_preferences_includes_tls13_kem_group_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kem_preferences_includes_tls13_kem_group"];;

(* ------------------------------------------------------------------------- *)
(* Zero extensions and the conditions of the branches.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KPI_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_KPI_ZX_CONV =
  SIMP_CONV[S2N_KPI_ZX_GEN; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
            DIMINDEX_64; ARITH];;

(* The comparison of two identifiers through their zero extensions          *)

let S2N_KPI_EQ = prove
 (`!a b:int16. val(word_sub (word_zx a:int32) (word_zx b)) = 0 <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

(* The comparison of the next index with the count (cmp x0, x4)              *)

let S2N_KPI_CMP = prove
 (`!j (c:byte).
     j < val c
     ==> (val(word_sub (word_add (word j) (word 1))
                       (word_zx c:int64)) = 0 <=>
          j + 1 = val c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(j + 1) MOD 2 EXP 64 = j + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

(* No group matches when the last one does not and those before it do not    *)

let S2N_KPI_NOMATCH = prove
 (`!n i P.
     (!j. j < i ==> ~P j) /\ ~P i /\ i + 1 = n
     ==> ~(?j. j < n /\ P j)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_KPI_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* ------------------------------------------------------------------------- *)
(* The loop over the groups, from its header with the index j in x0, the     *)
(* identifier in x1, the array in x3 and the count in x4, to the return.     *)
(* ------------------------------------------------------------------------- *)

let S2N_KPI_LOOP_STMT =
 `!pc iana cnt groups g ids returnaddress mem0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     (!j. j < val cnt
          ==> read (bytes64 (word_add groups (word(8 * j)))) mem0 = g j /\
              read (bytes16 (word_add (g j) (word s2n_kem_group__iana_id)))
                   mem0 = ids j)
     ==> !m j. j < val(cnt:byte) /\ val cnt <= j + m /\
               (!k. k < j ==> ~(ids k = iana:int16))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s =
                   word(pc +
                        s2n_kem_preferences_includes_tls13_kem_group_loop1) /\
                   read X30 s = returnaddress /\
                   read X0 s = word j /\
                   read X1 s = word_zx(word_zx iana:int32) /\
                   read X3 s = groups /\
                   read X4 s = word_zx(word_zx cnt:int32) /\
                   read memory s = mem0)
              (\s. read PC s = returnaddress /\
                   read X0 s =
                   (if ?k. k < val cnt /\ ids k = iana
                    then word 1 else word 0))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_KPI_LOOP = prove
 (S2N_KPI_LOOP_STMT,
  let ex = S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `mem0:int64->byte`)) (concl th) &&
    not(S2N_KPI_IS_ENSURES th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `cnt:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    UNDISCH_TAC `j < val(cnt:byte)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add groups (word (8 * j)))) s0 = g j /\
    read (memory :> bytes16 (word_add (g j) (word 8))) s0 = ids j`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--5) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV(fun t ->
    match t with
      Comb(Const("word_zx",_),Comb(Const("word_zx",_),_)) ->
        S2N_KPI_ZX_CONV t
    | _ -> failwith "zx"))) THEN
  ASM_CASES_TAC `ids(j:num) = iana:int16` THENL
   [(* A match: the result is 1 *)
    S2N_PC_TAC[S2N_KPI_EQ] THEN
    ARM_STEPS_TAC ex (6--7) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  S2N_PC_TAC[S2N_KPI_EQ] THEN ARM_STEPS_TAC ex (6--7) THEN
  MP_TAC(SPECL [`j:num`; `cnt:byte`] S2N_KPI_CMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `j + 1 = val(cnt:byte)` THENL
   [(* The last group: the result is 0 *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (8--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`val(cnt:byte)`; `j:num`;
                  `\k. (ids:num->int16) k = iana`] S2N_KPI_NOMATCH) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* Back at the header with j + 1: the induction hypothesis *)
  S2N_PC_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j + 1` o check (fun th ->
    is_forall(concl th) && S2N_KPI_IS_ENSURES th)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k:num = j` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_RULE `word_add (word j) (word 1):int64 = word(j + 1)`]) THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof: a NULL kem_pref; no groups; the search from the group 0. The   *)
(* identifier is the low half of X1, which the code masks with 0xffff.       *)
(* ------------------------------------------------------------------------- *)

let S2N_KPI_VAL_ZX = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_KPI_MASK = prove
 (`!x:int64. word_and (word_zx x:int32) (word 65535) =
             word_zx(word_zx x:int16)`,
  CONV_TAC WORD_BLAST);;

let S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`kem_pref:int64`; `iana:int16`; `cnt:byte`;
    `groups:int64`; `g:num->int64`; `ids:num->int16`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ASM_CASES_TAC `kem_pref:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL kem_pref: the result is 0 *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `iana:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                    DIMINDEX_16] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(kem_pref:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_KPI_MASK]) THEN
  ASM_CASES_TAC `val(cnt:byte) = 0` THENL
   [(* No groups: the result is 0 *)
    ARM_STEPS_TAC ex [4] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_KPI_VAL_ZX] THEN
    ARM_STEPS_TAC ex (5--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [4] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_KPI_VAL_ZX] THEN
  ARM_STEPS_TAC ex (5--7) THEN
  MP_TAC(SPECL [`pc:num`; `word_zx(x1:int64):int16`; `cnt:byte`;
    `groups:int64`; `g:num->int64`; `ids:num->int16`; `returnaddress:int64`;
    `read memory s7`] S2N_KPI_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`val(cnt:byte)`; `0`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[LT] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
