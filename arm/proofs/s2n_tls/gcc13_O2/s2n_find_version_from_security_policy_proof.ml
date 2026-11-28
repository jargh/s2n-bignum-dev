(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_find_version_from_security_policy_spec.ml.    *)
(* The search loop is proved by the lemma S2N_FVSP_LOOP from its header (the *)
(* label loop1), by induction on the number of entries left, as              *)
(* S2N_SPS_LOOP1 of s2n_security_policy_supports_tls13_proof.ml: an          *)
(* iteration either finds the policy, or ends the search at the NULL version *)
(* after the named entries, or comes back to the header with the next entry, *)
(* from where the induction hypothesis is used as a big step. The function   *)
(* writes no memory, so the lemma takes the facts about the memory as facts  *)
(* about its contents mem0.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_version_from_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_find_version_from_security_policy"];;

(* ------------------------------------------------------------------------- *)
(* Addresses, the tests and the end of the search.                           *)
(* ------------------------------------------------------------------------- *)

(* word(pc + k) as word_add (word pc) (word k), for the variable pc only     *)

let S2N_FVSP_PC_CONV =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  fun t -> match t with
     Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k)) ->
       REWR_CONV wth t
   | _ -> failwith "S2N_FVSP_PC_CONV";;

(* The address of the next policy pointer                                    *)

let S2N_FVSP_NEXT_ADDR = prove
 (`!pc i. word_add (word_add (word pc)
                     (word (data_security_policy_selection + 24 * i + 8)))
                   (word 24):int64 =
          word_add (word pc)
                   (word (data_security_policy_selection + 24 * (i + 1) + 8))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* No entry matches when the last one does not and those before it do not    *)

let S2N_FVSP_NOMATCH = prove
 (`!n i P.
     (!j. j < i ==> ~P j) /\ ~P i /\ i + 1 = n
     ==> ~(?j. j < n /\ P j)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_FVSP_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* A fact !i. ... about the function f and mem0 (not the theorem of a loop)  *)

let S2N_FVSP_IS_MEM0_FACT name th =
  is_forall(concl th) &&
  can (find_term ((=) (mk_var(name,`:num->int64`)))) (concl th) &&
  can (find_term ((=) `mem0:int64->byte`)) (concl th) &&
  not(S2N_FVSP_IS_ENSURES th);;

(* ------------------------------------------------------------------------- *)
(* The search of the table, from its header with the version of the entry i  *)
(* in x0, the address of its policy pointer in x1 and policy in x3, to the   *)
(* return.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_FVSP_LOOP_STMT =
 `!pc policy n ver pol returnaddress mem0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0)) /\
     (!i. i <= n
          ==> read (bytes64 (word_add (word pc)
                (word(data_security_policy_selection + 24 * i)))) mem0 =
              ver i) /\
     (!i. i < n
          ==> read (bytes64 (word_add (word pc)
                (word(data_security_policy_selection + 24 * i + 8)))) mem0 =
              pol i)
     ==> !m i. i < n /\ n <= i + m /\ (!j. j < i ==> ~(pol j = policy))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s =
                   word(pc + s2n_find_version_from_security_policy_loop1) /\
                   read X30 s = returnaddress /\
                   read X0 s = ver i /\
                   read X1 s = word_add (word pc)
                     (word(data_security_policy_selection + 24 * i + 8)) /\
                   read X3 s = policy /\
                   read memory s = mem0)
              (\s. read PC s = returnaddress /\
                   read X0 s =
                   (if ?j. j < n /\ pol j = policy
                    then ver(minimal j. j < n /\ pol j = policy)
                    else word(pc + rodata_string_unknown)))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_FVSP_LOOP = prove
 (S2N_FVSP_LOOP_STMT,
  let ex = S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  (* The policy pointer of the entry i and the version of the entry i + 1 *)
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (S2N_FVSP_IS_MEM0_FACT "pol")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i + 1` o check (S2N_FVSP_IS_MEM0_FACT "ver")) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word pc)
      (word(data_security_policy_selection + 24 * i + 8)))) s0 = pol i /\
    read (memory :> bytes64 (word_add (word pc)
      (word ((data_security_policy_selection + 24 * i + 8) + 16)))) s0 =
    ver(i + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM ADD_ASSOC;
      ARITH_RULE `(1141744 + 24 * i + 8) + 16 = 1141744 + 24 * (i + 1)`];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--4) THEN
  ASM_CASES_TAC `pol(i:num) = policy:int64` THENL
   [(* A match: the version of the entry *)
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ARM_STEPS_TAC ex [5] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?j. j < n /\ pol j = policy:int64`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(minimal j. j < n /\ pol j = policy:int64) = i`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MINIMAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ARM_STEPS_TAC ex (5--6) THEN
  ASM_CASES_TAC `ver(i + 1) = word 0:int64` THENL
   [(* The end of the named entries: "unknown" *)
    S2N_PC_TAC[VAL_EQ_0] THEN
    SUBGOAL_THEN `i + 1 = n` ASSUME_TAC THENL
     [ASM_CASES_TAC `i + 1 < n` THENL [ALL_TAC; S2N_VAL_ARITH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ver:num->int64`))
        (concl th) && not(can (find_term ((=) `mem0:int64->byte`))
        (concl th)))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex [7] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (8--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `i:num`; `\j. (pol:num->int64) j = policy`]
      S2N_FVSP_NOMATCH) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* Back at the header with i + 1: the induction hypothesis *)
  S2N_PC_TAC[VAL_EQ_0] THEN
  SUBGOAL_THEN `~(i + 1 = n)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ver(i + 1) = word 0:int64)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
    is_forall(concl th) && S2N_FVSP_IS_ENSURES th)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_FVSP_NEXT_ADDR]) THEN
  ARM_BIGSTEP_TAC ex "s7" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof: an empty table ("unknown" at once); the search from the entry  *)
(* 0.                                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`policy:int64`; `n:num`; `ver:num->int64`;
    `pol:num->int64`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_fvsp_version_gcc13_O2] THEN
  STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `ver:num->int64`)) (concl th) &&
    can (find_term ((=) `s0:armstate`)) (concl th))) THEN
  REWRITE_TAC[LE_0; MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC THEN
  S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (2--4) THEN
  ASM_CASES_TAC `ver 0 = word 0:int64` THENL
   [(* An empty table: "unknown" *)
    S2N_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex [5] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (6--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL
     [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ver:num->int64`))
        (concl th) &&
        not(can (find_term (fun t -> is_var t && type_of t = `:armstate`))
                (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[LT] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The search, from the header with the entry 0 *)
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex [5] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (6--7) THEN
  MP_TAC(SPECL [`pc:num`; `policy:int64`; `n:num`; `ver:num->int64`;
    `pol:num->int64`; `returnaddress:int64`; `read memory s7`]
    S2N_FVSP_LOOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_FVSP_PC_CONV)) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `0`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[LT] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ARITH_RULE `1141744 + 24 * 0 + 8 = 1141752`] THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
