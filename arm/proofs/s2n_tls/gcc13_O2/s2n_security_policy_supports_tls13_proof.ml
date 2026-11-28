(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_security_policy_supports_tls13_spec.ml. The   *)
(* two search loops are proved by lemmas from their headers, by induction on *)
(* the number of entries left, as in s2n_ecc_preferences_includes_curve_     *)
(* proof.ml: S2N_SPS_LOOP2 for the suites of the cipher preferences (the     *)
(* label loop2), S2N_SPS_FALLBACK for the code from the label join2 that     *)
(* examines a policy that is not in the table (up to and through loop2), and *)
(* S2N_SPS_LOOP1 for the table (the label loop1), which takes the theorem of *)
(* the fallback as a hypothesis for its exit at the end of the named         *)
(* entries. The function writes no memory, so the lemmas take the facts      *)
(* about the memory as facts about its contents mem0; the facts that a path  *)
(* needs are turned into facts about the state before it is simulated (the   *)
(* simulation drops facts about mem0).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_security_policy_supports_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_security_policy_supports_tls13"];;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, addresses and the conditions of the branches.            *)
(* ------------------------------------------------------------------------- *)

let S2N_SPS_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

(* val of chains of zero extensions, on the values of the tests             *)

let S2N_SPS_VAL_CONV =
  let conv = SIMP_CONV[S2N_SPS_ZX_GEN; VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_16;
                       DIMINDEX_32; DIMINDEX_64; ARITH] in
  ONCE_DEPTH_CONV(fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "val"
    then conv t else failwith "S2N_SPS_VAL_CONV");;

(* word(pc + k) as word_add (word pc) (word k), for the variable pc only     *)

let S2N_SPS_PC_CONV =
  let wth = INST_TYPE [`:64`,`:N`] WORD_ADD in
  fun t -> match t with
     Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),k)) ->
       REWR_CONV wth t
   | _ -> failwith "S2N_SPS_PC_CONV";;

(* The address of an entry (x4 + 24 * i) and of the next policy pointer      *)

let S2N_SPS_ENTRY_ADDR = prove
 (`!pc i. word_add (word_add (word pc) (word 1141744))
           (word_shl (word_add (word i) (word_shl (word i) 1)) 3):int64 =
          word_add (word pc) (word (1141744 + 24 * i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let S2N_SPS_NEXT_ADDR = prove
 (`!pc i. word_add (word_add (word pc) (word (1141744 + 24 * i + 8)))
                   (word 24):int64 =
          word_add (word pc) (word (1141744 + 24 * (i + 1) + 8))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* The byte of flags is the low byte of the 64-bit word that the code loads, *)
(* and the result is its bit 2 (ubfx w0, w0, #2, #1)                         *)

let S2N_SPS_BYTE_OF_WORD = prove
 (`!(a:int64) m. read (bytes8 a) m = word_zx(read (bytes64 a) m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes64; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_64] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; MOD_MOD_EXP_MIN] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 8 = 8`;
              ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SPS_UBFX = prove
 (`!w:int64. word_zx(word_subword (word_zx w:int32) (2,1):int32):int64 =
             (if bit 2 (word_zx w:byte) then word 1 else word 0)`,
  GEN_TAC THEN REWRITE_TAC[WORD_EQ_BITS_ALT; DIMINDEX_64] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[BIT_WORD_ZX; BIT_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_32;
              DIMINDEX_64] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BIT_WORD_1; BIT_WORD_0] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The condition HI of the comparison with S2N_TLS12 (cmp w1, #0x21)        *)

let S2N_SPS_HI33 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

(* The comparison of the next index with the count (cmp x0, x3)              *)

let S2N_SPS_CMP2 = prove
 (`!i (c:int16).
     i < val c
     ==> (val(word_sub (word_add (word i) (word 1))
                       (word_zx(word_zx c:int32):int64)) = 0 <=>
          i + 1 = val c)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[S2N_SPS_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM WORD_ADD] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(i + 1) MOD 2 EXP 64 = i + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]);;

(* No entry matches when the last one does not and those before it do not    *)

let S2N_SPS_NOMATCH = prove
 (`!n i P.
     (!j. j < i ==> ~P j) /\ ~P i /\ i + 1 = n
     ==> ~(?j. j < n /\ P j)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_SPS_IS_ENSURES th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
      (concl th);;

(* A fact !i. ... about the function f and mem0 (not the theorem of a loop)  *)

let S2N_SPS_IS_MEM0_FACT name th =
  is_forall(concl th) &&
  can (find_term ((=) (mk_var(name,`:num->int64`)))) (concl th) &&
  can (find_term ((=) `mem0:int64->byte`)) (concl th) &&
  not(S2N_SPS_IS_ENSURES th);;

(* ------------------------------------------------------------------------- *)
(* The loop over the suites of the cipher preferences, from its header with  *)
(* the index j in x0, the array in x2 and the count in x3, to the return.    *)
(* ------------------------------------------------------------------------- *)

let S2N_SPS_LOOP2_STMT =
 `!pc cnt suites cs mrv returnaddress mem0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     (!j. j < val cnt
          ==> read (bytes64 (word_add suites (word(8 * j)))) mem0 = cs j /\
              read (bytes8 (word_add (cs j) (word 100))) mem0 = mrv j)
     ==> !m j. j < val(cnt:int16) /\ val cnt <= j + m /\
               (!k. k < j ==> ~(S2N_TLS12 < val(mrv k:byte)))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s =
                   word(pc + s2n_security_policy_supports_tls13_loop2) /\
                   read X30 s = returnaddress /\
                   read X0 s = word j /\
                   read X2 s = suites /\
                   read X3 s = word_zx(word_zx cnt:int32) /\
                   read memory s = mem0)
              (\s. read PC s = returnaddress /\
                   read X0 s =
                   (if ?k. k < val cnt /\ S2N_TLS12 < val(mrv k)
                    then word 1 else word 0))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SPS_LOOP2 = prove
 (S2N_SPS_LOOP2_STMT,
  let ex = S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (S2N_SPS_IS_MEM0_FACT "cs")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(word j:int64) = j` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `cnt:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    UNDISCH_TAC `j < val(cnt:int16)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add suites (word (8 * j)))) s0 = cs j /\
    read (memory :> bytes8 (word_add (cs j) (word 100))) s0 = mrv j`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--5) THEN S2N_PC_TAC[S2N_SPS_HI33] THEN
  RULE_ASSUM_TAC(CONV_RULE S2N_SPS_VAL_CONV) THEN
  ASM_CASES_TAC `S2N_TLS12 < val(mrv(j:num):byte)` THENL
   [(* A suite for TLS 1.3: the result is 1 *)
    S2N_PC_TAC[] THEN
    ARM_STEPS_TAC ex (6--7) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (6--7) THEN
  MP_TAC(SPECL [`j:num`; `cnt:int16`] S2N_SPS_CMP2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `j + 1 = val(cnt:int16)` THENL
   [(* The last suite: the result is 0 *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (8--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`val(cnt:int16)`; `j:num`;
                  `\k. S2N_TLS12 < val((mrv:num->byte) k)`]
      S2N_SPS_NOMATCH) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* Back at the header with j + 1: the induction hypothesis *)
  S2N_PC_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j + 1` o check (fun th ->
    is_forall(concl th) && S2N_SPS_IS_ENSURES th)) THEN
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
(* The examination of a policy that is not in the table, from the label     *)
(* join2 with the policy in x0, to the return.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_SPS_FALLBACK_STMT =
 `!pc policy cp cnt suites cs mrv returnaddress mem0.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     read (bytes64 (word_add policy (word 8))) mem0 = cp /\
     (~(cp = word 0)
      ==> read (bytes16 cp) mem0 = cnt /\
          read (bytes64 (word_add cp (word 8))) mem0 = suites /\
          (!j. j < val cnt
               ==> read (bytes64 (word_add suites (word(8 * j)))) mem0 =
                   cs j /\
                   read (bytes8 (word_add (cs j) (word 100))) mem0 = mrv j))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_security_policy_supports_tls13_join2) /\
               read X30 s = returnaddress /\
               read X0 s = policy /\
               read memory s = mem0)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(cp = word 0) /\
                   (?j. j < val(cnt:int16) /\ S2N_TLS12 < val(mrv j:byte))
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SPS_FALLBACK = prove
 (S2N_SPS_FALLBACK_STMT,
  let ex = S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `cp:int64 = word 0` THENL
   [(* NULL cipher preferences: the result is 0 *)
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add policy (word 8))) s0 = cp`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--4) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `cnt:int16`; `suites:int64`; `cs:num->int64`;
                `mrv:num->byte`; `returnaddress:int64`; `mem0:int64->byte`]
    S2N_SPS_LOOP2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add policy (word 8))) s0 = cp /\
    read (memory :> bytes16 cp) s0 = cnt /\
    read (memory :> bytes64 (word_add cp (word 8))) s0 = suites`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(cp:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--4) THEN RULE_ASSUM_TAC(CONV_RULE S2N_SPS_VAL_CONV) THEN
  ASM_CASES_TAC `val(cnt:int16) = 0` THENL
   [(* No suites: the result is 0 *)
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (5--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (5--7) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`val(cnt:int16)`; `0`] o check (fun th ->
    is_forall(concl th) && S2N_SPS_IS_ENSURES th)) THEN
  ANTS_TAC THENL [REWRITE_TAC[LT] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The search of the table, from its header with the policy in x0, the       *)
(* address of the policy pointer of the entry i in x1, i in x2 and the page  *)
(* of the table in x4, to the return; fbres is the result of the fallback.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SPS_LOOP1_STMT =
 `!pc policy n ver pol fl returnaddress mem0 fbres.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     ver n = word 0 /\ (!i. i < n ==> ~(ver i = word 0)) /\
     (!i. i <= n
          ==> read (bytes64 (word_add (word pc)
                (word(data_security_policy_selection + 24 * i)))) mem0 =
              ver i) /\
     (!i. i < n
          ==> read (bytes64 (word_add (word pc)
                (word(data_security_policy_selection + 24 * i + 8)))) mem0 =
              pol i /\
              read (bytes8 (word_add (word pc)
                (word(data_security_policy_selection + 24 * i + 16)))) mem0 =
              fl i) /\
     ensures arm
      (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
           read PC s = word(pc + s2n_security_policy_supports_tls13_join2) /\
           read X30 s = returnaddress /\
           read X0 s = policy /\
           read memory s = mem0)
      (\s. read PC s = returnaddress /\ read X0 s = fbres)
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)
     ==> !m i. i < n /\ n <= i + m /\ (!j. j < i ==> ~(pol j = policy))
         ==> ensures arm
              (\s. aligned_bytes_loaded s (word pc)
                     s2n_tls_libs2n_gcc13_O2_mc /\
                   read PC s =
                   word(pc + s2n_security_policy_supports_tls13_loop1) /\
                   read X30 s = returnaddress /\
                   read X0 s = policy /\
                   read X1 s = word_add (word pc)
                     (word(data_security_policy_selection + 24 * i + 8)) /\
                   read X2 s = word i /\
                   read X4 s = word_add (word pc) (word 1138688) /\
                   read memory s = mem0)
              (\s. read PC s = returnaddress /\
                   read X0 s =
                   (if ?j. j < n /\ pol j = policy
                    then (if bit 2 (fl(minimal j. j < n /\ pol j = policy))
                          then word 1 else word 0)
                    else fbres))
              (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SPS_LOOP1 = prove
 (S2N_SPS_LOOP1_STMT,
  let ex = S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  (* The fields of the entry i and the version of the entry i + 1 *)
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (S2N_SPS_IS_MEM0_FACT "pol")) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i + 1` o check (S2N_SPS_IS_MEM0_FACT "ver")) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ABBREV_TAC `w64 = read (bytes64 (word_add (word pc)
    (word (data_security_policy_selection + 24 * i + 16))))
    (mem0:int64->byte)` THEN
  SUBGOAL_THEN `fl(i:num) = word_zx(w64:int64):byte` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `fl(i:num):byte`
      then SUBST1_TAC(SYM th) else failwith "fl") THEN
    EXPAND_TAC "w64" THEN REWRITE_TAC[S2N_SPS_BYTE_OF_WORD];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add (word pc)
      (word(data_security_policy_selection + 24 * i + 8)))) s0 = pol i /\
    read (memory :> bytes64 (word_add (word pc)
      (word ((data_security_policy_selection + 24 * i + 8) + 16)))) s0 =
    ver(i + 1) /\
    read (memory :> bytes64 (word_add (word pc)
      (word ((data_security_policy_selection + 24 * i) + 16)))) s0 = w64`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM ADD_ASSOC;
      ARITH_RULE `(1141744 + 24 * i + 8) + 16 = 1141744 + 24 * (i + 1)`] THEN
    EXPAND_TAC "w64" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--4) THEN
  ASM_CASES_TAC `pol(i:num) = policy:int64` THENL
   [(* A match: the flag supports_tls13 of the entry *)
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ARM_STEPS_TAC ex (5--7) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_SPS_ENTRY_ADDR]) THEN
    ARM_STEPS_TAC ex (8--10) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_SPS_UBFX] THEN
    SUBGOAL_THEN `?j. j < n /\ pol j = policy:int64`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(minimal j. j < n /\ pol j = policy:int64) = i`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MINIMAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ARM_STEPS_TAC ex (5--7) THEN
  ASM_CASES_TAC `ver(i + 1) = word 0:int64` THENL
   [(* The end of the named entries: the fallback *)
    S2N_PC_TAC[VAL_EQ_0] THEN
    SUBGOAL_THEN `i + 1 = n` ASSUME_TAC THENL
     [ASM_CASES_TAC `i + 1 < n` THENL [ALL_TAC; S2N_VAL_ARITH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ver:num->int64`))
        (concl th) && not(can (find_term ((=) `mem0:int64->byte`))
        (concl th)))) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      S2N_SPS_IS_ENSURES th && not(is_forall(concl th)))) THEN
    ARM_BIGSTEP_TAC ex "s8" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `i:num`; `\j. (pol:num->int64) j = policy`]
      S2N_SPS_NOMATCH) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* Back at the header with i + 1: the induction hypothesis *)
  S2N_PC_TAC[VAL_EQ_0] THEN
  SUBGOAL_THEN `~(i + 1 = n)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ver(i + 1) = word 0:int64)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o check (fun th ->
    is_forall(concl th) && S2N_SPS_IS_ENSURES th)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_SPS_NEXT_ADDR;
    WORD_RULE `word_add (word i) (word 1):int64 = word(i + 1)`]) THEN
  ARM_BIGSTEP_TAC ex "s8" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof: a NULL policy; an empty table (the fallback at once); the      *)
(* search from the entry 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_EXEC in
  (* The theorem of the fallback at the state sk *)
  let fallback_tac k =
    MP_TAC(SPECL [`pc:num`; `policy:int64`; `cp:int64`; `cnt:int16`;
                  `suites:int64`; `cs:num->int64`; `mrv:num->byte`;
                  `returnaddress:int64`;
                  mk_comb(`read memory:armstate->int64->byte`,
                          mk_var("s"^string_of_int k,`:armstate`))]
      S2N_SPS_FALLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]; ALL_TAC] in
  MAP_EVERY X_GEN_TAC [`policy:int64`; `n:num`; `ver:num->int64`;
    `pol:num->int64`; `fl:num->byte`; `cp:int64`; `cnt:int16`;
    `suites:int64`; `cs:num->int64`; `mrv:num->byte`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ASM_CASES_TAC `policy:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL policy *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2];
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(policy:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `ver:num->int64`)) (concl th) &&
    can (find_term ((=) `s0:armstate`)) (concl th))) THEN
  REWRITE_TAC[LE_0; MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC THEN
  S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--2) THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [3] THEN
  ASM_CASES_TAC `ver 0 = word 0:int64` THENL
   [(* An empty table: the fallback *)
    ARM_STEPS_TAC ex [4] THEN fallback_tac 4 THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC ex "s5" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL
     [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `ver:num->int64`))
        (concl th) &&
        not(can (find_term (fun t -> is_var t && type_of t = `:armstate`))
                (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2; LT];
    ALL_TAC] THEN
  (* The search, from the header with the entry 0 *)
  SUBGOAL_THEN `~(val(ver 0:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC ex [4] THEN ARM_STEPS_TAC ex [5] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (6--8) THEN
  fallback_tac 8 THEN DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `policy:int64`; `n:num`; `ver:num->int64`;
    `pol:num->int64`; `fl:num->byte`; `returnaddress:int64`;
    `read memory s8`;
    `if ~(cp:int64 = word 0) /\
        (?j. j < val(cnt:int16) /\ S2N_TLS12 < val((mrv:num->byte) j))
     then word 1 else word 0:int64`] S2N_SPS_LOOP1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_SPS_PC_CONV)) THEN
    ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `0`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[LT] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ARITH_RULE `1141744 + 24 * 0 + 8 = 1141752`] THEN
  ARM_BIGSTEP_TAC ex "s9" THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
