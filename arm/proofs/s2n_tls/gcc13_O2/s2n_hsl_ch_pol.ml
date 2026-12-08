(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE POLICY PREDICATES OF s2n_cfg_ok AT A STATE THAT AGREES WITH ANOTHER   *)
(* ON THE CHAIN OF THE POLICY (package D4 of the lift of s2n_establish_      *)
(* session): s2n_pol_static, s2n_pol_closed, s2n_pol_no_rsa, s2n_pol_no_spg, *)
(* s2n_pol_ecdhe_only and s2n_pol_tls13 read the security policy of the      *)
(* connection through pointers (the policy, its cipher preferences and the   *)
(* array of suites, the signature and ECC preferences, the strongly          *)
(* preferred groups) and the fields of the suites, and the last one reads    *)
(* the selection table of the image: a state s' that agrees with s on the    *)
(* read set of the chain, s2n_fpl_pol (s2n_inv_eq.ml), has the same truth    *)
(* value of each (S2N_HCK_AGREE_POL, S2N_HCK_AGREE_ECDHE; for s2n_pol_tls13  *)
(* also the data of the image, S2N_HCK_AGREE_TLS13). The proof of the last   *)
(* one has a congruence lemma of s2n_sps_supports_tls13_gcc13_O2 in its      *)
(* function arguments: only the entries below the number of the table and    *)
(* of the suites matter.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_eq.ml";;

(* ------------------------------------------------------------------------- *)
(* The suites of the policy and their fields.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The rest of s2n_cfg_ok: the policy.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_ITLIST_MEM = prove
 (`!(l:int64 list) (cs:int64) (s:armstate).
     MEM cs l
     ==> MEM (cs,s2n_cipher_suite_size)
             (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc) l
                     ([]:(int64#num)list))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; MEM_APPEND] THEN
  REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[s2n_pol_suite_regions; LET_DEF; LET_END_DEF; MEM];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_HCK_SUITE_LIST_REGION = prove
 (`!(conn:int64) (s:armstate) (cs:int64).
     MEM cs (s2n_pol_suite_list conn s)
     ==> MEM (cs,s2n_cipher_suite_size) (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN MATCH_MP_TAC S2N_HCK_ITLIST_MEM THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_SUITE_FIELD_AGREE = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (cs:int64) k m.
     s2n_agree (s2n_pol_regions conn s) s s' /\
     MEM cs (s2n_pol_suite_list conn s) /\
     k + m <= s2n_cipher_suite_size
     ==> read (memory :> bytes(word_add cs (word k),m)) s' =
         read (memory :> bytes(word_add cs (word k),m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cs:int64`; `k:num`;
                `(s2n_cipher_suite_size:num)`; `m:num`] S2N_AGREE_SUBREG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    MP_TAC(SPECL [`s2n_pol_regions (conn:int64) (s:armstate)`;
                  `(cs:int64,(s2n_cipher_suite_size:num))`; `s:armstate`;
                  `s':armstate`] S2N_AGREE_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC S2N_HCK_SUITE_LIST_REGION THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    REWRITE_TAC[]]);;

let S2N_HCK_ALL_IFF = prove
 (`!(P:A->bool) (Q:A->bool) (l:A list).
     (!(x:A). MEM x l ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* static, closed, no_rsa, no_spg.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_GP_BYTE_AGREE = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_pol_regions conn s) s s' /\
     ~(s2n_pol_gp conn s = word 0)
     ==> read (memory :> bytes8 (s2n_pol_gp conn s)) s' =
         read (memory :> bytes8 (s2n_pol_gp conn s)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_pol_regions (conn:int64) (s:armstate)`;
                `(s2n_pol_gp (conn:int64) (s:armstate),16)`; `s:armstate`;
                `s':armstate`] S2N_AGREE_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
                PAIR_EQ] THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `s2n_pol_gp (conn:int64)
      (s:armstate)`;
                `0`; `16`; `1`] S2N_AGREE_SUBREG) THEN
  REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 + 1 <= 16`] THEN
  REWRITE_TAC[S2N_RD8] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HCK_AGREE_POL = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_static pc conn s' <=> s2n_pol_static pc conn s) /\
         (s2n_pol_closed pc conn s' <=> s2n_pol_closed pc conn s) /\
         (s2n_pol_no_rsa pc conn s' <=> s2n_pol_no_rsa pc conn s) /\
         (s2n_pol_no_spg conn s' <=> s2n_pol_no_spg conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_polbase (conn:int64) (s:armstate)) s s' /\
                s2n_agree (s2n_pol_regions conn s) s s'` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_agree (s2n_fpl_pol (conn:int64) (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_fpl_pol; S2N_AGREE_APPEND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_regions (conn:int64) (s':armstate) =
                s2n_pol_regions conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_REGIONS_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_data_regions (conn:int64) (s':armstate) =
                s2n_pol_data_regions conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_DATA_REGIONS_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_suite_list (conn:int64) (s':armstate) =
                s2n_pol_suite_list conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_SUITE_LIST_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_scheme_list (conn:int64) (s':armstate) =
                s2n_pol_scheme_list conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_SCHEME_LIST_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_curve_list (conn:int64) (s':armstate) =
                s2n_pol_curve_list conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_CURVE_LIST_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes (s2n_policy_of (conn:int64) (s:armstate),
                      (s2n_security_policy_size:num))) (s':armstate) =
                read (memory :> bytes (s2n_policy_of conn s,
                      (s2n_security_policy_size:num))) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s2n_pol_regions (conn:int64) (s:armstate)`;
                  `(s2n_policy_of (conn:int64) (s:armstate),
                    (s2n_security_policy_size:num))`; `s:armstate`;
                  `s':armstate`] S2N_AGREE_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_gp (conn:int64) (s':armstate) =
                s2n_pol_gp conn (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`] S2N_POL_PTRS_EQ)
       THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_pol_static] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_pol_closed] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_pol_no_rsa] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCK_ALL_IFF THEN X_GEN_TAC `cs:int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                  `(s2n_cipher_suite__key_exchange_alg:num)`; `8`]
                 S2N_HCK_SUITE_FIELD_AGREE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[S2N_RD64] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[s2n_pol_no_spg] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `s2n_pol_gp (conn:int64) (s:armstate) = word 0` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                 S2N_HCK_GP_BYTE_AGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* ecdhe_only and tls13.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCK_POL_ARR_LENGTH = prove
 (`!n (arr:int64) (s:armstate). LENGTH (s2n_pol_arr arr n s) = n`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr; LENGTH] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCK_SPS_CONG = prove
 (`!(policy:int64) n (pol:num->int64) (pol':num->int64) (fl:num->byte)
    (fl':num->byte) cp cnt (mrv:num->byte) (mrv':num->byte).
     (!i. i < n ==> pol' i = pol i) /\ (!i. i < n ==> fl' i = fl i) /\
     (!j. j < val cnt ==> mrv' j = mrv j)
     ==> (s2n_sps_supports_tls13_gcc13_O2 policy n pol' fl' cp cnt mrv' <=>
          s2n_sps_supports_tls13_gcc13_O2 policy n pol fl cp cnt mrv)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P")
    (CONJUNCTS_THEN2 (LABEL_TAC "F") (LABEL_TAC "M"))) THEN
  REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2] THEN
  ASM_CASES_TAC `policy:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\i. i < n /\ pol' i = (policy:int64)) =
                (\i. i < n /\ pol i = policy)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `i < n` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?i. i < n /\ pol i = (policy:int64)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(minimal i. i < n /\ pol i = (policy:int64)) < n`
      ASSUME_TAC THENL
     [MP_TAC(ISPEC `\i. i < n /\ pol i = (policy:int64)` MINIMAL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      SUBGOAL_THEN `(fl':num->byte) (minimal i. i < n /\ pol i =
          (policy:int64)) =
                    (fl:num->byte) (minimal i. i < n /\ pol i = policy)`
        (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "F" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let S2N_HCK_AGREE_ECDHE = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_ecdhe_only pc conn s' <=> s2n_pol_ecdhe_only pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_agree (s2n_pol_regions (conn:int64) (s:armstate)) s s'`
    ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_agree (s2n_fpl_pol (conn:int64) (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_fpl_pol; S2N_AGREE_APPEND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_suite_list (conn:int64) (s':armstate) =
                s2n_pol_suite_list conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_SUITE_LIST_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_pol_ecdhe_only] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCK_ALL_IFF THEN X_GEN_TAC `cs:int64` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                `(s2n_cipher_suite__key_exchange_alg:num)`; `8`]
               S2N_HCK_SUITE_FIELD_AGREE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RD64] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HCK_AGREE_TLS13_EQ = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> read (memory :> bytes(word(pc + libs2n_data):int64,
                               libs2n_data_size)) s' =
         read (memory :> bytes(word(pc + libs2n_data):int64,
                               libs2n_data_size)) s
     ==> (s2n_pol_tls13 pc conn s' <=> s2n_pol_tls13 pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_polbase (conn:int64) (s:armstate)) s s' /\
                s2n_agree (s2n_pol_regions conn s) s s'` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_agree (s2n_fpl_pol (conn:int64) (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_fpl_pol; S2N_AGREE_APPEND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_policy_of (conn:int64) (s':armstate) =
                s2n_policy_of conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_BASE_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes (s2n_policy_of (conn:int64) (s:armstate),
                      (s2n_security_policy_size:num))) (s':armstate) =
                read (memory :> bytes (s2n_policy_of conn s,
                      (s2n_security_policy_size:num))) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s2n_pol_regions (conn:int64) (s:armstate)`;
                  `(s2n_policy_of (conn:int64) (s:armstate),
                    (s2n_security_policy_size:num))`; `s:armstate`;
                  `s':armstate`] S2N_AGREE_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_cp (conn:int64) (s':armstate) =
                s2n_pol_cp conn (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`] S2N_POL_PTRS_EQ)
       THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_suite_list (conn:int64) (s':armstate) =
                s2n_pol_suite_list conn (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_POL_SUITE_LIST_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the count of the cipher preferences: the first two bytes of the struct *)
  SUBGOAL_THEN `read (memory :> bytes (s2n_pol_cp (conn:int64) (s:armstate),
                      (s2n_cipher_preferences_size:num))) (s':armstate) =
                read (memory :> bytes (s2n_pol_cp conn s,
                      (s2n_cipher_preferences_size:num))) s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s2n_pol_regions (conn:int64) (s:armstate)`;
                  `(s2n_pol_cp (conn:int64) (s:armstate),
                    (s2n_cipher_preferences_size:num))`; `s:armstate`;
                  `s':armstate`] S2N_AGREE_MEM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
                PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes16 (s2n_pol_cp (conn:int64) (s:armstate)))
                  (s':armstate) =
                read (memory :> bytes16 (s2n_pol_cp conn s)) s` ASSUME_TAC
                    THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`;
                  `s2n_pol_cp (conn:int64) (s:armstate)`; `0`;
                  `(s2n_cipher_preferences_size:num)`; `2`]
                 S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH_RULE `0 + 2 <= 24`] THEN
    REWRITE_TAC[S2N_RD16] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_pol_tls13] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HCK_SPS_CONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[S2N_RD64] THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `pc + libs2n_data`;
                  `(libs2n_data_size:num)`;
                  `pc + data_security_policy_selection + 24 * i + 8`; `8`]
                 S2N_AGREE_SUB_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[S2N_RD8] THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `pc + libs2n_data`;
                  `(libs2n_data_size:num)`;
                  `pc + data_security_policy_selection + 24 * i + 16`; `1`]
                 S2N_AGREE_SUB_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`;
                  `EL j (s2n_pol_suite_list (conn:int64) (s:armstate))`;
                  `(s2n_cipher_suite__minimum_required_tls_version:num)`;
                  `1`] S2N_HCK_SUITE_FIELD_AGREE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEM_EL THEN
        REWRITE_TAC[s2n_pol_suite_list; LET_DEF; LET_END_DEF;
                    S2N_HCK_POL_ARR_LENGTH] THEN ASM_ARITH_TAC;
        ARITH_TAC];
      REWRITE_TAC[S2N_RD8] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

let S2N_HCK_AGREE_TLS13 = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s' /\
     s2n_agree [word(pc + libs2n_data),libs2n_data_size] s s'
     ==> (s2n_pol_tls13 pc conn s' <=> s2n_pol_tls13 pc conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `s':armstate`]
               S2N_HCK_AGREE_TLS13_EQ) THEN
  ASM_REWRITE_TAC[]);;

