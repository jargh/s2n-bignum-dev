(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_extensions_client_supported_versions_process_spec.ml, with lemmas     *)
(* relating what the function accepts to the RFC's decoder and the versions  *)
(* that it chooses to RFC 8446, 4.2.1.                                       *)
(*                                                                           *)
(* The paths are split before the simulation: a NULL configuration, no       *)
(* policy, no byte left, a length that is not the number of bytes after it,  *)
(* an odd length, an empty list, and the loop over the versions, proved with *)
(* ENSURES_WHILE_UP_TAC and an invariant at the head of the loop. In an      *)
(* iteration, the two bytes of the version are copied by                     *)
(* s2n_stuffer_read_bytes and the code branches on them; the simulation      *)
(* splits on each branch condition after normalizing it to arithmetic on the *)
(* bytes (the tactic body_tac below).                                        *)
(*                                                                           *)
(* The helpers have the prefix S2N_SV_PROCESS_ (for "supported versions"),   *)
(* since the full name of the function would make most lines too long.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_client_supported_versions_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_extensions_client_supported_versions_process";
    "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The decoder. s2n_get_supported_versions_gcc13_O2 decodes exactly the      *)
(* encodings tls_supported_versions_client vs of the lists vs of at most 127 *)
(* versions (DECODES, DECODE), and it accepts the same byte lists as the     *)
(* RFC's decoder tls_get_supported_versions_client with the same result,     *)
(* except for the empty list, i.e. the bytes [word 0], which only it accepts *)
(* (RFC). ACCEPT and REJECT give what the code tests: the first byte is the  *)
(* number of bytes after it, and it is even.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_PROCESS_LENGTH_TLS_LIST = prove
 (`!vs. LENGTH(tls_list tls_u16 vs) = 2 * LENGTH vs`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[TLS_LIST_CLAUSES; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN
  ARITH_TAC);;

let S2N_SV_PROCESS_DECODES = prove
 (`tls_decodes s2n_get_supported_versions_gcc13_O2
    tls_supported_versions_client
    (\vs. tls_bounded 0 254 (tls_list tls_u16 vs))`,
  TLS_DECODES_ALIAS_TAC
   [s2n_get_supported_versions_gcc13_O2; tls_supported_versions_client]
   (MATCH_MP TLS_DECODES_GET_U16_LIST (ARITH_RULE `254 < 256 EXP 1`)));;

let S2N_SV_PROCESS_DECODE = prove
 (`!l vs. tls_decode s2n_get_supported_versions_gcc13_O2 l = SOME vs <=>
          LENGTH vs <= 127 /\ l = tls_supported_versions_client vs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES S2N_SV_PROCESS_DECODES] THEN
  REWRITE_TAC[tls_bounded; S2N_SV_PROCESS_LENGTH_TLS_LIST;
              ARITH_RULE `(0 <= 2 * n /\ 2 * n <= 254) <=> n <= 127`]);;

let S2N_SV_PROCESS_RFC = prove
 (`!l vs. tls_decode tls_get_supported_versions_client l = SOME vs <=>
          tls_decode s2n_get_supported_versions_gcc13_O2 l = SOME vs /\
          ~(vs = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES
               TLS_DECODES_GET_SUPPORTED_VERSIONS_CLIENT;
              S2N_SV_PROCESS_DECODE] THEN
  REWRITE_TAC[tls_supported_versions_client_wf; tls_bounded;
              S2N_SV_PROCESS_LENGTH_TLS_LIST; GSYM LENGTH_EQ_NIL] THEN
  REWRITE_TAC[ARITH_RULE
   `(2 <= 2 * n /\ 2 * n <= 254) <=> n <= 127 /\ ~(n = 0)`] THEN
  CONV_TAC TAUT);;

let S2N_SV_PROCESS_TLS_U16 = prove
 (`!v:int16. tls_u16 v = [word(val v DIV 256); word(val v MOD 256)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SV_PROCESS_TLS_U16_BYTES = prove
 (`!x y:byte. tls_u16(word(256 * val x + val y)) = [x; y]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_SV_PROCESS_TLS_U16] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word(256 * val(x:byte) + val(y:byte)):int16) = 256 * val x + val y`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CONS_11] THEN
  SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; MOD_LT; ADD_CLAUSES; WORD_VAL]);;

let S2N_SV_PROCESS_TLS_LIST_EXISTS = prove
 (`!n b:byte list.
     LENGTH b = 2 * n ==> ?vs. LENGTH vs = n /\ b = tls_list tls_u16 vs`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LENGTH_EQ_NIL] THEN GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `[]:int16 list` THEN
    REWRITE_TAC[LENGTH; TLS_LIST_CLAUSES];
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 * SUC n = SUC(SUC(2 * n))`] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[LENGTH_EQ_CONS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:byte` (X_CHOOSE_THEN `t:byte list`
    (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:byte` (X_CHOOSE_THEN `r:byte list`
    (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:int16 list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (word(256 * val(x:byte) + val(y:byte)):int16) vs` THEN
  ASM_REWRITE_TAC[LENGTH; TLS_LIST_CLAUSES; S2N_SV_PROCESS_TLS_U16_BYTES;
                  APPEND]);;

let S2N_SV_PROCESS_TLS_VECTOR1 = prove
 (`!b:byte list.
     LENGTH b < 256 ==> tls_vector 1 b = CONS (word(LENGTH b)) b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_vector; tls_uint; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
  ASM_REWRITE_TAC[]);;

let S2N_SV_PROCESS_ACCEPT = prove
 (`!h t vs.
     tls_decode s2n_get_supported_versions_gcc13_O2 (CONS h t) = SOME vs <=>
     val h = LENGTH t /\ EVEN(val h) /\ t = tls_list tls_u16 vs`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_DECODE; tls_supported_versions_client] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [UNDISCH_TAC `CONS (h:byte) t = tls_vector 1 (tls_list tls_u16 vs)` THEN
    SUBGOAL_THEN `LENGTH(tls_list tls_u16 vs) < 256` ASSUME_TAC THENL
     [REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_SV_PROCESS_TLS_VECTOR1; CONS_11] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 8 = 256`] THEN
    REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST; EVEN_DOUBLE];
    SUBGOAL_THEN `LENGTH(tls_list tls_u16 vs) < 256` ASSUME_TAC THENL
     [UNDISCH_TAC `t = tls_list tls_u16 vs` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `val(h:byte) = LENGTH(t:byte list)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_SV_PROCESS_TLS_VECTOR1; CONS_11] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `LENGTH(tls_list tls_u16 vs) < 256` THEN
      REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST] THEN
      UNDISCH_TAC `EVEN(val(h:byte))` THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST] THEN
      REWRITE_TAC[EVEN_EXISTS] THEN ARITH_TAC;
      UNDISCH_TAC `t = tls_list tls_u16 vs` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `val(h:byte) = LENGTH(t:byte list)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[WORD_VAL]]]);;

let S2N_SV_PROCESS_NONE = prove
 (`!x:(A)option. x = NONE <=> ~(?y. x = SOME y)`,
  MESON_TAC[cases "option"; option_DISTINCT]);;

let S2N_SV_PROCESS_REJECT = prove
 (`!h t. tls_decode s2n_get_supported_versions_gcc13_O2 (CONS h t) = NONE <=>
         ~(val h = LENGTH t /\ EVEN(val h))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_NONE; S2N_SV_PROCESS_ACCEPT] THEN
  AP_TERM_TAC THEN EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`LENGTH(t:byte list) DIV 2`; `t:byte list`]
    S2N_SV_PROCESS_TLS_LIST_EXISTS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `EVEN(val(h:byte))` THEN ASM_REWRITE_TAC[EVEN_EXISTS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`];
    MESON_TAC[]]);;

let S2N_SV_PROCESS_EMPTY = prove
 (`!l. tls_decode s2n_get_supported_versions_gcc13_O2 l = SOME [] <=>
       l = [word 0]`,
  REWRITE_TAC[S2N_SV_PROCESS_DECODE; tls_supported_versions_client;
              TLS_LIST_CLAUSES; LENGTH; ARITH] THEN
  SIMP_TAC[S2N_SV_PROCESS_TLS_VECTOR1; LENGTH; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The choice of the versions. The selected version, if it is not 0, is the  *)
(* number of one of the versions offered (whose 16-bit code is then 0x0300 + *)
(* the minor version, i.e. 738 + the number), is from lo to hi, and is the   *)
(* highest such number (RFC 8446, 4.2.1: the server selects a version that   *)
(* the client offers, ignoring the unknown ones); likewise the client        *)
(* version is the highest number offered. SNOC and the bounds are for the    *)
(* loop.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_PROCESS_CLIENT_CLAUSES = prove
 (`s2n_client_version_gcc13_O2 [] = 0 /\
   (!v vs. s2n_client_version_gcc13_O2 (CONS v vs) =
           MAX (s2n_version_number_gcc13_O2 v)
               (s2n_client_version_gcc13_O2 vs))`,
  REWRITE_TAC[s2n_client_version_gcc13_O2; ITLIST]);;

let S2N_SV_PROCESS_SELECTED_CLAUSES = prove
 (`(!lo hi. s2n_selected_version_gcc13_O2 lo hi [] = 0) /\
   (!lo hi v vs.
      s2n_selected_version_gcc13_O2 lo hi (CONS v vs) =
      if lo <= s2n_version_number_gcc13_O2 v /\
         s2n_version_number_gcc13_O2 v <= hi
      then MAX (s2n_version_number_gcc13_O2 v)
               (s2n_selected_version_gcc13_O2 lo hi vs)
      else s2n_selected_version_gcc13_O2 lo hi vs)`,
  REWRITE_TAC[s2n_selected_version_gcc13_O2; ITLIST]);;

let S2N_SV_PROCESS_SELECTED_OFFERED = prove
 (`!lo hi vs.
     ~(s2n_selected_version_gcc13_O2 lo hi vs = 0)
     ==> ?v. MEM v vs /\
             s2n_version_number_gcc13_O2 v =
             s2n_selected_version_gcc13_O2 lo hi vs /\
             lo <= s2n_selected_version_gcc13_O2 lo hi vs /\
             s2n_selected_version_gcc13_O2 lo hi vs <= hi`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_SELECTED_CLAUSES; MEM; MAX] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_SV_PROCESS_SELECTED_HIGHEST = prove
 (`!lo hi vs v.
     MEM v vs /\ lo <= s2n_version_number_gcc13_O2 v /\
     s2n_version_number_gcc13_O2 v <= hi
     ==> s2n_version_number_gcc13_O2 v <=
         s2n_selected_version_gcc13_O2 lo hi vs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_SELECTED_CLAUSES; MEM; MAX] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_TRANS; LE_REFL; NOT_LE; LT_IMP_LE]);;

let S2N_SV_PROCESS_CLIENT_OFFERED = prove
 (`!vs. ~(s2n_client_version_gcc13_O2 vs = 0)
        ==> ?v. MEM v vs /\
                s2n_version_number_gcc13_O2 v =
                s2n_client_version_gcc13_O2 vs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_CLIENT_CLAUSES; MEM; MAX] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_SV_PROCESS_CLIENT_HIGHEST = prove
 (`!vs v. MEM v vs
          ==> s2n_version_number_gcc13_O2 v <=
              s2n_client_version_gcc13_O2 vs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_SV_PROCESS_CLIENT_CLAUSES; MEM; MAX] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_TRANS; LE_REFL; NOT_LE; LT_IMP_LE]);;

let S2N_SV_PROCESS_VERSION_CODE = prove
 (`!v x. s2n_version_number_gcc13_O2 v = x /\ ~(x = 0)
         ==> v = word(738 + x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_version_number_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL [ALL_TAC; ARITH_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`val(v:int16)`; `256`] DIVISION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

(* RFC 8446, 4.2.1, for the version that the server selects: a version x     *)
(* that is not 0 is offered by the client (as the 16-bit code 0x0300 plus    *)
(* the minor version x - 30), is from lo to hi, and no version offered from  *)
(* lo to hi is higher; likewise for the highest version that the client      *)
(* offers, without bounds.                                                   *)

let S2N_SV_PROCESS_RFC8446_SELECTED = prove
 (`!lo hi vs x.
     s2n_selected_version_gcc13_O2 lo hi vs = x /\ ~(x = 0)
     ==> MEM (word(738 + x)) vs /\ lo <= x /\ x <= hi /\
         (!v. MEM v vs /\ lo <= s2n_version_number_gcc13_O2 v /\
              s2n_version_number_gcc13_O2 v <= hi
              ==> s2n_version_number_gcc13_O2 v <= x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_PROCESS_SELECTED_OFFERED) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int16` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `word(738 + s2n_selected_version_gcc13_O2 lo hi vs):int16 = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SV_PROCESS_VERSION_CODE THEN
    ASM_REWRITE_TAC[];
    MESON_TAC[S2N_SV_PROCESS_SELECTED_HIGHEST]]);;

let S2N_SV_PROCESS_RFC8446_CLIENT = prove
 (`!vs x.
     s2n_client_version_gcc13_O2 vs = x /\ ~(x = 0)
     ==> MEM (word(738 + x)) vs /\
         (!v. MEM v vs ==> s2n_version_number_gcc13_O2 v <= x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_PROCESS_CLIENT_OFFERED) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:int16` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `word(738 + s2n_client_version_gcc13_O2 vs):int16 = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SV_PROCESS_VERSION_CODE THEN
    ASM_REWRITE_TAC[];
    MESON_TAC[S2N_SV_PROCESS_CLIENT_HIGHEST]]);;

let S2N_SV_PROCESS_SUB_LIST_SNOC = prove
 (`!(l:A list) i.
     i < LENGTH l ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES; SUB_LIST_1] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SV_PROCESS_CLIENT_ITLIST = prove
 (`!vs a. ITLIST (\v m. MAX (s2n_version_number_gcc13_O2 v) m) vs a =
          MAX (s2n_client_version_gcc13_O2 vs) a`,
  REWRITE_TAC[s2n_client_version_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL [ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN ARITH_TAC);;

let S2N_SV_PROCESS_SELECTED_ITLIST = prove
 (`!lo hi vs a.
     ITLIST (\v m. if lo <= s2n_version_number_gcc13_O2 v /\
                      s2n_version_number_gcc13_O2 v <= hi
                   then MAX (s2n_version_number_gcc13_O2 v) m else m) vs a =
     MAX (s2n_selected_version_gcc13_O2 lo hi vs) a`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[s2n_selected_version_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST] THENL [ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let S2N_SV_PROCESS_CLIENT_SNOC = prove
 (`!vs i. i < LENGTH vs
          ==> s2n_client_version_gcc13_O2 (SUB_LIST(0,i + 1) vs) =
              MAX (s2n_client_version_gcc13_O2 (SUB_LIST(0,i) vs))
                  (s2n_version_number_gcc13_O2 (EL i vs))`,
  SIMP_TAC[S2N_SV_PROCESS_SUB_LIST_SNOC] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_client_version_gcc13_O2] THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  REWRITE_TAC[S2N_SV_PROCESS_CLIENT_ITLIST] THEN ARITH_TAC);;

let S2N_SV_PROCESS_SELECTED_SNOC = prove
 (`!lo hi vs i.
     i < LENGTH vs
     ==> s2n_selected_version_gcc13_O2 lo hi (SUB_LIST(0,i + 1) vs) =
         if lo <= s2n_version_number_gcc13_O2 (EL i vs) /\
            s2n_version_number_gcc13_O2 (EL i vs) <= hi
         then MAX (s2n_selected_version_gcc13_O2 lo hi (SUB_LIST(0,i) vs))
                  (s2n_version_number_gcc13_O2 (EL i vs))
         else s2n_selected_version_gcc13_O2 lo hi (SUB_LIST(0,i) vs)`,
  SIMP_TAC[S2N_SV_PROCESS_SUB_LIST_SNOC] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [s2n_selected_version_gcc13_O2] THEN
  REWRITE_TAC[ITLIST_APPEND; ITLIST] THEN
  REWRITE_TAC[S2N_SV_PROCESS_SELECTED_ITLIST] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_SV_PROCESS_NUMBER_LE = prove
 (`!v. s2n_version_number_gcc13_O2 v <= 34`,
  GEN_TAC THEN REWRITE_TAC[s2n_version_number_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SV_PROCESS_CLIENT_LE = prove
 (`!vs. s2n_client_version_gcc13_O2 vs <= 34`,
  REWRITE_TAC[s2n_client_version_gcc13_O2] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; ARITH] THEN
  MP_TAC(SPEC `h:int16` S2N_SV_PROCESS_NUMBER_LE) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_SV_PROCESS_SELECTED_LE = prove
 (`!lo hi vs. s2n_selected_version_gcc13_O2 lo hi vs <= 34`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[s2n_selected_version_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ARITH] THEN
  MP_TAC(SPEC `h:int16` S2N_SV_PROCESS_NUMBER_LE) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the stuffer in memory: the first byte and the rest of the    *)
(* list, sublists, the two bytes of the version i, and the bytes of a 16-bit *)
(* value in memory.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_PROCESS_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SV_PROCESS_BYTELIST_CONS = prove
 (`!(a:int64) n h t s.
     read (memory :> bytelist(a,n)) s = CONS h t
     ==> read (memory :> bytes8 a) s = h /\
         read (memory :> bytelist(word_add a (word 1),n - 1)) s = t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_SV_PROCESS_BYTELIST_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11;
              BYTES8_ELEMENT; READ_ELEMENT; SUC_SUB1]);;

let S2N_SV_PROCESS_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SV_PROCESS_SPLIT3 = prove
 (`!(l:A list) k m.
     k + m <= LENGTH l
     ==> l = APPEND (SUB_LIST(0,k) l)
                    (APPEND (SUB_LIST(k,m) l)
                            (SUB_LIST(k + m,LENGTH l - (k + m)) l))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUB_LIST_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(l:A list) = k + (m + (LENGTH l - (k + m)))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES]);;

let S2N_SV_PROCESS_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SV_PROCESS_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_SV_PROCESS_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l1 = SUB_LIST(0,k) (l:byte list)` THEN
  ABBREV_TAC `l2 = SUB_LIST(k,m) (l:byte list)` THEN
  ABBREV_TAC `l3 = SUB_LIST(k + m,n - (k + m)) (l:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(l1:byte list) = k /\ LENGTH(l2:byte list) = m /\
    LENGTH(l3:byte list) = n - (k + m)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l1"; "l2"; "l3"] THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (a,n)) s = (l:byte list)` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `n = LENGTH(l1:byte list) + LENGTH(APPEND l2 (l3:byte list))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SV_PROCESS_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_SV_PROCESS_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_SV_PROCESS_SUB_LIST_TLS_LIST = prove
 (`!vs i. i < LENGTH vs
          ==> SUB_LIST(2 * i,2) (tls_list tls_u16 vs) = tls_u16 (EL i vs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[TLS_LIST_CLAUSES; EL; HD; TL; LT_SUC] THENL
   [REWRITE_TAC[S2N_SV_PROCESS_TLS_U16; APPEND; MULT_CLAUSES; num_CONV `2`;
                num_CONV `1`; SUB_LIST_CLAUSES];
    DISCH_TAC THEN
    REWRITE_TAC[S2N_SV_PROCESS_TLS_U16; APPEND; SUB_LIST_CLAUSES;
                ARITH_RULE `2 * SUC i = SUC(SUC(2 * i))`] THEN
    REWRITE_TAC[GSYM S2N_SV_PROCESS_TLS_U16] THEN ASM_SIMP_TAC[]]);;

let S2N_SV_PROCESS_VERSION_BYTES = prove
 (`!(a:int64) n h t vs i s.
     read (memory :> bytelist(a,n)) s = CONS h t /\
     tls_list tls_u16 vs = t /\ i < LENGTH vs
     ==> read (memory :> bytes(word_add a (word(1 + 2 * i)),2)) s =
         val(EL i vs) DIV 256 + 256 * (val(EL i vs) MOD 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SV_PROCESS_BYTELIST_LENGTH) THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `CONS (h:byte) t`; `1 + 2 * i`; `2`;
                `s:armstate`] S2N_SV_PROCESS_BYTELIST_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `LENGTH(CONS (h:byte) t) = n` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `tls_list tls_u16 vs = (t:byte list)`)) THEN
    REWRITE_TAC[LENGTH; S2N_SV_PROCESS_LENGTH_TLS_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 + 2 * i = SUC(2 * i)`; SUB_LIST_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `tls_list tls_u16 vs = (t:byte list)`)) THEN
  ASM_SIMP_TAC[S2N_SV_PROCESS_SUB_LIST_TLS_LIST] THEN
  REWRITE_TAC[S2N_SV_PROCESS_TLS_U16; READ_BYTELIST_EQ_BYTES] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[num_of_bytelist; VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(ISPEC `EL i vs:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(EL i vs:int16) DIV 256 < 2 EXP 8 /\
                val(EL i vs:int16) MOD 256 < 2 EXP 8`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `2 EXP 8 = 256`; MOD_LT_EQ] THEN ARITH_TAC];
    ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC]);;

let S2N_SV_PROCESS_BYTES2 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s =
     word(read (memory :> bytes(a,2)) s MOD 256) /\
     read (memory :> bytes8 (word_add a (word 1))) s =
     word(read (memory :> bytes(a,2)) s DIV 256)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD;
              READ_BYTES_DIV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_SV_PROCESS_PARTS = prove
 (`!v:int16. (val v DIV 256 + 256 * val v MOD 256) MOD 256 = val v DIV 256 /\
             (val v DIV 256 + 256 * val v MOD 256) DIV 256 = val v MOD 256`,
  GEN_TAC THEN MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 < 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ; MOD_LT; DIV_LT] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_SV_PROCESS_MAJOR_MINOR = prove
 (`!v:int16. val v DIV 256 < 256 /\ val v MOD 256 < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Words: the stack addresses passed to the callees are not NULL (the stack  *)
(* pointer is aligned), the length test and the cursor arithmetic, zero      *)
(* extensions and masks of small values, and the conditions of the           *)
(* comparisons (HI with an immediate, GT of small values).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_PROCESS_SP = prove
 (`!sp:int64. aligned 16 sp
     ==> ~(word_add (word_sub sp (word 112)) (word 102) = word 0) /\
         ~(word_add (word_sub sp (word 112)) (word 103) = word 0) /\
         ~(word_add (word_sub sp (word 112)) (word 104) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub sp (word 112)) (word 102) =
                         word_sub sp (word 10):int64`;
              WORD_RULE `word_add (word_sub sp (word 112)) (word 103) =
                         word_sub sp (word 9):int64`;
              WORD_RULE `word_add (word_sub sp (word 112)) (word 104) =
                         word_sub sp (word 8):int64`;
              WORD_SUB_EQ_0] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64; DIVIDES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_SV_PROCESS_LENCHECK = prove
 (`!(h:byte) (wc:int32) (rc:int32) n.
     val wc - val rc = SUC n /\ val rc <= val wc
     ==> (word_zx h:int32 = word_sub wc (word_add rc (word 1)) <=>
          val h = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  SUBGOAL_THEN `val(word_add rc (word 1):int32) = val rc + 1` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SV_PROCESS_LENVAL = prove
 (`!(wc:int32) (rc:int32) n.
     val wc - val rc = SUC n /\ val rc <= val wc
     ==> val(word_sub wc (word_add rc (word 1))) = n /\
         val(word_add rc (word 1)) = val rc + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word 1):int32) = val rc + 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_SV_PROCESS_VAL_ZX = prove
 (`!x:byte. val(word_zx x:int32) = val x`,
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_SV_PROCESS_ZX_VAL = prove
 (`(!x:byte. word_zx x:int32 = word(val x)) /\
   (!x:byte. word_zx(word_zx x:int32):int64 = word(val x))`,
  CONJ_TAC THENL
   [REWRITE_TAC[word_zx];
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [word_zx] THEN
    AP_TERM_TAC THEN REWRITE_TAC[S2N_SV_PROCESS_VAL_ZX]]);;

let S2N_SV_PROCESS_WORD_ZX = prove
 (`!n. n < 2 EXP dimindex(:M) ==> word_zx(word n:M word):N word = word n`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [word_zx] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[VAL_WORD; MOD_LT]);;

let S2N_SV_PROCESS_AND255 = prove
 (`!n. n < 256 ==> word_and (word n:int32) (word 255) = word n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word n:int32 = word_zx(word n:byte)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_SV_PROCESS_WORD_ZX THEN
    ASM_REWRITE_TAC[DIMINDEX_8] THEN ASM_ARITH_TAC;
    CONV_TAC WORD_BLAST]);;

let S2N_SV_PROCESS_VAL_WORD = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_SV_PROCESS_WORD_EQ = prove
 (`!m n. m < 2 EXP 32 /\ n < 2 EXP 32
         ==> (word m:int32 = word n <=> m = n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_SV_PROCESS_HI = prove
 (`!a:int32 n.
     n < 2 EXP 32
     ==> ((&(val a) - &n:int = &(val(word_sub a (word n))) /\
           ~(val(word_sub a (word n)) = 0)) <=> n < val a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word n:int32`] S2N_WORD_HI_LEMMA) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_SV_PROCESS_GT = prove
 (`!m n. m < 2 EXP 31 /\ n < 2 EXP 31
         ==> ((~(val(word_sub (word m) (word n):int32) = 0) /\
               (ival(word_sub (word m) (word n):int32) < &0 <=>
                ~(ival(word m:int32) - ival(word n:int32) =
                  ival(word_sub (word m) (word n):int32)))) <=> n < m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 31 = 2147483648`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word m:int32) = &m /\ ival(word n:int32) = &n /\
                ival(word_sub (word m) (word n):int32) = &m - &n /\
                (val(word_sub (word m) (word n):int32) = 0 <=> m = n)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[WORD_IWORD] THEN MATCH_MP_TAC IVAL_IWORD;
      REWRITE_TAC[WORD_IWORD] THEN MATCH_MP_TAC IVAL_IWORD;
      REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_SUB] THEN
      MATCH_MP_TAC IVAL_IWORD;
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
      SUBGOAL_THEN `m < 2 EXP 32 /\ n < 2 EXP 32` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]] THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW] THEN CONV_TAC INT_REDUCE_CONV THEN
    UNDISCH_TAC `m < 2147483648` THEN UNDISCH_TAC `n < 2147483648` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC]);;

let S2N_SV_PROCESS_COND_WORD = prove
 (`(!b x y. (if b then word x else word y):N word =
            word(if b then x else y)) /\
   (!b x y. word_zx(if b then x else y):N word =
            if b then word_zx x else word_zx (y:M word))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The simulation. S2N_SV_PROCESS_RUN_TAC stops (ALL_TAC) at the given       *)
(* addresses (after at least one step), at an unresolved branch or at the    *)
(* return, as S2N_RUN_TAC of common.ml otherwise.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SV_PROCESS_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SV_PROCESS_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_SV_PROCESS_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SV_PROCESS_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun stops (execth,subs) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                    failwith "S2N_SV_PROCESS_RUN_TAC: unknown TLS variable")
              | None ->
                  failwith "S2N_SV_PROCESS_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    fun (asl,w as gl) ->
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match (try pc_offset (value asl pcread s) with Failure _ -> None) with
        Some n when mem n stops -> (ARM_STEPS_TAC execth [k] THEN run) gl
      | _ -> run gl;;

(* For each assumption ~(p = word 0) about a pointer, ~(val p = 0).          *)

let S2N_SV_PROCESS_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

(* The PC of the current state.                                              *)

let s2n_sv_process_pc (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl)));;

(* The conditions of the branches on the bytes, normalized to arithmetic,    *)
(* and the split on the condition of an unresolved branch.                   *)

let S2N_SV_PROCESS_SMALL =
  [ARITH_RULE `x < 256 ==> x < 2 EXP 8`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 16`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 32`;
   ARITH_RULE `x < 256 ==> x < 2 EXP 64`;
   ARITH_RULE `x < 256 ==> x + 30 < 2 EXP 32`;
   ARITH_RULE `x < 256 ==> x + 30 < 2 EXP 64`;
   ARITH_RULE `30 < 2 EXP 32`; ARITH_RULE `30 < 2 EXP 64`;
   ARITH_RULE `3 < 2 EXP 32`; ARITH_RULE `4 < 2 EXP 32`];;

let S2N_SV_PROCESS_PC_NORM_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC[NOCARRY_WORD_SUB; S2N_WORD_HI_LEMMA] THEN
    SIMP_TAC[S2N_SV_PROCESS_HI; ARITH_RULE `3 < 2 EXP 32`;
             ARITH_RULE `4 < 2 EXP 32`] THEN
    ASM_SIMP_TAC([WORD_ZX_ZX_32_64; S2N_SV_PROCESS_WORD_ZX; DIMINDEX_8;
                  DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; GSYM WORD_ADD;
                  S2N_SV_PROCESS_AND255; S2N_SV_PROCESS_VAL_WORD;
                  S2N_SV_PROCESS_MAJOR_MINOR; VAL_EQ_0; WORD_SUB_EQ_0;
                  S2N_SV_PROCESS_WORD_EQ] @ S2N_SV_PROCESS_SMALL) THEN
    DISCH_TAC);;

let S2N_SV_PROCESS_PC_SPLIT_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = pct) asl) in
    let c,_ = dest_cond(rand(concl th)) in
    let c' = if is_neg c then dest_neg c else c in
    ASM_CASES_TAC c' THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th' -> concl th' = concl th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

(* Arithmetic with the assumptions that are formulas over relations of       *)
(* numbers without words or states.                                          *)

let S2N_SV_PROCESS_ARITH_TAC =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="]
  and avoiders = ["read"; "write"; "word"] in
  let avoiderp tm =
    match tm with Const(n,_) -> mem n avoiders | _ -> false in
  let rec numeric tm =
    if is_conj tm || is_disj tm || is_imp tm then
      numeric (lhand tm) && numeric (rand tm)
    else if is_neg tm then numeric (dest_neg tm)
    else is_num_relop tm && not(can (find_term avoiderp) tm) in
  W(fun (asl,w) ->
    let asl' = filter (fun (_,th) -> numeric(concl th)) asl in
    MAP_EVERY (MP_TAC o snd) asl' THEN CONV_TAC ARITH_RULE);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop at its head (pc + 0x44364), for i versions      *)
(* read: the frame, the callee-saved registers on the stack, the counter of  *)
(* bytes 2 * i in W19, the two versions chosen so far in W21 and W23, the    *)
(* minimum version and the length n at stackpointer - 10 and - 9, and the    *)
(* stuffer with the read cursor after the first i versions.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_sv_process_inv = `\i s.
  read SP s = word_sub stackpointer (word 112) /\
  read X29 s = word_sub stackpointer (word 112) /\
  read X19 s = word(2 * i) /\
  read X20 s = extension /\
  read X21 s = word(s2n_client_version_gcc13_O2 (SUB_LIST(0,i) vs)) /\
  read X22 s = word_add (word_sub stackpointer (word 112)) (word 104) /\
  read X23 s =
  word(s2n_selected_version_gcc13_O2 minv (val(sv:byte)) (SUB_LIST(0,i) vs)) /\
  read X24 s = word 0 /\
  read X25 s = word(val sv) /\
  read X26 s = avout /\
  read X27 s = cvout /\
  read (memory :> bytes64 (word_sub stackpointer (word 112))) s = x29_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 8))) s =
  returnaddress /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 16))) s =
  x19_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 24))) s =
  x20_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 32))) s =
  x21_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 40))) s =
  x22_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 48))) s =
  x23_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 56))) s =
  x24_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 64))) s =
  x25_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 72))) s =
  x26_init /\
  read (memory :> bytes64
         (word_add (word_sub stackpointer (word 112)) (word 80))) s =
  x27_init /\
  read (memory :> bytes8
         (word_add (word_sub stackpointer (word 112)) (word 102))) s =
  word minv /\
  read (memory :> bytes8
         (word_add (word_sub stackpointer (word 112)) (word 103))) s = h /\
  read (memory :> bytes64 extension) s = bdata /\
  read (memory :> bytes32 (word_add extension (word 8))) s = bsize /\
  read (memory :> bytes32 (word_add extension (word 24))) s =
  word(val(rc:int32) + 1 + 2 * i) /\
  read (memory :> bytes32 (word_add extension (word 28))) s = wc /\
  read (memory :> bytelist(word_add bdata (word(val rc)),
                           val(wc:int32) - val rc)) s =
  CONS h t /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8 (word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and gmv = sim
  S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ru8 = sim S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rb = sim S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_minimum_supported_version",
    (fun k -> gmv [`conn:int64`; `read X1 s`; `config:int64`;
                   `override:int64`; `cpolicy:int64`; `pmin:byte`;
                   `cflags:byte`; `fflags:byte`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                   `el:num`; `ev:num`] k);
    layout "s2n_stuffer_read_uint8",
    (fun k -> ru8 [`extension:int64`; `read X1 s`; `bdata:int64`;
                   `bsize:int32`; `rc:int32`; `wc:int32`;
                   `read (memory :> bytes8
                           (word_add bdata (word(val(rc:int32))))) s`;
                   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                   `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                   `ev:num`] k)] in
  (* The call of s2n_stuffer_read_bytes for the version i, with the bytes of *)
  (* the version, after which the two bytes copied are split.                *)
  let rb_sub =
   (layout "s2n_stuffer_read_bytes",
    (fun k ->
       let s = mk_var("s"^string_of_int(k-1),`:armstate`)
       and s' = mk_var("s"^string_of_int k,`:armstate`) in
       SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W2 s = word 2`)
        ASSUME_TAC THENL
        [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                         READ_ZEROTOP_32] THEN
         CONV_TAC WORD_REDUCE_CONV;
         ALL_TAC] THEN
       rb [`extension:int64`; `read X1 s`; `word 2:int32`; `bdata:int64`;
           `bsize:int32`; `word(val(rc:int32) + 1 + 2 * i):int32`;
           `wc:int32`;
           `val(EL i vs:int16) DIV 256 + 256 * (val(EL i vs) MOD 256)`;
           `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
           `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
       MP_TAC(SPECL [`word_add (word_sub stackpointer (word 112))
                                (word 104):int64`; s']
               S2N_SV_PROCESS_BYTES2) THEN
       REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
       CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
       ASM_REWRITE_TAC[S2N_SV_PROCESS_PARTS] THEN STRIP_TAC)) in
  let run = S2N_RUN_TAC (ex,subs)
  and urun = S2N_SV_PROCESS_RUN_TAC [279396; 279384] (ex,subs)
  and brun = S2N_SV_PROCESS_RUN_TAC [279396; 279384] (ex,rb_sub::subs) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
    ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
    ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
    ENSURES_PRESERVED_TAC "x27_init" `X27` in
  let init = ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let finish =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let path_with extra =
    STRIP_TAC THEN extra THEN S2N_SV_PROCESS_VALS_TAC THEN start THEN
    init THEN run THEN finish in
  let empty_extra =
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 1` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN
      UNDISCH_TAC `val(rc:int32) <= val(wc:int32)` THEN ARITH_TAC;
      ALL_TAC] in
  let cons_facts =
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_SV_PROCESS_BYTELIST_CONS o
      check (fun th ->
        is_eq(concl th) &&
        (match lhand(concl th) with
           Comb(Comb(Const("read",_),
                     Comb(Comb(Const(":>",_),Const("memory",_)),
                          Comb(Const("bytelist",_),_))),Var("s0",_)) -> true
         | _ -> false))) in
  let cons_extra =
    SUBGOAL_THEN
     `~(val(wc:int32) < val(rc:int32) + 1) /\ ~(bdata:int64 = word 0) /\
      val wc - val rc = SUC(LENGTH(t:byte list))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(CONS (h:byte) t) = val(wc:int32) - val(rc:int32)`
      THEN REWRITE_TAC[LENGTH] THEN
      UNDISCH_TAC `bdata:int64 = word 0 ==> val(bsize:int32) = 0` THEN
      UNDISCH_TAC `val(wc:int32) <= val(bsize:int32)` THEN
      ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:byte`; `wc:int32`; `rc:int32`; `LENGTH(t:byte list)`]
      S2N_SV_PROCESS_LENCHECK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`wc:int32`; `rc:int32`; `LENGTH(t:byte list)`]
      S2N_SV_PROCESS_LENVAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      concl th =
      `val(wc:int32) - val(rc:int32) = SUC(LENGTH(t:byte list))`)) in
  let branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]
  and branch2 = S2N_PC_TAC[WORD_ZX_ZX_32_64; BIT_WORD_ZX; DIMINDEX_8;
                           DIMINDEX_32; ARITH; BIT_LSB; GSYM NOT_EVEN;
                           S2N_SV_PROCESS_VAL_ZX]
  and branch3 = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_SV_PROCESS_VAL_ZX] in
  let cons_path =
    STRIP_TAC THEN cons_extra THEN S2N_SV_PROCESS_VALS_TAC THEN start THEN
    init THEN cons_facts THEN run THEN branch THEN run THEN
    TRY(branch2 THEN run) in
  (* The bounds that the normalizations need, for the iteration i.          *)
  let vs_length =
    MP_TAC(AP_TERM `LENGTH:byte list->num`
      (ASSUME `tls_list tls_u16 vs = (t:byte list)`)) THEN
    REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST] in
  let body_facts =
    SUBGOAL_THEN `val(rc:int32) + 1 + 2 * i + 2 <= val(wc:int32)`
    ASSUME_TAC THENL
     [vs_length THEN
      MAP_EVERY UNDISCH_TAC
       [`SUC(LENGTH(t:byte list)) = val(wc:int32) - val(rc:int32)`;
        `i < LENGTH(vs:int16 list)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word(val(rc:int32) + 1 + 2 * i):int32) = val rc + 1 + 2 * i /\
      val(word 2:int32) = 2 /\
      ~(val(wc:int32) < (val rc + 1 + 2 * i) + 2) /\
      val rc + 1 + 2 * i <= val wc`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `val(rc:int32) + 1 + 2 * i + 2 <= val(wc:int32)` THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
      DISCH_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN
        MAP_EVERY UNDISCH_TAC
         [`val(rc:int32) + 1 + 2 * i + 2 <= val(wc:int32)`;
          `val(wc:int32) < 4294967296`] THEN
        ARITH_TAC;
        UNDISCH_TAC `val(rc:int32) + 1 + 2 * i + 2 <= val(wc:int32)` THEN
        ARITH_TAC;
        UNDISCH_TAC `val(rc:int32) + 1 + 2 * i + 2 <= val(wc:int32)` THEN
        ARITH_TAC];
      ALL_TAC] THEN
    ASSUME_TAC(SPEC `EL i vs:int16` S2N_SV_PROCESS_MAJOR_MINOR) THEN
    SUBGOAL_THEN `val(sv:byte) < 256` ASSUME_TAC THENL
     [MP_TAC(ISPEC `sv:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 * i < 256 /\ 2 * i + 2 < 256` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
      vs_length THEN
      MAP_EVERY UNDISCH_TAC
       [`val(h:byte) = LENGTH(t:byte list)`; `i < LENGTH(vs:int16 list)`]
      THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `minv < 256` ASSUME_TAC THENL
     [EXPAND_TAC "minv" THEN MP_TAC(ISPEC `pmin:byte` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_8; MAX] THEN REPEAT COND_CASES_TAC THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `SUB_LIST(0,i) (vs:int16 list)` S2N_SV_PROCESS_CLIENT_LE) THEN
    MP_TAC(SPECL [`minv:num`; `val(sv:byte)`; `SUB_LIST(0,i) (vs:int16 list)`]
      S2N_SV_PROCESS_SELECTED_LE) THEN
    REPEAT DISCH_TAC in
  let vbytes =
    FIRST_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),
                    Comb(Comb(Const(":>",_),Const("memory",_)),
                         Comb(Const("bytelist",_),
                              Comb(Comb(Const(",",_),a),n)))),
               Var("s0",_))),_) ->
          MP_TAC(SPECL [a; n; `h:byte`; `t:byte list`; `vs:int16 list`;
                        `i:num`; `s0:armstate`] S2N_SV_PROCESS_VERSION_BYTES)
      | _ -> failwith "vbytes") THEN
    ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN DISCH_TAC in
  (* The iteration: simulate, normalizing and splitting the branches, up to  *)
  (* the test of the loop; then the values of the invariant at i + 1.        *)
  let rec body_tac gl =
    let v = s2n_sv_process_pc gl in
    if v = `word(pc + 279384):int64` || v = `word(pc + 279396):int64`
    then ALL_TAC gl
    else if is_cond v then
      (S2N_SV_PROCESS_PC_NORM_TAC THEN
       (fun g -> if is_cond(s2n_sv_process_pc g)
                 then S2N_SV_PROCESS_PC_SPLIT_TAC g else ALL_TAC g) THEN
       body_tac) gl
    else (brun THEN body_tac) gl in
  let body_values =
    W(fun (asl,w) ->
      let numeric =
        let numty = `:num` in
        let is_num_relop tm =
          exists (fun op -> is_binary op tm &&
                   (let x,_ = dest_binary op tm in type_of x = numty))
                 ["=";"<";"<=";">";">="] in
        let avoiderp tm =
          match tm with Const(n,_) -> mem n ["read"; "write"; "word"]
                      | _ -> false in
        fun tm -> (is_num_relop tm ||
                   (is_neg tm && is_num_relop (dest_neg tm))) &&
                  not(can (find_term avoiderp) tm) in
      let facts = filter (fun th -> numeric(concl th)) (map snd asl) in
      let facts' = facts @
        map (REWRITE_RULE[NOT_LT])
          (filter (fun th -> is_neg(concl th) &&
                             is_binary "<" (dest_neg(concl th))) facts) in
      REWRITE_TAC[NOCARRY_WORD_SUB; S2N_WORD_HI_LEMMA] THEN
      SIMP_TAC([S2N_SV_PROCESS_COND_WORD; S2N_SV_PROCESS_CLIENT_SNOC;
                S2N_SV_PROCESS_SELECTED_SNOC; WORD_ZX_ZX_32_64;
                S2N_SV_PROCESS_WORD_ZX; DIMINDEX_8; DIMINDEX_16;
                DIMINDEX_32; DIMINDEX_64; GSYM WORD_ADD;
                S2N_SV_PROCESS_AND255; S2N_SV_PROCESS_VAL_WORD;
                S2N_SV_PROCESS_MAJOR_MINOR;
                ARITH_RULE `x <= 34 ==> x < 256`;
                ARITH_RULE `~(4 < x) ==> x + 30 < 256`;
                ARITH_RULE `x <= 4 ==> x + 30 < 256`;
                s2n_version_number_gcc13_O2; MAX] @
               S2N_SV_PROCESS_SMALL @ facts') THEN
      REWRITE_TAC[S2N_SV_PROCESS_COND_WORD] THEN
      REPEAT CONJ_TAC THEN TRY AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN
      S2N_SV_PROCESS_ARITH_TAC) in
  (* The branch B.LE of the test of the loop, which compares the length n    *)
  (* with 2 * i.                                                             *)
  let le_branch extra =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let facts = map snd (filter (fun (_,th) -> mem (concl th) extra) asl) in
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = pct)) THEN
      REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_SV_PROCESS_ZX_VAL] THEN
      SIMP_TAC([S2N_SV_PROCESS_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
                DIMINDEX_64; S2N_SV_PROCESS_GT; WORD_SUB_REFL; VAL_WORD_0;
                ARITH_RULE `x < 256 ==> x < 2 EXP 31`] @
               S2N_SV_PROCESS_SMALL @ facts) THEN
      DISCH_TAC) in
  let loop =
    STRIP_TAC THEN cons_extra THEN S2N_SV_PROCESS_VALS_TAC THEN start THEN
    ABBREV_TAC `minv = if bit 2 (cflags:byte) \/ bit 1 (fflags:byte)
                       then MAX (val(pmin:byte)) 34 else val pmin` THEN
    ENSURES_WHILE_UP_TAC `LENGTH(vs:int16 list)` `pc + 279396`
      `pc + 279384` s2n_sv_process_inv THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_EQ_NIL];
      (* From the entry to the head of the loop *)
      SUBGOAL_THEN `~(LENGTH(t:byte list) = 0)` ASSUME_TAC THENL
       [vs_length THEN MP_TAC(ASSUME `~(vs:int16 list = [])`) THEN
        REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
        ALL_TAC] THEN
      init THEN cons_facts THEN urun THEN branch THEN urun THEN
      branch2 THEN urun THEN branch3 THEN urun THEN S2N_FINAL_TAC THEN
      REWRITE_TAC[SUB_LIST_CLAUSES; s2n_client_version_gcc13_O2;
                  s2n_selected_version_gcc13_O2; ITLIST] THEN
      EXPAND_TAC "minv" THEN
      REWRITE_TAC[WORD_ADD; WORD_VAL; S2N_SV_PROCESS_ZX_VAL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[WORD_VAL];
      (* An iteration *)
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN body_facts THEN
      ENSURES_INIT_TAC "s0" THEN vbytes THEN brun THEN body_tac THEN
      S2N_FINAL_TAC THEN body_values;
      (* The test of the loop when there are versions left *)
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `2 * i < val(h:byte) /\ val h < 256 /\ 2 * i < 256`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
        vs_length THEN
        MAP_EVERY UNDISCH_TAC
         [`val(h:byte) = LENGTH(t:byte list)`; `i < LENGTH(vs:int16 list)`]
        THEN ARITH_TAC;
        ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN urun THEN
      le_branch [`2 * i < val(h:byte)`; `val(h:byte) < 256`; `2 * i < 256`]
      THEN S2N_FINAL_TAC;
      (* The end of the loop *)
      SUBGOAL_THEN
       `val(h:byte) = 2 * LENGTH(vs:int16 list) /\ val h < 256 /\
        2 * LENGTH vs < 256 /\
        val(rc:int32) + 1 + 2 * LENGTH vs = val(wc:int32)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
        vs_length THEN
        MAP_EVERY UNDISCH_TAC
         [`val(h:byte) = LENGTH(t:byte list)`;
          `SUC(LENGTH(t:byte list)) = val(wc:int32) - val(rc:int32)`;
          `val(rc:int32) <= val(wc:int32)`] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN urun THEN
      le_branch [`val(h:byte) = 2 * LENGTH(vs:int16 list)`;
                 `val(h:byte) < 256`; `2 * LENGTH(vs:int16 list) < 256`]
      THEN urun THEN S2N_FINAL_TAC THEN
      ASM_REWRITE_TAC[SUB_LIST_LENGTH; WORD_VAL] THEN
      SIMP_TAC([S2N_SV_PROCESS_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                S2N_SV_PROCESS_CLIENT_LE; S2N_SV_PROCESS_SELECTED_LE;
                ARITH_RULE `x <= 34 ==> x < 256`] @ S2N_SV_PROCESS_SMALL) THEN
      CONV_TAC WORD_RULE] in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `extension:int64`; `cvout:int64`; `avout:int64`;
    `sv:byte`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `pmin:byte`; `cflags:byte`; `fflags:byte`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_SV_PROCESS_SP spal) THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  (* The length of the bytes l, from their reading in the precondition *)
  ASM_CASES_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)` THENL
   [ALL_TAC;
    DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_SV_PROCESS_BYTELIST_LENGTH o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `l:byte list`))
    THEN ASM_REWRITE_TAC[]] THEN
  (* A NULL configuration, no policy, no byte left *)
  (split `config:int64 = word 0` THENL [path_with ALL_TAC; ALL_TAC]) THEN
  (split `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
    [path_with ALL_TAC; ALL_TAC]) THEN
  (split `l:byte list = []` THENL [path_with empty_extra; ALL_TAC]) THEN
  MP_TAC(ISPEC `l:byte list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:byte` (X_CHOOSE_THEN `t:byte list`
    SUBST_ALL_TAC)) THEN
  REWRITE_TAC[NOT_CONS_NIL; S2N_SV_PROCESS_REJECT] THEN
  (* A bad length and an odd length *)
  (split `val(h:byte) = LENGTH(t:byte list)` THENL
    [ALL_TAC; cons_path THEN finish]) THEN
  (split `EVEN(LENGTH(t:byte list))` THENL
    [ALL_TAC; cons_path THEN finish]) THEN
  (* The versions *)
  MP_TAC(SPECL [`LENGTH(t:byte list) DIV 2`; `t:byte list`]
    S2N_SV_PROCESS_TLS_LIST_EXISTS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `EVEN(LENGTH(t:byte list))` THEN REWRITE_TAC[EVEN_EXISTS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `(2 * m) DIV 2 = m`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:int16 list`
    (CONJUNCTS_THEN2 (K ALL_TAC) (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN
   `tls_decode s2n_get_supported_versions_gcc13_O2 (CONS h t) = SOME vs`
   (fun th -> REWRITE_TAC[th; option_INJ; FORALL_UNWIND_THM1]) THENL
   [ASM_REWRITE_TAC[S2N_SV_PROCESS_ACCEPT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `tls_list tls_u16 vs = (t:byte list)`)) THEN
    REWRITE_TAC[S2N_SV_PROCESS_LENGTH_TLS_LIST; EVEN_DOUBLE];
    ALL_TAC] THEN
  (* An empty list, and the loop *)
  split `vs:int16 list = []` THENL
   [SUBGOAL_THEN `LENGTH(t:byte list) = 0` ASSUME_TAC THENL
     [MP_TAC(ASSUME `tls_list tls_u16 vs = (t:byte list)`) THEN
      REWRITE_TAC[ASSUME `vs:int16 list = []`; TLS_LIST_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH];
      ALL_TAC] THEN
    cons_path THEN branch3 THEN run THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[s2n_client_version_gcc13_O2; s2n_selected_version_gcc13_O2;
                ITLIST] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    loop]);;
