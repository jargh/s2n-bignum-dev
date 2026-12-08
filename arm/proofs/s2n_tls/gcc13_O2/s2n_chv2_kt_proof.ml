(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the K/T lemma of the receive callbacks of the extensions of a    *)
(* ClientHello (s2n_chv2_kt_spec.ml): the induction over the calls of the    *)
(* loop. The invariant S2N_KT_INV0, with the bitmap S2N_KT_BM, holds at the  *)
(* entry (S2N_KT_INIT) and one call keeps it (S2N_KT_STEP). A call is split  *)
(* into the outcome of the callback, or of the function for the missing      *)
(* extension, and the writes of the loop (S2N_KT_DECOMP); the step of the    *)
(* callback is shown for each of the 20 types (S2N_KT_CB_ALL) from the       *)
(* frames of the bytes that it does not write and the claims of its summary  *)
(* relation. The lemma of the reachable states (S2N_KT_REACH), the K/T lemma *)
(* (S2N_KT_PURE) and the closure facts (S2N_KT_CLOSURE) follow. The proof    *)
(* does not read the callbacks: their semantics is in the instance lemmas.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Numbers as bytes of the connection, and the lists of ranges               *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_BYTES_BOUND = prove
 (`!x k l. s2n_elp_bytes_gcc13_O2 x k l < 2 EXP (8 * l)`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

let S2N_KT_BYTES_SPLIT = prove
 (`!y p k m.
     s2n_elp_bytes_gcc13_O2 y p (k + m) =
     s2n_elp_bytes_gcc13_O2 y p k +
     2 EXP (8 * k) * s2n_elp_bytes_gcc13_O2 y (p + k) m`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; LEFT_ADD_DISTRIB; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; DIV_DIV] THEN ARITH_TAC);;

let S2N_KT_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_KT_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_KT_PUT_PARTS = prove
 (`!x k l v.
     s2n_elp_put_gcc13_O2 x k l v MOD 2 EXP (8 * k) = x MOD 2 EXP (8 * k) /\
     s2n_elp_put_gcc13_O2 x k l v DIV 2 EXP (8 * (k + l)) =
     x DIV 2 EXP (8 * (k + l)) /\
     s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
     v MOD 2 EXP (8 * l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `x MOD A < A /\ v MOD B < B` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  ABBREV_TAC `q = x DIV (A * B)` THEN ABBREV_TAC `r = x MOD A` THEN
  ABBREV_TAC `w = v MOD B` THEN
  SUBGOAL_THEN `r + A * w + (A * B) * q = r + A * (w + B * q)`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT];
    SUBGOAL_THEN `r + A * (w + B * q) = (r + A * w) + (A * B) * q`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; MULT_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `a + b = b <=> a = 0`] THEN
    MATCH_MP_TAC DIV_LT THEN
    MATCH_MP_TAC(ARITH_RULE
     `r < A /\ A * (w + 1) <= A * B ==> r + A * w < A * B`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]]);;

let S2N_KT_BYTES_PUT = prove
 (`(!x k l v p m.
      p + m <= k
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v p m.
      k + l <= p
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
          s2n_elp_bytes_gcc13_O2 x p m) /\
   (!x k l v.
      s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) k l =
      v MOD 2 EXP (8 * l))`,
  REWRITE_TAC[S2N_KT_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_KT_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_KT_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_KT_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_KT_PUT_PARTS]]);;


let S2N_KT_LIST_INDUCT_TAC =
  LIST_INDUCT_TAC THENL
   [ALL_TAC;
    STRUCT_CASES_TAC (ISPEC `h:num#num` PAIR_SURJECTIVE)];;

let S2N_KT_IN_APPEND = prove
 (`!a b q. S2N_KT_IN q (APPEND a b) <=> S2N_KT_IN q a \/ S2N_KT_IN q b`,
  S2N_KT_LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; S2N_KT_IN] THEN
  CONV_TAC TAUT);;

let S2N_KT_SAME_REFL = prove
 (`!w c. S2N_KT_SAME w c c`,
  REWRITE_TAC[S2N_KT_SAME]);;

let S2N_KT_SAME_TRANS = prove
 (`!a b c c1 c2.
     S2N_KT_SAME a c c1 /\ S2N_KT_SAME b c1 c2
     ==> S2N_KT_SAME (APPEND a b) c c2`,
  REWRITE_TAC[S2N_KT_SAME; S2N_KT_IN_APPEND] THEN MESON_TAC[]);;

let S2N_KT_INSIDE_IN = prove
 (`!w p l q. S2N_KT_INSIDE (p,l) w /\ p <= q /\ q < p + l
             ==> S2N_KT_IN q w`,
  S2N_KT_LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_KT_INSIDE; S2N_KT_IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_ARITH_TAC;
    DISJ2_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `l:num`; `q:num`])
      THEN
    ASM_REWRITE_TAC[]]);;

let S2N_KT_DISJ_NOT_IN = prove
 (`!w p l q. S2N_KT_DISJ (p,l) w /\ p <= q /\ q < p + l
             ==> ~S2N_KT_IN q w`,
  S2N_KT_LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_KT_DISJ; S2N_KT_IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  (CONJ_TAC THENL
    [ASM_ARITH_TAC;
     FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `l:num`; `q:num`]) THEN
     ASM_REWRITE_TAC[]]));;

let S2N_KT_DISJ_MONO = prove
 (`!w p l l'. S2N_KT_DISJ (p,l) w /\ l' <= l ==> S2N_KT_DISJ (p,l') w`,
  S2N_KT_LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_KT_DISJ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (CONJ_TAC THENL
    [ASM_ARITH_TAC;
     FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `l:num`; `l':num`]) THEN
     ASM_REWRITE_TAC[]]));;

let S2N_KT_SAME_PUT = prove
 (`!c k l v. S2N_KT_SAME [(k,l)] c (s2n_elp_put_gcc13_O2 c k l v)`,
  REWRITE_TAC[S2N_KT_SAME; S2N_KT_IN; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (ASM_CASES_TAC `q < k` THENL
    [MP_TAC(SPECL [`c:num`; `k:num`; `l:num`; `v:num`; `q:num`; `1`]
       (CONJUNCT1 S2N_KT_BYTES_PUT)) THEN
     ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);
     MP_TAC(SPECL [`c:num`; `k:num`; `l:num`; `v:num`; `q:num`; `1`]
       (CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
     ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC;
       REWRITE_TAC[]])]));;


let S2N_KT_BYTES_FROM_SAME = prove
 (`!l w c c' p.
     S2N_KT_SAME w c c' /\ S2N_KT_DISJ (p,l) w /\
     p + l <= s2n_connection_size
     ==> s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 c p l`,
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; MOD_1];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "same") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ADD1; S2N_KT_BYTES_SPLIT] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 c p l`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`w:(num#num)list`; `c:num`; `c':num`;
                                  `p:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC S2N_KT_DISJ_MONO THEN EXISTS_TAC `SUC l` THEN
         ASM_REWRITE_TAC[] THEN ARITH_TAC;
         ASM_ARITH_TAC]);
      REWRITE_TAC[]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~S2N_KT_IN (p + l) w` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_DISJ_NOT_IN THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `SUC l`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "same" (MP_TAC o SPEC `p + l:num` o
    REWRITE_RULE[S2N_KT_SAME]) THEN
  ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]));;

let S2N_KT_MARK_BYTES = prove
 (`!t e p m. (p + m <= 32 * e + 28 \/ 32 * e + 29 <= p)
             ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e) p m =
                 s2n_elp_bytes_gcc13_O2 t p m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 S2N_KT_BYTES_PUT) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT)) THEN ASM_ARITH_TAC]);;


let S2N_KT_SUB_IN = prove
 (`!w w' q. S2N_KT_SUB w w' /\ S2N_KT_IN q w ==> S2N_KT_IN q w'`,
  S2N_KT_LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_KT_SUB; S2N_KT_IN] THEN
  ASM_MESON_TAC[S2N_KT_INSIDE_IN]);;

let S2N_KT_SAME_SUB = prove
 (`!w w' c c'. S2N_KT_SAME w c c' /\ S2N_KT_SUB w w'
               ==> S2N_KT_SAME w' c c'`,
  REWRITE_TAC[S2N_KT_SAME] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[S2N_KT_SUB_IN]);;


let S2N_KT_IDS = prove
 (`s2n_extension_id_gcc13_O2 (S2N_KT_IANA 0) = 11 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 1) = 5 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 2) = 12 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 3) = 7 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 4) = 2 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 5) = 8 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 6) = 19 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 7) = 4 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 8) = 9 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 9) = 3 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 10) = 10 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 11) = 6 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 12) = 1 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 13) = 0 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 14) = 13 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 15) = 14 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 16) = 15 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 17) = 17 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 18) = 18 /\
   s2n_extension_id_gcc13_O2 (S2N_KT_IANA 19) = 16`,
  REWRITE_TAC[S2N_KT_IANA; s2n_extension_id_gcc13_O2;
              s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KT_ID_LT = prove
 (`!j. j < 20 ==> s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) < 21`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[S2N_KT_IDS] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The ids of the 20 types, the table of the hello, bits                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_ID_INJ = prove
 (`!j. j < 20
       ==> !k. k < 20
               ==> s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) =
                   s2n_extension_id_gcc13_O2 (S2N_KT_IANA k)
                   ==> j = k`,
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[S2N_KT_IDS] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_KT_SUPP = prove
 (`!j. j < 20 ==> MEM (S2N_KT_IANA j) s2n_supported_extensions_gcc13_O2`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[S2N_KT_IANA; s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[MEM]);;

let S2N_KT_TABLE_BYTES = prove
 (`!(iana:num->int16) pt i p m.
     (!e. p + m <= 32 * e + 28 \/ 32 * e + 29 <= p)
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) p m =
         s2n_elp_bytes_gcc13_O2 pt p m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC (`i:num`,`i:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[s2n_elp_table_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_KT_MARK_BYTES]);;

let S2N_KT_TABLE_PDATA = prove
 (`!(iana:num->int16) pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_pdata_gcc13_O2] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_KT_TABLE_BYTES THEN
  X_GEN_TAC `e':num` THEN ASM_CASES_TAC `e' < e` THENL
   [DISJ2_TAC THEN ASM_ARITH_TAC; DISJ1_TAC THEN ASM_ARITH_TAC]);;

let S2N_KT_TABLE_B1 = prove
 (`!(iana:num->int16) pt i e.
     (!k. k < i ==> ~(s2n_extension_id_gcc13_O2 (iana k) = e))
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
           (32 * e + 28) 1 =
         s2n_elp_bytes_gcc13_O2 pt (32 * e + 28) 1`,
  REPEAT GEN_TAC THEN SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elp_table_gcc13_O2];
    DISCH_TAC THEN REWRITE_TAC[s2n_elp_table_gcc13_O2] THEN
    SUBGOAL_THEN
      `~(s2n_extension_id_gcc13_O2 ((iana:num->int16) (i:num)) = e)`
      ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    SUBGOAL_THEN
      `!k. k < i ==> ~(s2n_extension_id_gcc13_O2 ((iana:num->int16) k) = e)`
      ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[LT]; ALL_TAC] THEN
    MP_TAC(SPECL [`s2n_elp_table_gcc13_O2 (iana:num->int16) pt (i:num)`;
                  `s2n_extension_id_gcc13_O2 ((iana:num->int16) (i:num))`;
                  `32 * e + 28`; `1`] S2N_KT_MARK_BYTES) THEN
    ANTS_TAC THENL
     [ASM_CASES_TAC
        `e < s2n_extension_id_gcc13_O2 ((iana:num->int16) (i:num))` THENL
       [DISJ1_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
        DISJ2_TAC THEN
        UNDISCH_TAC
         `~(s2n_extension_id_gcc13_O2 ((iana:num->int16) (i:num)) = e)` THEN
        UNDISCH_TAC
         `~(e < s2n_extension_id_gcc13_O2 ((iana:num->int16) (i:num)))` THEN
        ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_KT_TABLE_PPROC = prove
 (`!(iana:num->int16) pt i e.
     (!k. k < i ==> ~(s2n_extension_id_gcc13_O2 (iana k) = e))
     ==> s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
         s2n_elp_pproc_gcc13_O2 pt e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_KT_TABLE_B1 THEN ASM_REWRITE_TAC[]);;

(* the lists of ranges *)

let S2N_KT_SAME_TRANS2 = prove
 (`!w a b c. S2N_KT_SAME w a b /\ S2N_KT_SAME w b c ==> S2N_KT_SAME w a c`,
  REWRITE_TAC[S2N_KT_SAME] THEN MESON_TAC[]);;

let S2N_KT_SAME_PUT0 = prove
 (`!c k v. S2N_KT_SAME [] c (s2n_elp_put_gcc13_O2 c k 0 v)`,
  REWRITE_TAC[S2N_KT_SAME; S2N_KT_IN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (ASM_CASES_TAC `q < k` THENL
    [MP_TAC(SPECL [`c:num`; `k:num`; `0`; `v:num`; `q:num`; `1`]
       (CONJUNCT1 S2N_KT_BYTES_PUT)) THEN
     ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);
     MP_TAC(SPECL [`c:num`; `k:num`; `0`; `v:num`; `q:num`; `1`]
       (CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
     ASM_REWRITE_TAC[] THEN (ANTS_TAC THENL [ASM_ARITH_TAC;
       REWRITE_TAC[]])]));;

let S2N_KT_DISJ_APPEND = prove
 (`!a b p l. S2N_KT_DISJ (p,l) (APPEND a b) <=>
             S2N_KT_DISJ (p,l) a /\ S2N_KT_DISJ (p,l) b`,
  S2N_KT_LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; S2N_KT_DISJ] THEN
  CONV_TAC TAUT);;

(* a sub-range of a range of bytes *)

let S2N_KT_BYTES_SUB = prove
 (`!x p l a l'. a + l' <= l
      ==> s2n_elp_bytes_gcc13_O2 x (p + a) l' =
          (s2n_elp_bytes_gcc13_O2 x p l DIV 2 EXP (8 * a)) MOD 2 EXP (8 * l')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * l = 8 * a + 8 * (l - a)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `MIN (8 * (l - a)) (8 * l') = 8 * l'` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB]);;

let S2N_KT_BYTES_IDX = prove
 (`!x p n i. i < n
      ==> s2n_elp_bytes_gcc13_O2 x (p + i) 1 =
          (s2n_elp_bytes_gcc13_O2 x p n DIV 2 EXP (8 * i)) MOD 256`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `p:num`; `n:num`; `i:num`; `1`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[] THEN CONV_TAC
    NUM_REDUCE_CONV]);;

(* the bits of a bitmap *)

let S2N_KT_ADD_BIT0 = prove
 (`!b a q e k. a < 2 EXP e /\ ~ODD q /\ b = a + 2 EXP e * q
               ==> (numbit k (b + 2 EXP e) <=> numbit k b \/ k = e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b + 2 EXP e = a + 2 EXP e * (q + 1)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NUMBIT_ADD_SHIFT] THEN
  ASM_CASES_TAC `k < e` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(k:num = e)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k:num = e` THENL
   [ASM_REWRITE_TAC[SUB_REFL; numbit; EXP; DIV_1] THEN
    REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH_ODD];
    SUBGOAL_THEN `k - e = SUC((k - e) - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD1; GSYM NUMBIT_DIV2] THEN
    SUBGOAL_THEN `(2 * m + 1) DIV 2 = m /\ (2 * m) DIV 2 = m`
    (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_KT_ADD_BIT = prove
 (`!b e k. ~ODD(b DIV 2 EXP e)
           ==> (ODD((b + 2 EXP e) DIV 2 EXP k) <=>
                ODD(b DIV 2 EXP k) \/ k = e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:num`; `b MOD 2 EXP e`; `b DIV 2 EXP e`; `e:num`; `k:num`]
              S2N_KT_ADD_BIT0) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`b:num`; `2 EXP e`] DIVISION) THEN
      REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[numbit]]);;

let S2N_KT_MARK_BIT = prove
 (`!b e k. ODD(s2n_extension_send_mark_gcc13_O2 b e DIV 2 EXP k) <=>
           ODD(b DIV 2 EXP k) \/ k = e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_extension_send_mark_gcc13_O2] THEN
  ASM_CASES_TAC `ODD(b DIV 2 EXP e)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `k = e` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC S2N_KT_ADD_BIT THEN ASM_REWRITE_TAC[]]);;

(* the 24 bits of a 3-byte field *)

let S2N_KT_BITS24 = prove
 (`!v k. k < 24 ==> (ODD((v MOD 2 EXP 24) DIV 2 EXP k) <=> ODD(v DIV 2 EXP
   k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM numbit; NUMBIT_MOD_EXP] THEN
  ASM_REWRITE_TAC[]);;

(* the groups of an empty extension *)

let S2N_KT_GROUPS_NIL = prove
 (`S2N_KT_GROUPS [] = []`,
  REWRITE_TAC[S2N_KT_GROUPS; s2n_get_supported_groups_gcc13_O2;
              tls_get_vector_of; tls_get_vector; tls_get_uint; tls_get_bytes;
              tls_bind] THEN
  REWRITE_TAC[LENGTH; ARITH_RULE `2 <= 0 <=> F`; COND_CLAUSES; tls_bind;
              option_DISTINCT; EXISTS_SIMP]);;

(* ------------------------------------------------------------------------- *)
(* The ranges that the loop around the callbacks writes                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LOOPW = new_definition
 `S2N_KT_LOOPW : (num#num)list =
    [(83,6); (2836,1); (2868,1); (2900,1); (2932,1); (2964,1); (2996,1);
     (3028,1); (3060,1); (3092,1); (3124,1); (3156,1); (3188,1); (3220,1);
     (3252,1); (3284,1); (3316,1); (3348,1); (3380,1); (3412,1); (3444,1);
     (3476,1)]`;;

(* ------------------------------------------------------------------------- *)
(* The ranges of the loop, the skip conditions, the outcomes of the          *)
(* missing functions                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_EVAL_TAC defs =
  REPEAT(CHANGED_TAC(REWRITE_TAC defs THEN
                     CONV_TAC(DEPTH_CONV NUM_RED_CONV))) THEN
  REWRITE_TAC[];;

let S2N_KT_SUB_LOOPW = prove
 (`S2N_KT_SUB S2N_KT_LOOPW S2N_KT_WALL`,
  S2N_KT_EVAL_TAC [S2N_KT_LOOPW; S2N_KT_WALL; S2N_KT_SUB; S2N_KT_INSIDE]);;

let S2N_KT_SUB_W = prove
 (`!j. j < 20 ==> S2N_KT_SUB (S2N_KT_W j) S2N_KT_WALL`,
  CONV_TAC EXPAND_CASES_CONV THEN
  S2N_KT_EVAL_TAC [S2N_KT_W; S2N_KT_WALL; S2N_KT_SUB; S2N_KT_INSIDE]);;

let S2N_KT_SUB_WM = prove
 (`!j. j < 20 ==> S2N_KT_SUB (S2N_KT_WM j) S2N_KT_WALL`,
  CONV_TAC EXPAND_CASES_CONV THEN
  S2N_KT_EVAL_TAC [S2N_KT_WM; S2N_KT_WALL; S2N_KT_SUB; S2N_KT_INSIDE]);;

let S2N_KT_W_83 = prove
 (`!j. j < 20 ==> S2N_KT_DISJ (83,3) (S2N_KT_W j) /\
                  S2N_KT_DISJ (83,3) (S2N_KT_WM j)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  S2N_KT_EVAL_TAC [S2N_KT_W; S2N_KT_WM; S2N_KT_DISJ]);;

(* the flag of the entry e, and the bitmaps, are inside the loop ranges *)

let S2N_KT_SAME_FLAG = prove
 (`!c e v. e < 21
           ==> S2N_KT_SAME S2N_KT_LOOPW c
                (s2n_elp_put_gcc13_O2 c (2808 + 32 * e + 28) 1 v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_SUB THEN
  EXISTS_TAC `[(2808 + 32 * e + 28,1)]` THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_KT_SAME_PUT];
    UNDISCH_TAC `e < 21` THEN SPEC_TAC(`e:num`,`e:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    S2N_KT_EVAL_TAC [S2N_KT_SUB; S2N_KT_INSIDE; S2N_KT_LOOPW]]);;

let S2N_KT_SAME_BM = prove
 (`!c off v. (off = 83 \/ off = 86)
             ==> S2N_KT_SAME S2N_KT_LOOPW c
                  (s2n_elp_put_gcc13_O2 c off 3 v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_KT_SAME_SUB THEN
  EXISTS_TAC `[(off:num,3)]` THEN CONJ_TAC THENL
   [REWRITE_TAC[S2N_KT_SAME_PUT];
    FIRST_X_ASSUM DISJ_CASES_TAC THEN
    ASM_REWRITE_TAC[S2N_KT_SUB; S2N_KT_INSIDE; S2N_KT_LOOPW] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[]]);;

(* the response flag and the minimum versions *)

let S2N_KT_RESP_BIT = prove
 (`!j. bit 0 (S2N_KT_RESP j) <=> j = 14`,
  GEN_TAC THEN REWRITE_TAC[S2N_KT_RESP] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_ODD]);;

let S2N_KT_NOSKIP = prove
 (`!c j. j < 20
         ==> ((1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34)
              ==> ~(val(s2n_elp_av_gcc13_O2 c) < val(S2N_KT_MINV j)))`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[S2N_KT_MINV; s2n_elp_av_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD_0; NOT_LT; LE_0] THEN
  REPEAT CONJ_TAC THEN
  (DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV));;

(* the outcome of a function for a missing extension *)

let S2N_KT_PUT04_SAME = prove
 (`!c v. ((v MOD 2 EXP 32) DIV 2 EXP 24) MOD 256 =
         (s2n_elp_bytes_gcc13_O2 c 0 4 DIV 2 EXP 24) MOD 256
         ==> S2N_KT_SAME [(0,3)] c (s2n_elp_put_gcc13_O2 c 0 4 v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_SAME; S2N_KT_IN] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `q:num = 3` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c 0 4 v`; `0`; `4`; `3`; `1`]
             S2N_KT_BYTES_SUB) THEN
    MP_TAC(SPECL [`c:num`; `0`; `4`; `3`; `1`] S2N_KT_BYTES_SUB) THEN
    REWRITE_TAC[ARITH_RULE `3 + 1 <= 4`; ADD_CLAUSES] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
    CONV_TAC NUM_REDUCE_CONV THEN RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV)
      THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:num`; `0`; `4`; `v:num`; `q:num`; `1`]
      (CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_KT_PUT04_WORD = prove
 (`!c v. word_and (word v:int32) (word S2N_CHV2_WORD_KEEP) =
         word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
                  (word S2N_CHV2_WORD_KEEP)
         ==> S2N_KT_WORD (s2n_elp_put_gcc13_O2 c 0 4 v) = S2N_KT_WORD c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_WORD] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  SUBGOAL_THEN `word(v MOD 2 EXP (8 * 4)):int32 = word v`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ARITH_RULE `8 * 4 = 32`] THEN
    MP_TAC(INST_TYPE [`:32`,`:N`] WORD_MOD_SIZE) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_THEN(MP_TAC o SPEC `v:num`) THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_MASK_BYTE3 = prove
 (`!x. x < 2 EXP 32
       ==> (val(word_and (word x:int32) (word 0xfffffff7)) DIV 2 EXP 24) MOD
           256 = (x DIV 2 EXP 24) MOD 256`,
  REPEAT STRIP_TAC THEN
  MP_TAC(WORD_BLAST `!w:int32. word_subword (word_and w (word 0xfffffff7))
                                  (24,8):byte = word_subword w (24,8)`) THEN
  DISCH_THEN(MP_TAC o SPEC `word x:int32`) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_KT_MASK_WORD = prove
 (`!x:num. word_and (word(val(word_and (word x:int32) (word
   0xfffffff7))):int32)
                    (word S2N_CHV2_WORD_KEEP) =
           word_and (word x:int32) (word S2N_CHV2_WORD_KEEP)`,
  GEN_TAC THEN REWRITE_TAC[S2N_CHV2_WORD_KEEP; WORD_VAL] THEN
  MP_TAC(WORD_BLAST `!w:int32. word_and (word_and w (word 0xfffffff7))
                                 (word 4294897639) =
                              word_and w (word 4294897639)`) THEN
  DISCH_THEN(MP_TAC o SPEC `word x:int32`) THEN REWRITE_TAC[]);;

let S2N_KT_MS13 = prove
 (`!c. S2N_KT_SAME [(0,3)] c (s2n_elp_put_gcc13_O2 c 0 4 (S2N_KT_MW 13 c)) /\
       S2N_KT_WORD (s2n_elp_put_gcc13_O2 c 0 4 (S2N_KT_MW 13 c)) =
       S2N_KT_WORD c`,
  GEN_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 0 4 < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:num`; `0`; `4`] S2N_KT_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_MW; ARITH_EQ] THEN COND_CASES_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KT_PUT04_SAME THEN
      ASM_SIMP_TAC[MOD_LT];
      MATCH_MP_TAC S2N_KT_PUT04_WORD THEN REFL_TAC];
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KT_PUT04_SAME THEN
      SUBGOAL_THEN
       `val(word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
                     (word 0xfffffff7)) < 2 EXP 32`
      ASSUME_TAC THENL
       [MP_TAC(ISPEC `word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
                         (word 0xfffffff7)` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32]; ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT; S2N_KT_MASK_BYTE3];
      MATCH_MP_TAC S2N_KT_PUT04_WORD THEN REWRITE_TAC[S2N_KT_MASK_WORD]]]);;

let S2N_KT_MS17 = prove
 (`!c. S2N_KT_SAME [(4120,4)] c
        (s2n_elp_put_gcc13_O2 c 4120 4 (S2N_KT_MW 17 c)) /\
       s2n_elp_bytes_gcc13_O2
        (s2n_elp_put_gcc13_O2 c 4120 4 (S2N_KT_MW 17 c)) 4120 4 =
       (if s2n_elp_bytes_gcc13_O2 c 4120 4 = 0 then 2
        else s2n_elp_bytes_gcc13_O2 c 4120 4)`,
  GEN_TAC THEN REWRITE_TAC[S2N_KT_SAME_PUT] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  REWRITE_TAC[S2N_KT_MW; ARITH_EQ] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 4120 4 < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:num`; `4120`; `4`] S2N_KT_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_KT_MS_PUT = prove
 (`!c j. j < 20
         ==> S2N_KT_MS j c (s2n_elp_put_gcc13_O2 c (S2N_KT_WO j) (S2N_KT_WL j)
                              (S2N_KT_MW j c))`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[S2N_KT_MS; S2N_KT_WM; S2N_KT_WO; S2N_KT_WL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_KT_SAME_PUT0; S2N_KT_MS13; S2N_KT_MS17]);;

(* ------------------------------------------------------------------------- *)
(* Facts about the table used by the decomposition of a call                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INJ_STEP = prove
 (`!(iana:num->int16) j.
     j < 20 /\ (!k. k < 20 ==> iana k = S2N_KT_IANA k)
     ==> !k. k < j ==> ~(s2n_extension_id_gcc13_O2 (iana k) =
                         s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k < 20` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iana:num->int16) k = S2N_KT_IANA k` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(SPEC `k:num` S2N_KT_ID_INJ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* the entry of the type j in the table at the call j *)

let S2N_KT_PPROC_J = prove
 (`!(iana:num->int16) pt j.
     j < 20 /\ (!k. k < 20 ==> iana k = S2N_KT_IANA k)
     ==> s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt j)
          (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) =
         s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (S2N_KT_IANA
           j))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_TABLE_PPROC THEN
  MATCH_MP_TAC S2N_KT_INJ_STEP THEN ASM_REWRITE_TAC[]);;

let S2N_KT_PRES_J = prove
 (`!(iana:num->int16) pt j.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt j)
      (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) = word 0 <=>
     ~S2N_KT_PRES pt j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_TABLE_PDATA; S2N_KT_PRES]);;

let S2N_KT_NOBIT = prove
 (`!d pt j. S2N_KT_TABLE d pt /\ j < 20
            ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                         (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_TABLE d pt` THEN REWRITE_TAC[S2N_KT_TABLE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[S2N_KT_ID_LT]; ASM_REWRITE_TAC[]]);;

let S2N_KT_FLAG_83 = prove
 (`!c e v. s2n_elp_bytes_gcc13_O2
            (s2n_elp_put_gcc13_O2 c (2808 + 32 * e + 28) 1 v) 83 3 =
           s2n_elp_bytes_gcc13_O2 c 83 3`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(CONJUNCT1 S2N_KT_BYTES_PUT) THEN
    ARITH_TAC);;

let S2N_KT_PUT_83 = prove
 (`!c j. j < 20
         ==> s2n_elp_bytes_gcc13_O2
              (s2n_elp_put_gcc13_O2 c (S2N_KT_WO j) (S2N_KT_WL j)
                (S2N_KT_MW j c)) 83 3 =
             s2n_elp_bytes_gcc13_O2 c 83 3`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[S2N_KT_WO; S2N_KT_WL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC(CONJUNCT1 S2N_KT_BYTES_PUT) THEN ARITH_TAC;
         MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT)) THEN ARITH_TAC]);;

let S2N_KT_RS_SAME = prove
 (`!mdr d nc cp cid csz cnid kv ptf j c m c' m'.
     S2N_KT_RS mdr d nc cp cid csz cnid kv ptf j c m c' m'
     ==> S2N_KT_SAME (S2N_KT_W j) c c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_RS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_SAME_FLAG2 = prove
 (`!c x e v. e < 21 /\ S2N_KT_SAME S2N_KT_LOOPW c x
             ==> S2N_KT_SAME S2N_KT_LOOPW c
                  (s2n_elp_put_gcc13_O2 x (2808 + 32 * e + 28) 1 v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_TRANS2 THEN
  EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_KT_SAME_FLAG THEN ASM_REWRITE_TAC[]);;

let S2N_KT_ID_LT_J = prove
 (`!j. j < 20 ==> s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) < 21`,
  ACCEPT_TAC S2N_KT_ID_LT);;

let S2N_KT_PUT_86_83 = prove
 (`!x v. s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x 86 3 v) 83 3 =
         s2n_elp_bytes_gcc13_O2 x 83 3`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(CONJUNCT1 S2N_KT_BYTES_PUT) THEN
    ARITH_TAC);;

let S2N_KT_PUT_83_83 = prove
 (`!x v. s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x 83 3 v) 83 3 =
         v MOD 2 EXP 24`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Frames of the bytes of the connection                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_FR_ALL = prove
 (`!w c c'. S2N_KT_SAME w c c'
    ==> (S2N_KT_DISJ (0,4) w ==>
         s2n_elp_bytes_gcc13_O2 c' 0 4 = s2n_elp_bytes_gcc13_O2 c 0 4) /\
        (S2N_KT_DISJ (83,3) w ==>
         s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83 3) /\
        (S2N_KT_DISJ (163,1) w ==>
         s2n_elp_bytes_gcc13_O2 c' 163 1 = s2n_elp_bytes_gcc13_O2 c 163 1) /\
        (S2N_KT_DISJ (616,32) w ==>
         s2n_elp_bytes_gcc13_O2 c' 616 32 = s2n_elp_bytes_gcc13_O2 c 616 32) /\
        (S2N_KT_DISJ (600,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 600 8 = s2n_elp_bytes_gcc13_O2 c 600 8) /\
        (S2N_KT_DISJ (648,16) w ==>
         s2n_elp_bytes_gcc13_O2 c' 648 16 = s2n_elp_bytes_gcc13_O2 c 648 16) /\
        (S2N_KT_DISJ (648,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8) /\
        (S2N_KT_DISJ (656,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8) /\
        (S2N_KT_DISJ (664,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 664 8 = s2n_elp_bytes_gcc13_O2 c 664 8) /\
        (S2N_KT_DISJ (672,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 672 8 = s2n_elp_bytes_gcc13_O2 c 672 8) /\
        (S2N_KT_DISJ (752,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 752 8 = s2n_elp_bytes_gcc13_O2 c 752 8) /\
        (S2N_KT_DISJ (768,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 768 8 = s2n_elp_bytes_gcc13_O2 c 768 8) /\
        (S2N_KT_DISJ (776,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 776 8 = s2n_elp_bytes_gcc13_O2 c 776 8) /\
        (S2N_KT_DISJ (856,8) w ==>
         s2n_elp_bytes_gcc13_O2 c' 856 8 = s2n_elp_bytes_gcc13_O2 c 856 8) /\
        (S2N_KT_DISJ (1156,257) w ==>
         s2n_elp_bytes_gcc13_O2 c' 1156 257 =
         s2n_elp_bytes_gcc13_O2 c 1156 257) /\
        (S2N_KT_DISJ (1412,1) w ==>
         s2n_elp_bytes_gcc13_O2 c' 1412 1 = s2n_elp_bytes_gcc13_O2 c 1412 1) /\
        (S2N_KT_DISJ (2028,4) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2028 4 = s2n_elp_bytes_gcc13_O2 c 2028 4) /\
        (S2N_KT_DISJ (2064,2) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2064 2 = s2n_elp_bytes_gcc13_O2 c 2064 2) /\
        (S2N_KT_DISJ (2088,1) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2088 1 = s2n_elp_bytes_gcc13_O2 c 2088 1) /\
        (S2N_KT_DISJ (2128,1) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2128 1 = s2n_elp_bytes_gcc13_O2 c 2128 1) /\
        (S2N_KT_DISJ (2383,1) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2383 1 = s2n_elp_bytes_gcc13_O2 c 2383 1) /\
        (S2N_KT_DISJ (2384,256) w ==>
         s2n_elp_bytes_gcc13_O2 c' 2384 256 =
         s2n_elp_bytes_gcc13_O2 c 2384 256) /\
        (S2N_KT_DISJ (4120,4) w ==>
         s2n_elp_bytes_gcc13_O2 c' 4120 4 = s2n_elp_bytes_gcc13_O2 c 4120 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN EXISTS_TAC `w:(num#num)list` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the slots of the curves, as a view of the 32 bytes at 616 *)

let S2N_KT_SLOTS_VIEW = prove
 (`!c k. k < 4
         ==> S2N_KT_SLOTS c k =
             word((s2n_elp_bytes_gcc13_O2 c 616 32 DIV 2 EXP (64 * k)) MOD
                  2 EXP 64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_SLOTS] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`c:num`; `616`; `32`; `8 * k`; `8`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`; ARITH_RULE `8 * (8 * k) = 64 * k`]);;

let S2N_KT_SLOTS_FRAME = prove
 (`!c c'. s2n_elp_bytes_gcc13_O2 c' 616 32 = s2n_elp_bytes_gcc13_O2 c 616 32
          ==> !k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_KT_SLOTS_VIEW]);;

(* ------------------------------------------------------------------------- *)
(* Locality of the folds over the curves                                     *)
(* ------------------------------------------------------------------------- *)

(* locality of the folds over the curves *)

let S2N_KT_FIRST_CONG = prove
 (`!n (P:num->bool) (Q:num->bool).
     (!i. i < n ==> (P i <=> Q i))
     ==> s2n_key_share_first_gcc13_O2 n P = s2n_key_share_first_gcc13_O2 n Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN
  SUBGOAL_THEN `!i. i < n /\ (P:num->bool) i <=> i < n /\ (Q:num->bool) i`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_KT_CHOICE_CONG = prove
 (`!nc (f:num->int64) (g:num->int64).
     (!j. j < nc ==> f j = g j)
     ==> s2n_sg_curve_choice_gcc13_O2 nc f = s2n_sg_curve_choice_gcc13_O2 nc
       g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
  SUBGOAL_THEN `!j. j < nc /\ ~((f:num->int64) j = word 0) <=>
                    j < nc /\ ~((g:num->int64) j = word 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_CASES_TAC `j:num < nc` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPEC `\j:num. j < nc /\ ~((g:num->int64) j = word 0)` MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[] THEN MESON_TAC[]);;

let S2N_KT_KSC_STEP_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (f:num->int64)
    (g:num->int64) (cc:int64) (g0:int16) (k:byte list) (b:bool).
     (!j. j < nc ==> f j = g j)
     ==> s2n_key_share_curve_step_gcc13_O2 nc cp cid csz f cc (g0,k,b) =
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz g cc (g0,k,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = (cc:int64) \/
           ~((f:num->int64) j = word 0) /\ (cid:num->int16) j = (g0:int16)) =
    s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = (cc:int64) \/
           ~((g:num->int64) j = word 0) /\ (cid:num->int16) j = (g0:int16))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_FIRST_CONG THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_KSC_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (f:num->int64)
    (g:num->int64) l cc.
     (!j. j < nc ==> f j = g j)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz f cc l =
         s2n_key_share_curve_gcc13_O2 nc cp cid csz g cc l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC (`cc:int64`,`cc:int64`) THEN
  SPEC_TAC (`l:(int16#byte list#bool)list`,`l:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_curve_gcc13_O2] THEN
  GEN_TAC THEN
  SUBGOAL_THEN
   `s2n_key_share_curve_step_gcc13_O2 nc cp cid csz (f:num->int64) cc
      (h:int16#byte list#bool) =
    s2n_key_share_curve_step_gcc13_O2 nc cp cid csz (g:num->int64) cc h`
  ASSUME_TAC THENL
   [SPEC_TAC (`h:int16#byte list#bool`,`h:int16#byte list#bool`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_KT_KSC_STEP_CONG THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Frames of the predicates of the invariant                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_DISJ_SUB = prove
 (`!w p l p' l'. S2N_KT_DISJ (p,l) w /\ p <= p' /\ p' + l' <= p + l
                 ==> S2N_KT_DISJ (p',l') w`,
  S2N_KT_LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_KT_DISJ] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `l:num`; `p':num`; `l':num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_KT_CURS_FRAME = prove
 (`!nc cp cid gs c c'.
     (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k)
     ==> (S2N_KT_CURS nc cp cid gs c' <=> S2N_KT_CURS nc cp cid gs c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KT_CURS] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `k < 4` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[S2N_KT_SLOTS] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let S2N_KT_CUR0_FRAME = prove
 (`!nc cp c c'. s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648
   8
                ==> (S2N_KT_CUR0 nc cp c' <=> S2N_KT_CUR0 nc cp c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KT_CUR0] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_KEMZ_FRAME = prove
 (`!c c'. s2n_elp_bytes_gcc13_O2 c' 664 8 = s2n_elp_bytes_gcc13_O2 c 664 8 /\
          s2n_elp_bytes_gcc13_O2 c' 672 8 = s2n_elp_bytes_gcc13_O2 c 672 8 /\
          s2n_elp_bytes_gcc13_O2 c' 752 8 = s2n_elp_bytes_gcc13_O2 c 752 8 /\
          s2n_elp_bytes_gcc13_O2 c' 768 8 = s2n_elp_bytes_gcc13_O2 c 768 8 /\
          s2n_elp_bytes_gcc13_O2 c' 776 8 = s2n_elp_bytes_gcc13_O2 c 776 8 /\
          s2n_elp_bytes_gcc13_O2 c' 856 8 = s2n_elp_bytes_gcc13_O2 c 856 8
          ==> (S2N_KT_KEMZ c' <=> S2N_KT_KEMZ c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_KT_KEMZ] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_KEYS_FRAME = prove
 (`!nc cp cid cnid kv ptf ks c c' m.
     s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8 /\
     s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8
     ==> (S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m <=>
          S2N_KT_KEYS nc cp cid cnid kv ptf ks c m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_KT_KEYS] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_WORD_FRAME = prove
 (`!c c'. s2n_elp_bytes_gcc13_O2 c' 0 4 = s2n_elp_bytes_gcc13_O2 c 0 4
          ==> S2N_KT_WORD c' = S2N_KT_WORD c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KT_WORD] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_C14_FRAME = prove
 (`!(nc:num) (cp:num->int64) (cid:num->int16) (csz:num->byte)
    (ks:(int16#byte list)list) (vc:bool list) c c'.
     nc <= 4 /\
     s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8 /\
     (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k)
     ==> (word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
          s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c')
           (word 0) (s2n_key_share_zip_gcc13_O2 ks vc) <=>
          word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 =
          s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c)
           (word 0) (s2n_key_share_zip_gcc13_O2 ks vc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c')
      (word 0) (s2n_key_share_zip_gcc13_O2 ks vc) =
    s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c)
      (word 0) (s2n_key_share_zip_gcc13_O2 ks vc)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_KSC_CONG THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;


let S2N_KT_KSC_SLOTS = prove
 (`!(nc:num) (cp:num->int64) (cid:num->int16) (csz:num->byte) acc l c c'.
     nc <= 4 /\ (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c') acc l =
         s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c) acc l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_KSC_CONG THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_KT_SIGS_FRAME = prove
 (`!ss c c'. s2n_elp_bytes_gcc13_O2 c' 1156 257 =
             s2n_elp_bytes_gcc13_O2 c 1156 257
             ==> (S2N_KT_SIGS ss c' <=> S2N_KT_SIGS ss c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KT_SIGS] THEN
  ASM_CASES_TAC `LENGTH (ss:int16 list) <= 128` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c' 1412 1 =
                s2n_elp_bytes_gcc13_O2 c 1412 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c':num`; `1156`; `257`; `256`; `1`] S2N_KT_BYTES_SUB) THEN
    MP_TAC(SPECL [`c:num`; `1156`; `257`; `256`; `1`] S2N_KT_BYTES_SUB) THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < LENGTH (ss:int16 list)
                    ==> s2n_elp_bytes_gcc13_O2 c' (1156 + 2 * i) 2 =
                        s2n_elp_bytes_gcc13_O2 c (1156 + 2 * i) 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c':num`; `1156`; `257`; `2 * i`; `2`] S2N_KT_BYTES_SUB) THEN
    MP_TAC(SPECL [`c:num`; `1156`; `257`; `2 * i`; `2`] S2N_KT_BYTES_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* All the frames of the invariant, for a list of ranges                     *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_FRAMES_STMT =
 `!w c c'. S2N_KT_SAME w c c'
    ==> (S2N_KT_DISJ (0,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 0 4 = s2n_elp_bytes_gcc13_O2 c 0 4 /\
             S2N_KT_WORD c' = S2N_KT_WORD c) /\
        (S2N_KT_DISJ (83,3) w
         ==> s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83 3) /\
        (S2N_KT_DISJ (163,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 163 1 = s2n_elp_bytes_gcc13_O2 c 163 1)
           /\
        (S2N_KT_DISJ (616,32) w
         ==> s2n_elp_bytes_gcc13_O2 c' 616 32 =
             s2n_elp_bytes_gcc13_O2 c 616 32 /\
             (!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k) /\
             (!nc cp cid gs. S2N_KT_CURS nc cp cid gs c' <=>
                             S2N_KT_CURS nc cp cid gs c)) /\
        (S2N_KT_DISJ (600,8) w
         ==> s2n_elp_bytes_gcc13_O2 c' 600 8 = s2n_elp_bytes_gcc13_O2 c 600 8)
           /\
        (S2N_KT_DISJ (648,16) w
         ==> s2n_elp_bytes_gcc13_O2 c' 648 16 =
             s2n_elp_bytes_gcc13_O2 c 648 16 /\
             s2n_elp_bytes_gcc13_O2 c' 648 8 = s2n_elp_bytes_gcc13_O2 c 648 8
               /\
             s2n_elp_bytes_gcc13_O2 c' 656 8 = s2n_elp_bytes_gcc13_O2 c 656 8
               /\
             (!nc cp. S2N_KT_CUR0 nc cp c' <=> S2N_KT_CUR0 nc cp c) /\
             (!nc cp cid cnid kv ptf ks m.
                S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m <=>
                S2N_KT_KEYS nc cp cid cnid kv ptf ks c m)) /\
        (S2N_KT_DISJ (664,8) w /\ S2N_KT_DISJ (672,8) w /\
         S2N_KT_DISJ (752,8) w /\ S2N_KT_DISJ (768,8) w /\
         S2N_KT_DISJ (776,8) w /\ S2N_KT_DISJ (856,8) w
         ==> (S2N_KT_KEMZ c' <=> S2N_KT_KEMZ c)) /\
        (S2N_KT_DISJ (1156,257) w
         ==> s2n_elp_bytes_gcc13_O2 c' 1156 257 =
             s2n_elp_bytes_gcc13_O2 c 1156 257 /\
             (!ss. S2N_KT_SIGS ss c' <=> S2N_KT_SIGS ss c)) /\
        (S2N_KT_DISJ (1412,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 1412 1 =
             s2n_elp_bytes_gcc13_O2 c 1412 1) /\
        (S2N_KT_DISJ (2028,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2028 4 =
             s2n_elp_bytes_gcc13_O2 c 2028 4) /\
        (S2N_KT_DISJ (2064,2) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2064 2 =
             s2n_elp_bytes_gcc13_O2 c 2064 2) /\
        (S2N_KT_DISJ (2088,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2088 1 =
             s2n_elp_bytes_gcc13_O2 c 2088 1) /\
        (S2N_KT_DISJ (2128,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
             s2n_elp_bytes_gcc13_O2 c 2128 1) /\
        (S2N_KT_DISJ (2383,1) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2383 1 =
             s2n_elp_bytes_gcc13_O2 c 2383 1) /\
        (S2N_KT_DISJ (2384,256) w
         ==> s2n_elp_bytes_gcc13_O2 c' 2384 256 =
             s2n_elp_bytes_gcc13_O2 c 2384 256) /\
        (S2N_KT_DISJ (4120,4) w
         ==> s2n_elp_bytes_gcc13_O2 c' 4120 4 =
             s2n_elp_bytes_gcc13_O2 c 4120 4)`;;

let S2N_KT_FRAMES_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`w:(num#num)list`; `c:num`; `c':num`] S2N_KT_FR_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC S2N_KT_WORD_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `!k. k < 4 ==> S2N_KT_SLOTS c' k = S2N_KT_SLOTS c k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_SLOTS_FRAME THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC S2N_KT_CURS_FRAME THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `S2N_KT_DISJ (648,8) w /\ S2N_KT_DISJ (656,8) w`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC S2N_KT_DISJ_SUB THEN
      MAP_EVERY EXISTS_TAC [`648`; `16`] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_KT_CUR0_FRAME THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_KT_KEYS_FRAME THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC S2N_KT_KEMZ_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC S2N_KT_SIGS_FRAME THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_SIMP_TAC[]];;

let S2N_KT_FRAMES = prove (S2N_KT_FRAMES_STMT, S2N_KT_FRAMES_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decomposition of one call of the loop                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_DECOMP_STMT =
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) j m c m' c1.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\ j < 20 /\
    (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34) /\
    s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1
    ==> ?c'. S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt j c m c' m' /\
             S2N_KT_SAME S2N_KT_LOOPW c' c1 /\
             s2n_elp_bytes_gcc13_O2 c1 83 3 =
             (if S2N_KT_PRES pt j /\ ~(j = 14)
              then (s2n_extension_send_mark_gcc13_O2
                     (s2n_elp_bytes_gcc13_O2 c 83 3)
                     (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
              else s2n_elp_bytes_gcc13_O2 c 83 3)`;;

let S2N_KT_DECOMP_PRE_TAC =
    REPEAT GEN_TAC THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA k
      /\ (resp:num->byte) k = S2N_KT_RESP k /\ (minv:num->int16) k =
      S2N_KT_MINV k` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA k`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(iana:num->int16) j = S2N_KT_IANA j /\ (resp:num->byte) j =
      S2N_KT_RESP j /\ (minv:num->int16) j = S2N_KT_MINV j` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2
      (iana:num->int16) pt j) (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) =
      s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))`
      ASSUME_TAC THENL [MATCH_MP_TAC S2N_KT_PPROC_J THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2
      (S2N_KT_IANA j)))` ASSUME_TAC THENL [MATCH_MP_TAC S2N_KT_NOBIT THEN
      EXISTS_TAC `d:num->byte list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(s2n_elp_av_gcc13_O2 c) < val(S2N_KT_MINV j))`
      ASSUME_TAC THENL [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (SPEC_ALL
      S2N_KT_NOSKIP) |> fun th -> th) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `s2n_elg_step_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
      S2N_KT_MW
     S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt j m c m' c1` THEN
    REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elg_stept_gcc13_O2;
      s2n_epg_ok_gcc13_O2] THEN
    ASM_REWRITE_TAC[S2N_KT_PRES_J; S2N_KT_RESP_BIT];;

(* the id of the type j is below 21 *)

let S2N_KT_FLAG_SAME_J = prove
 (`!c j v. j < 20
           ==> S2N_KT_SAME S2N_KT_LOOPW c
                (s2n_elp_put_gcc13_O2 c
                  (2808 + 32 * s2n_extension_id_gcc13_O2 (S2N_KT_IANA j) + 28)
                  1 v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_FLAG THEN
  ASM_SIMP_TAC[S2N_KT_ID_LT]);;

let S2N_KT_DECOMP_PRES_TAC =
  STRIP_TAC THEN EXISTS_TAC `c':num` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[S2N_KT_OUT];
    ASM_REWRITE_TAC[s2n_epg_flag_gcc13_O2; s2n_epg_bitmap_offset_gcc13_O2;
                    S2N_KT_RESP_BIT] THEN
    MATCH_MP_TAC S2N_KT_SAME_FLAG2 THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      MATCH_MP_TAC S2N_KT_SAME_BM THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c' 83 3 = s2n_elp_bytes_gcc13_O2 c 83
      3`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN EXISTS_TAC `S2N_KT_W j` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_RS_SAME THEN
        MAP_EVERY EXISTS_TAC [`mdr:num->int64->num->(byte)list->bool`;
          `d:num->byte list`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
          `csz:num->byte`; `cnid:num->int32`; `kv:num->int64->kex_obj option`;
          `ptf:num->byte list->byte list`; `m:num`; `m':num`] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPEC `j:num` S2N_KT_W_83) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[];
        CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83;
                    s2n_epg_bitmap_offset_gcc13_O2; S2N_KT_RESP_BIT] THEN
    ASM_CASES_TAC `j = 14` THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[S2N_KT_PUT_86_83; S2N_KT_PUT_83_83]];;

let S2N_KT_SUBST_VAR_TAC name =
  fun (asl,w) ->
    let th = find (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Var(n,_)),_) -> n = name
      | _ -> false) (map snd asl) in
    SUBST_ALL_TAC th (asl,w);;

let S2N_KT_DECOMP_ABS_TAC =
  ASM_CASES_TAC `j = 14 /\ ~ODD(s2n_elp_bytes_gcc13_O2 c 80 3 DIV 2 EXP
    s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))` THENL
   [POP_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th] THEN ASSUME_TAC th) THEN
    STRIP_TAC THEN EXISTS_TAC `c:num` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_OUT; S2N_KT_MS; S2N_KT_SAME_REFL] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN
      MATCH_MP_TAC S2N_KT_SAME_FLAG THEN ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83]];
    POP_ASSUM(fun th -> REWRITE_TAC[EQF_INTRO th] THEN ASSUME_TAC th) THEN
    STRIP_TAC THEN
    EXISTS_TAC `s2n_elp_put_gcc13_O2 c (S2N_KT_WO j) (S2N_KT_WL j) (S2N_KT_MW j
      c)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_OUT] THEN ASM_SIMP_TAC[S2N_KT_MS_PUT];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2] THEN
      MATCH_MP_TAC S2N_KT_SAME_FLAG THEN ASM_SIMP_TAC[S2N_KT_ID_LT_J];
      S2N_KT_SUBST_VAR_TAC "c1" THEN
      REWRITE_TAC[s2n_epg_flag_gcc13_O2; S2N_KT_FLAG_83] THEN
      ASM_SIMP_TAC[S2N_KT_PUT_83]]];;

let S2N_KT_DECOMP = prove
 (S2N_KT_DECOMP_STMT,
  S2N_KT_DECOMP_PRE_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  ASM_CASES_TAC `S2N_KT_PRES pt j` THEN ASM_REWRITE_TAC[] THENL
   [S2N_KT_DECOMP_PRES_TAC; S2N_KT_DECOMP_ABS_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ranges written by the callbacks inside the whole list                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_WALL_STEP = prove
 (`!a c c' w. S2N_KT_SAME S2N_KT_WALL a c /\ S2N_KT_SAME w c c' /\
              S2N_KT_SUB w S2N_KT_WALL
              ==> S2N_KT_SAME S2N_KT_WALL a c'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_SAME_TRANS2 THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_KT_SAME_SUB THEN EXISTS_TAC `w:(num#num)list` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the callbacks that write the curves                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_CURVE_SLOT_PW = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs (o1:num->int64) (o2:num->int64) k.
     o1 k = o2 k
     ==> s2n_sg_curve_slot_gcc13_O2 nc cp cid gs o1 k =
         s2n_sg_curve_slot_gcc13_O2 nc cp cid gs o2 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_CHOICE_SLOTS = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs c ccx.
     nc <= 4 /\ (!k. k < 4 ==> S2N_KT_SLOTS c k = S2N_KT_SLOTS ccx k)
     ==> s2n_sg_curve_choice_gcc13_O2 nc
          (s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS c)) =
         s2n_sg_curve_choice_gcc13_O2 nc
          (s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS ccx))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_CHOICE_CONG THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_CURVE_SLOT_PW THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_KT_CURS_STEP = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs c c'.
     S2N_KT_CURS nc cp cid gs c /\
     (!k. k < 4 ==> S2N_KT_SLOTS c' k =
                    s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS c) k)
     ==> S2N_KT_CURS nc cp cid gs c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_CURS nc cp cid gs c` THEN
  REWRITE_TAC[S2N_KT_CURS] THEN DISCH_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2;
              S2N_KT_SLOTS] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

let S2N_KT_NOT_SOME = prove
 (`!f:(int16 list#byte list)option.
     ~(?gs r. f = SOME(gs,r)) ==> f = NONE`,
  GEN_TAC THEN
  MP_TAC(ISPEC `f:(int16 list#byte list)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let S2N_KT_648_SPLIT = prove
 (`!c x. s2n_elp_bytes_gcc13_O2 c 648 16 = s2n_elp_bytes_gcc13_O2 x 648 16
         ==> s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 x 648 8 /\
             s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 x 656 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:num`; `648`; `16`; `0`; `8`] S2N_KT_BYTES_SUB) THEN
  MP_TAC(SPECL [`x:num`; `648`; `16`; `0`; `8`] S2N_KT_BYTES_SUB) THEN
  MP_TAC(SPECL [`c:num`; `648`; `16`; `8`; `8`] S2N_KT_BYTES_SUB) THEN
  MP_TAC(SPECL [`x:num`; `648`; `16`; `8`; `8`] S2N_KT_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KT_KSC_STEP_PROP = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (cc:int64) (g0:int16) (k:byte list) (b:bool).
     s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots cc (g0,k,b) = cc \/
     ?j. j < nc /\
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots cc (g0,k,b) =
         cp j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [DISJ2_TAC THEN
    W(fun (asl,w) ->
      let t = find_term (fun t ->
        try fst(dest_const(fst(strip_comb t))) = "s2n_key_share_first_gcc13_O2"
        with _ -> false) w in EXISTS_TAC t) THEN
    ASM_REWRITE_TAC[];
    DISJ1_TAC THEN REFL_TAC]);;

let S2N_KT_KSC_STEP_CUR = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (acc:int64) (g0:int16) (k:byte list) (b:bool).
     (acc = word 0 \/ ?j. j < nc /\ acc = cp j)
     ==> (s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots acc (g0,k,b) =
          word 0 \/
          ?j. j < nc /\
              s2n_key_share_curve_step_gcc13_O2 nc cp cid csz slots acc
               (g0,k,b) = cp j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `slots:num->int64`; `acc:int64`; `g0:int16`;
                `k:byte list`; `b:bool`] S2N_KT_KSC_STEP_PROP) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; DISJ2_TAC THEN ASM_MESON_TAC[]]);;

let S2N_KT_KSC_CUR = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (l:(int16#byte list#bool)list) (acc:int64).
     (acc = word 0 \/ ?j. j < nc /\ acc = cp j)
     ==> (s2n_key_share_curve_gcc13_O2 nc cp cid csz slots acc l = word 0 \/
          ?j. j < nc /\
              s2n_key_share_curve_gcc13_O2 nc cp cid csz slots acc l = cp j)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`acc:int64`,`acc:int64`) THEN
  SPEC_TAC (`l:(int16#byte list#bool)list`,`l:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_curve_gcc13_O2] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SPEC_TAC (`h:int16#byte list#bool`,`h:int16#byte list#bool`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC S2N_KT_KSC_STEP_CUR THEN ASM_REWRITE_TAC[]);;


let S2N_KT_CUR0_KSC = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (slots:num->int64)
    (l:(int16#byte list#bool)list) c.
     word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 =
     s2n_key_share_curve_gcc13_O2 nc cp cid csz slots (word 0) l
     ==> S2N_KT_CUR0 nc cp c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_KT_CUR0] THEN
  MP_TAC(SPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                `slots:num->int64`; `l:(int16#byte list#bool)list`;
                `word 0:int64`] S2N_KT_KSC_CUR) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The callback step: the tactics                                            *)
(* ------------------------------------------------------------------------- *)

(* find the assumption S2N_KT_SAME wl c c' whose list is not S2N_KT_WALL *)
let kt_same_assum asl =
  find (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("S2N_KT_SAME",_),wl),Var("c",_)),Var("c'",_)) ->
        (match wl with Const("S2N_KT_WALL",_) -> false | _ -> true)
    | _ -> false) (map snd asl);;

let kt_same_list asl =
  match concl (kt_same_assum asl) with
    Comb(Comb(Comb(_,wl),_),_) -> wl
  | _ -> failwith "kt_same_list";;

(* the frames for the written ranges, as assumptions *)
let S2N_KT_FRAMES_FROM_SAME_TAC : tactic = fun (asl,w) ->
  let wl = kt_same_list asl in
  (MP_TAC(SPECL [wl; `c:num`; `c':num`] S2N_KT_FRAMES) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   REWRITE_TAC[S2N_KT_DISJ; S2N_KT_LOOPW] THEN CONV_TAC(DEPTH_CONV
     NUM_RED_CONV) THEN
   REWRITE_TAC[] THEN
   DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) (asl,w);;

(* unfold the invariant of the hypotheses with the numerals evaluated *)
let kt_undisch_head name : tactic = fun (asl,w) ->
  let th = find (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = name with _ -> false)
    (map snd asl) in
  UNDISCH_TAC (concl th) (asl,w);;

let S2N_KT_UNFOLD_INV0_TAC =
  kt_undisch_head "S2N_KT_INV0" THEN
  REWRITE_TAC[S2N_KT_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[];;

let S2N_KT_NC4_TAC =
  SUBGOAL_THEN `nc <= 4` ASSUME_TAC THENL
   [kt_undisch_head "S2N_KT_HYP" THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the conjuncts that follow from the frames *)
let S2N_KT_WALL_TAC : tactic = fun (asl,w) ->
  let wl = kt_same_list asl in
  (MATCH_MP_TAC S2N_KT_WALL_STEP THEN EXISTS_TAC `c:num` THEN
   EXISTS_TAC wl THEN
   REPEAT CONJ_TAC THENL
    [ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC;
     S2N_KT_EVAL_TAC [S2N_KT_SUB; S2N_KT_INSIDE; S2N_KT_WALL;
                      S2N_KT_W; S2N_KT_WM; S2N_KT_LOOPW]]) (asl,w);;

let S2N_KT_FRAME_CLOSE_TAC =
  FIRST [S2N_KT_WALL_TAC THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC;
         ASM_SIMP_TAC[S2N_KT_KSC_SLOTS] THEN NO_TAC];;

let S2N_KT_CB_STMT_RS j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    S2N_KT_PRES pt jj /\
    S2N_KT_RS mdr d nc cp cid csz cnid kv ptf jj c m c' m'
    ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

(* unfold the relation of the callback: the SAME and the claims *)
let S2N_KT_RS_UNFOLD_TAC =
  kt_undisch_head "S2N_KT_RS" THEN
  REWRITE_TAC[S2N_KT_RS; S2N_KT_W] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

let S2N_KT_CB_RS_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_RS_UNFOLD_TAC THEN
  S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC THEN
  S2N_KT_NC4_TAC THEN REPEAT CONJ_TAC;;


let S2N_KT_CB_STMT_MS j =
  subst [mk_small_numeral j,`jj:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    ~S2N_KT_PRES pt jj /\ S2N_KT_MS jj c c' /\ m' = m
    ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

let S2N_KT_MS_UNFOLD_TAC =
  kt_undisch_head "S2N_KT_MS" THEN
  REWRITE_TAC[S2N_KT_MS; S2N_KT_WM] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

let S2N_KT_CB_MS_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN S2N_KT_MS_UNFOLD_TAC THEN
  S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC THEN
  S2N_KT_NC4_TAC THEN REPEAT CONJ_TAC;;

(* ------------------------------------------------------------------------- *)
(* The callback step: the key share callback                                 *)
(* ------------------------------------------------------------------------- *)

let kt_find_assum pred : tactic = fun (asl,w) ->
  let th = find (fun th -> pred (concl th)) (map snd asl) in ASSUME_TAC th
    (asl,w);;

let S2N_KT_J2_PRE_TAC =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0
    /\ (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/ s2n_elp_bytes_gcc13_O2 ccx
    4120 4 = 2)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [kt_undisch_head "S2N_KT_HYP" THEN REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY]
     THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(exists ks vc. s2n_get_key_shares_gcc13_O2 (d 2) = SOME(ks,[])
    /\ LENGTH vc = LENGTH ks /\ word(s2n_elp_bytes_gcc13_O2 c' 648 8):int64 =
    s2n_key_share_curve_gcc13_O2 nc cp cid csz (S2N_KT_SLOTS c) (word 0)
    (s2n_key_share_zip_gcc13_O2 ks vc)) /\ (!ks r. s2n_get_key_shares_gcc13_O2
    (d 2) = SOME(ks,r) ==> S2N_KT_KEYS nc cp cid cnid kv ptf ks c' m')` MP_TAC
    THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
     `word(s2n_elp_bytes_gcc13_O2 c 648 8):int64 = word 0
     /\ word(s2n_elp_bytes_gcc13_O2 c 656 8):int64 = word 0`))) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `ks:(int16#byte list)list`
    (X_CHOOSE_THEN `vc:bool list` STRIP_ASSUME_TAC)) ASSUME_TAC);;

(* ------------------------------------------------------------------------- *)
(* The callback step: the closers specific to a type                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_ENTRY_FACTS_TAC =
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 ccx 648 8):int64 = word 0
    /\ word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0
    /\ (s2n_elp_bytes_gcc13_O2 ccx 4120 4 = 0 \/ s2n_elp_bytes_gcc13_O2 ccx
    4120 4 = 2)` (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [kt_undisch_head "S2N_KT_HYP" THEN REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY]
     THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_KT_J4_TAC =
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
    `~(s2n_elp_bytes_gcc13_O2 c' 2128 1 = 0)`))) THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
     `~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)`))) THEN
    DISCH_THEN ACCEPT_TAC;
    DISJ2_TAC THEN ASM_REWRITE_TAC[]];;

let S2N_KT_J1_CLOSERS =
 [MATCH_MP_TAC S2N_KT_CURS_STEP THEN EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `S2N_KT_SLOTS c' k = s2n_sg_curve_slot_gcc13_O2 nc cp cid
    (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c) k` ASSUME_TAC THENL [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_KT_SLOTS c k = S2N_KT_SLOTS ccx k` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KT_CURVE_SLOT_PW THEN
    ASM_REWRITE_TAC[];
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_sg_curve_choice_gcc13_O2 nc (s2n_sg_curve_slot_gcc13_O2 nc
    cp cid (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS c)) =
    s2n_sg_curve_choice_gcc13_O2 nc (s2n_sg_curve_slot_gcc13_O2 nc cp cid
    (S2N_KT_GROUPS (d 1)) (S2N_KT_SLOTS ccx))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_CHOICE_SLOTS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `exists gs r.
    s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)`))) THEN
  ASM_REWRITE_TAC[];
  DISCH_TAC THEN
  SUBGOAL_THEN `~(exists gs r. s2n_get_supported_groups_gcc13_O2 (d 1) =
    SOME(gs,r))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(S2N_KT_PRES pt 1 /\ (exists gs r.
     s2n_get_supported_groups_gcc13_O2 (d 1) = SOME(gs,r)))` THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_KT_NOT_SOME) THEN
  ASM_SIMP_TAC[]];;

let S2N_KT_J2_CLOSERS =
   [MATCH_MP_TAC S2N_KT_CUR0_KSC THEN
    MAP_EVERY EXISTS_TAC [`cid:num->int16`; `csz:num->byte`; `S2N_KT_SLOTS c`;
      `s2n_key_share_zip_gcc13_O2 ks vc`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN EXISTS_TAC `ks:(int16#byte list)list` THEN EXISTS_TAC
      `vc:bool list` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[S2N_KT_KSC_SLOTS];
    FIRST_ASSUM ACCEPT_TAC;
    kt_find_assum (fun t -> is_disj t && free_in `c':num` t) THEN
    FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `c':num` (concl th)
      then DISJ_CASES_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `ccx:num` (concl
        th) && free_in `4120` (concl th) && not(free_in `c:num` (concl th) &&
        free_in `val` (concl th)) then DISJ_CASES_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME
      `~(s2n_elp_bytes_gcc13_O2 c 4120 4 = 1)`))) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `33 < val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\ bit 4
      (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)` ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC
         NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `33 <
      val(word(s2n_elp_bytes_gcc13_O2 c 163 1):byte) /\ bit 4
      (word(s2n_elp_bytes_gcc13_O2 c 2028 4):int32)`))) THEN
    ASM_REWRITE_TAC[]];;

let S2N_KT_J2_TAC = S2N_KT_J2_PRE_TAC THENL S2N_KT_J2_CLOSERS;;

let S2N_KT_CB_RS_PROVE j extra =
  prove(S2N_KT_CB_STMT_RS j,
        S2N_KT_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN extra);;

(* ------------------------------------------------------------------------- *)
(* The callback step: the missing and the impossible types                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_TABLE_NOED = prove
 (`!d pt. S2N_KT_TABLE d pt ==> ~S2N_KT_PRES pt 17`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_TABLE; S2N_KT_PRES; S2N_KT_IANA] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_KT_TABLE_PRES0 = prove
 (`!d pt. S2N_KT_TABLE d pt ==> S2N_KT_PRES pt 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_TABLE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_TABLE_EMPTY = prove
 (`!d pt j. S2N_KT_TABLE d pt /\ j < 20 /\ ~S2N_KT_PRES pt j ==> d j = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_TABLE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]);;

let S2N_KT_HYP_TABLE = prove
 (`!n iana resp minv d pt ccx nc cp cid.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid ==> S2N_KT_TABLE d pt`,
  REWRITE_TAC[S2N_KT_HYP] THEN MESON_TAC[]);;

(* the contradictory and the trivial cases *)

let S2N_KT_CB_RS_17 = prove
 (S2N_KT_CB_STMT_RS 17,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`]
    S2N_KT_TABLE_NOED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_CB_RS_BAD j =
  prove
   (S2N_KT_CB_STMT_RS j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    kt_undisch_head "S2N_KT_RS" THEN
    REWRITE_TAC[S2N_KT_RS] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    REWRITE_TAC[]);;

let S2N_KT_CB_MS_0 = prove
 (S2N_KT_CB_STMT_MS 0,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num->byte list`; `pt:num`] S2N_KT_TABLE_PRES0) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`; `ccx:num`; `nc:num`;
                          `cp:num->int64`; `cid:num->int16`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_KT_CB_MS_1 = prove
 (S2N_KT_CB_STMT_MS 1,
  S2N_KT_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  SUBGOAL_THEN `(d:num->byte list) 1 = []` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num->byte list`; `pt:num`; `1`] S2N_KT_TABLE_EMPTY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_HYP_TABLE THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                              `minv:num->int16`; `ccx:num`; `nc:num`;
                              `cp:num->int64`; `cid:num->int16`] THEN
        ASM_REWRITE_TAC[];
        CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[S2N_KT_GROUPS_NIL] THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2; MEM]
    THEN
  ASM_SIMP_TAC[]);;

let S2N_KT_CB_MS_2 = prove
 (S2N_KT_CB_STMT_MS 2,
  S2N_KT_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KT_ENTRY_FACTS_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 648 8 = s2n_elp_bytes_gcc13_O2 ccx 648
    8 /\ s2n_elp_bytes_gcc13_O2 c 656 8 = s2n_elp_bytes_gcc13_O2 ccx 656 8`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_648_SPLIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_CB_MS_17 = prove
 (S2N_KT_CB_STMT_MS 17,
  S2N_KT_CB_MS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
  S2N_KT_ENTRY_FACTS_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) && free_in `ccx:num` (concl th)
    && free_in `4120` (concl th) && not(free_in `c:num` (concl th) && free_in
    `val` (concl th)) then DISJ_CASES_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The callback step for each type                                           *)
(* ------------------------------------------------------------------------- *)

let kt_cb_rs_tac j =
  if j = 1 then S2N_KT_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THENL
    S2N_KT_J1_CLOSERS
  else if j = 2 then S2N_KT_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KT_J2_PRE_TAC THENL S2N_KT_J2_CLOSERS
  else if j = 4 then S2N_KT_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC THEN
    S2N_KT_J4_TAC
  else S2N_KT_CB_RS_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC;;

let kt_cb_rs = Array.init 20 (fun j ->
  if j = 17 then S2N_KT_CB_RS_17
  else if j = 15 || j = 19 then S2N_KT_CB_RS_BAD j
  else prove (S2N_KT_CB_STMT_RS j, kt_cb_rs_tac j));;

let kt_cb_ms = Array.init 20 (fun j ->
  if j = 0 then S2N_KT_CB_MS_0
  else if j = 1 then S2N_KT_CB_MS_1
  else if j = 2 then S2N_KT_CB_MS_2
  else if j = 17 then S2N_KT_CB_MS_17
  else prove
        (S2N_KT_CB_STMT_MS j, S2N_KT_CB_MS_TAC THEN TRY
          S2N_KT_FRAME_CLOSE_TAC));;

(* the statement of the step for the outcome relation, for the type j *)

let S2N_KT_CB_STMT_OUT j =
  subst [mk_small_numeral j,`jj:num`]
 `!(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt n
   (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m' c'.
    S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
    S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt jj m c /\
    S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt jj c m c' m'
    ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC jj) m' c'`;;

let kt_cb_out j =
  let pres = subst [mk_small_numeral j,`jj:num`] `S2N_KT_PRES pt jj` in
  prove
   (S2N_KT_CB_STMT_OUT j,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC pres THENL
     [kt_undisch_head "S2N_KT_OUT" THEN REWRITE_TAC[S2N_KT_OUT] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`;
                    `d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kt_cb_rs.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      kt_undisch_head "S2N_KT_OUT" THEN REWRITE_TAC[S2N_KT_OUT] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
                    `cp:num->int64`; `cid:num->int16`; `csz:num->byte`;
                    `cnid:num->int32`; `kv:num->int64->kex_obj option`;
                    `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                    `m:num`; `c:num`; `m':num`; `c':num`] kt_cb_ms.(j)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let kt_cb_outs = Array.init 20 kt_cb_out;;

(* ------------------------------------------------------------------------- *)
(* The callback step for all types                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_CB_ALL = prove
 (`!j. j < 20
       ==> !(mdr:num->int64->num->(byte)list->bool) (d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            pt n (iana:num->int16) (resp:num->byte) (minv:num->int16) m c m'
              c'.
            S2N_KT_HYP n iana resp minv d pt ccx nc cp cid /\
            S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt j m c /\
            S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt j c m c' m'
            ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt (SUC j) m' c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kt_cb_outs));;

(* ------------------------------------------------------------------------- *)
(* The writes of the loop keep the invariant                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LOOP_STMT i =
  subst [mk_small_numeral i,`ii:num`]
 `!(d:num->byte list) ccx nc
   (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
   (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list) pt m c c'.
    nc <= 4 /\ S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt ii m c /\
    S2N_KT_SAME S2N_KT_LOOPW c c'
    ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt ii m c'`;;

let kt_loop i = prove
  (S2N_KT_LOOP_STMT i,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   S2N_KT_FRAMES_FROM_SAME_TAC THEN S2N_KT_UNFOLD_INV0_TAC THEN
   REPEAT CONJ_TAC THEN TRY S2N_KT_FRAME_CLOSE_TAC);;

let kt_loops = Array.init 21 kt_loop;;

(* ------------------------------------------------------------------------- *)
(* The bitmap of the requests received                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_BM_BIT = prove
 (`!b e m. m < 24
           ==> (ODD(((s2n_extension_send_mark_gcc13_O2 b e) MOD 2 EXP 24) DIV
                    2 EXP m) <=> ODD(b DIV 2 EXP m) \/ m = e)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_KT_BITS24; S2N_KT_MARK_BIT]);;

let S2N_KT_BM_STEP = prove
 (`!pt j c c1. j < 20 /\ S2N_KT_BM pt j c /\
     s2n_elp_bytes_gcc13_O2 c1 83 3 =
     (if S2N_KT_PRES pt j /\ ~(j = 14)
      then (s2n_extension_send_mark_gcc13_O2
             (s2n_elp_bytes_gcc13_O2 c 83 3)
             (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
      else s2n_elp_bytes_gcc13_O2 c 83 3)
     ==> S2N_KT_BM pt (SUC j) c1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[S2N_KT_BM] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ODD(s2n_elp_bytes_gcc13_O2 c 83 3 DIV
        2 EXP s2n_extension_id_gcc13_O2 (S2N_KT_IANA k)) <=>
    k < j /\ S2N_KT_PRES pt k` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_BM pt j c` THEN REWRITE_TAC[S2N_KT_BM] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 (S2N_KT_IANA k) < 24` ASSUME_TAC
    THENL
   [MP_TAC(SPEC `k:num` S2N_KT_ID_LT) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s2n_extension_id_gcc13_O2 (S2N_KT_IANA k) =
     s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) <=> k = j` ASSUME_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `k:num` S2N_KT_ID_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `S2N_KT_PRES pt j /\ ~(j = 14)` THENL
   [UNDISCH_TAC `s2n_elp_bytes_gcc13_O2 c1 83 3 =
     (if S2N_KT_PRES pt j /\ ~(j = 14)
      then (s2n_extension_send_mark_gcc13_O2
             (s2n_elp_bytes_gcc13_O2 c 83 3)
             (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
      else s2n_elp_bytes_gcc13_O2 c 83 3)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[S2N_KT_BM_BIT] THEN
    ASM_CASES_TAC `k:num = j` THENL
     [ASM_REWRITE_TAC[LT_REFL; LT] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[LT] THEN ASM_MESON_TAC[]];
    UNDISCH_TAC `s2n_elp_bytes_gcc13_O2 c1 83 3 =
     (if S2N_KT_PRES pt j /\ ~(j = 14)
      then (s2n_extension_send_mark_gcc13_O2
             (s2n_elp_bytes_gcc13_O2 c 83 3)
             (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j))) MOD 2 EXP 24
      else s2n_elp_bytes_gcc13_O2 c 83 3)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `k:num = j` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One step of the loop                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_LOOP_ALL = prove
 (`!i. i < 21
       ==> !(d:num->byte list) ccx nc
            (cp:num->int64) (cid:num->int16) (csz:num->byte) (cnid:num->int32)
            (kv:num->int64->kex_obj option) (ptf:num->byte list->byte list)
            pt m c c'.
            nc <= 4 /\ S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c /\
            S2N_KT_SAME S2N_KT_LOOPW c c'
            ==> S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt i m c'`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  MAP_FIRST ACCEPT_TAC (Array.to_list kt_loops));;

let S2N_KT_OUT_MDR = prove
 (`!(mdr:num->int64->num->(byte)list->bool) d nc cp cid csz cnid kv ptf pt j
    c m c' m'.
     S2N_KT_OUT mdr d nc cp cid csz cnid kv ptf pt j c m c' m'
     ==> mdr m' = mdr m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_OUT] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[S2N_KT_RS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_KT_HYP_NC4 = prove
 (`!n iana resp minv d pt ccx nc cp cid.
     S2N_KT_HYP n iana resp minv d pt ccx nc cp cid ==> nc <= 4`,
  REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY] THEN MESON_TAC[]);;

let S2N_KT_INV_163 = prove
 (`!d ccx nc cp cid csz cnid kv ptf pt j m c.
     S2N_KT_INV0 d ccx nc cp cid csz cnid kv ptf pt j m c
     ==> (1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34)`,
  REWRITE_TAC[S2N_KT_INV0] THEN MESON_TAC[]);;

let S2N_KT_STEP = prove
 (S2N_KT_STEP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV d ccx nc cp cid csz cnid kv ptf pt j m c` THEN
  REWRITE_TAC[S2N_KT_INV] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `j:num`; `m:num`; `c:num`; `m':num`; `c1:num`] S2N_KT_DECOMP)
                  THEN
  SUBGOAL_THEN `1 <= j ==> s2n_elp_bytes_gcc13_O2 c 163 1 = 34` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_KT_INV_163 th)) THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(mdr:num->int64->num->(byte)list->bool) (m':num) = mdr (m:num)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_OUT_MDR THEN
    MAP_EVERY EXISTS_TAC [`d:num->byte list`; `nc:num`; `cp:num->int64`;
      `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
      `pt:num`; `j:num`; `c:num`; `c':num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* INV0 *)
    MP_TAC(SPEC `SUC j` S2N_KT_LOOP_ALL) THEN ANTS_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:num->byte list`; `ccx:num`; `nc:num`;
      `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
      `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
      `pt:num`; `m':num`; `c':num`; `c1:num`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KT_HYP_NC4 THEN
        MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                              `minv:num->int16`; `d:num->byte list`;
                              `pt:num`; `ccx:num`; `cp:num->int64`;
                              `cid:num->int16`] THEN ASM_REWRITE_TAC[];
        MP_TAC(SPEC `j:num` S2N_KT_CB_ALL) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`mdr:num->int64->num->(byte)list->bool`;
          `d:num->byte list`; `ccx:num`; `nc:num`; `cp:num->int64`;
          `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
          `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
          `pt:num`; `n:num`; `iana:num->int16`; `resp:num->byte`;
          `minv:num->int16`; `m:num`; `c:num`; `m':num`; `c':num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    (* BM *)
    MATCH_MP_TAC S2N_KT_BM_STEP THEN EXISTS_TAC `c:num` THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The initial state, the reachable states                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INIT = prove
 (S2N_KT_INIT_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx nc cp cid` THEN
  REWRITE_TAC[S2N_KT_HYP; S2N_KT_ENTRY] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[S2N_KT_INV; S2N_KT_INV0; S2N_KT_BM; S2N_KT_SAME_REFL] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_KEYS] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         DISCH_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[DIV_0; ODD; LT] THEN NO_TAC]);;


let S2N_KT_REACH = prove
 (S2N_KT_REACH_STMT,
  REPEAT GEN_TAC THEN
  SPEC_TAC (`c':num`,`c':num`) THEN SPEC_TAC (`m':num`,`m':num`) THEN
  SPEC_TAC (`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_KT_INIT THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `iana:num->int16`; `resp:num->byte`;
                          `minv:num->int16`] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `s2n_elg_reach_gcc13_O2 T iana resp minv S2N_KT_WO S2N_KT_WL
      S2N_KT_MW S2N_KT_MB (S2N_KT_RS mdr d nc cp cid csz cnid kv ptf) pt ccx
      m0 (SUC i) m' c'` THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))
      THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                  `ccx:num`; `nc:num`; `cp:num->int64`; `cid:num->int16`;
                  `csz:num->byte`; `cnid:num->int32`;
                  `kv:num->int64->kex_obj option`;
                  `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                  `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                  `i:num`; `m:num`; `c:num`; `m':num`; `c':num`]
                 S2N_KT_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a list of bytes                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_VAL_BYTE = prove
 (`!h:byte. val h < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_KT_BYTE_CONS_MOD = prove
 (`!(h:byte) x. (val h + 256 * x) MOD 256 = val h /\
                (val h + 256 * x) DIV 256 = x`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `h:byte` S2N_KT_VAL_BYTE) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT];
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; ARITH_EQ; DIV_LT; ADD_CLAUSES]]);;

let S2N_KT_EL_BYTELIST = prove
 (`!(l:byte list) i. i < LENGTH l
      ==> EL i l = word((num_of_bytelist l DIV 2 EXP (8 * i)) MOD 256)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LT];
    INDUCT_TAC THENL
     [REWRITE_TAC[EL; HD; num_of_bytelist; MULT_CLAUSES; EXP; DIV_1] THEN
      DISCH_TAC THEN REWRITE_TAC[S2N_KT_BYTE_CONS_MOD; WORD_VAL];
      REWRITE_TAC[EL; TL; LENGTH; LT_SUC] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[num_of_bytelist; ARITH_RULE `8 * SUC i = 8 * i + 8`;
                  EXP_ADD] THEN
      REWRITE_TAC[SPECL [`2 EXP (8 * i)`; `2 EXP 8`] MULT_SYM] THEN
      REWRITE_TAC[GSYM DIV_DIV] THEN
      CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
      REWRITE_TAC[S2N_KT_BYTE_CONS_MOD]]]);;

(* ------------------------------------------------------------------------- *)
(* Helper lemmas of the K/T lemma                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_KEEPS_FROM_WALL = prove
 (`!a b. S2N_KT_SAME S2N_KT_WALL a b
         ==> s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST a b`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; S2N_CHV2_KEEPS_LIST; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN EXISTS_TAC `S2N_KT_WALL` THEN
  ASM_REWRITE_TAC[] THEN
  S2N_KT_EVAL_TAC [S2N_KT_DISJ; S2N_KT_WALL]);;

let S2N_KT_SN_NUL = prove
 (`!c (sn:byte list).
     LENGTH sn = 256 /\ num_of_bytelist sn = s2n_elp_bytes_gcc13_O2 c 2128 256
       /\
     s2n_elp_bytes_gcc13_O2 c 2383 1 = 0
     ==> ?i. i < 256 /\ EL i sn = word 0`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `255` THEN CONJ_TAC THENL
   [ARITH_TAC;
    MP_TAC(SPECL [`sn:byte list`; `255`] S2N_KT_EL_BYTELIST) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:num`; `2128`; `256`; `255`; `1`] S2N_KT_BYTES_SUB) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ALL_TAC]);;


let S2N_KT_CURS_ELEM = prove
 (`!nc (cp:num->int64) (cid:num->int16) gs c k.
     S2N_KT_CURS nc cp cid gs c /\ k < 4
     ==> word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8):int64 = word 0 \/
         ?i. i < nc /\ word(s2n_elp_bytes_gcc13_O2 c (616 + 8 * k) 8) = cp i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_KT_CURS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The K/T lemma and the closure facts                                       *)
(* ------------------------------------------------------------------------- *)

let kt_slot_tac k =
  MP_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (SPECL [`val(ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
            `S2N_KT_GROUPS (d 1)`; `ccp:num`; mk_small_numeral k]
      S2N_KT_CURS_ELEM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_KT_PURE = prove
 (S2N_KT_PURE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:num = 20` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx (val(ecnt:byte)) ecv
     eids` THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`;
                `eids:num->int16`; `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `n:num`; `m:num`; `m':num`; `ccp:num`] S2N_KT_REACH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV] THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV0 d ccx (val(ecnt:byte)) ecv eids csz cnid kv ptf pt n
    m' ccp` THEN
  ASM_REWRITE_TAC[S2N_KT_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_KT_KEEPS_FROM_WALL THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `S2N_KT_WORD ccp = S2N_KT_WORD ccx` THEN
    REWRITE_TAC[S2N_KT_WORD] THEN DISCH_THEN ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH (a_ss:int16
       list)`) THEN
      MP_TAC(ASSUME `s2n_elp_bytes_gcc13_O2 ccp 1412 1 <= 128`) THEN ARITH_TAC;
      MATCH_MP_TAC S2N_KT_SN_NUL THEN EXISTS_TAC `ccp:num` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `word(s2n_elp_bytes_gcc13_O2 ccp 163 1):byte = av0` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)) THEN
      REPEAT CONJ_TAC THENL
       [kt_slot_tac 0; kt_slot_tac 1; kt_slot_tac 2; kt_slot_tac 3;
        UNDISCH_TAC `S2N_KT_CUR0 (val(ecnt:byte)) ecv ccp` THEN
        REWRITE_TAC[S2N_KT_CUR0] THEN ASM_REWRITE_TAC[]]]]);;


let S2N_KT_CLOSURE = prove
 (S2N_KT_CLOSURE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:num = 20 /\ (!k. k < 20 ==> (iana:num->int16) k = S2N_KT_IANA
    k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_HYP n iana resp minv d pt ccx (val(ecnt:byte)) ecv
     eids` THEN
    REWRITE_TAC[S2N_KT_HYP; S2N_KT_STATIC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`mdr:num->int64->num->(byte)list->bool`; `d:num->byte list`;
                `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`;
                `eids:num->int16`; `csz:num->byte`; `cnid:num->int32`;
                `kv:num->int64->kex_obj option`;
                `ptf:num->byte list->byte list`; `pt:num`; `n:num`;
                `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
                `n:num`; `m:num`; `m':num`; `ccp:num`] S2N_KT_REACH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KT_INV] THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_KT_INV0 d ccx (val(ecnt:byte)) ecv eids csz cnid kv ptf pt n
    m' ccp` THEN
  ASM_REWRITE_TAC[S2N_KT_INV0] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  UNDISCH_TAC `S2N_KT_BM pt n ccp` THEN ASM_REWRITE_TAC[S2N_KT_BM] THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         X_GEN_TAC `j:num` THEN STRIP_TAC THEN
         FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
         SUBGOAL_THEN `(iana:num->int16) j = S2N_KT_IANA j` MP_TAC THENL
          [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
         DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;
