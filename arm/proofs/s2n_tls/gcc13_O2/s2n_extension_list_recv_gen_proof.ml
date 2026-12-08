(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_list_recv_gen_spec.ml, as the       *)
(* proof of s2n_extension_list_recv_proof.ml proves that of the narrow       *)
(* contract (whose lemmas are copied here with the prefix S2N_ELRG_). The    *)
(* function is simulated around its calls: memset through the PLT,           *)
(* s2n_extension_list_parse (its theorem, or for decoded extensions the      *)
(* corollary S2N_ELRG_PARSE_OK without its quantifier over the results) and  *)
(* s2n_extension_list_process, by the corollary S2N_ELRG_PROCESS of the      *)
(* theorem of s2n_extension_list_process_gen_spec.ml for a table that is     *)
(* disjoint from the connection, which states the processing in terms of     *)
(* the extensions es. The call goes through the allocator with the tactics   *)
(* of utils/alloc_call.ml (copied in s2n_extension_recv_gen_helpers.ml).     *)
(*                                                                           *)
(* The corollary rests on S2N_ELRG_STEP and S2N_ELRG_ERR: for a table whose  *)
(* entries of the supported types are processed for the types pre (none      *)
(* here), and have data and their type for the types of es, the relations of *)
(* the call of s2n_extension_process for the type i in the table after i     *)
(* calls (s2n_elg_step_gcc13_O2) are those of                                *)
(* s2n_extension_list_recv_gen_spec.ml (s2n_elrg_step_gcc13_O2), so that     *)
(* the states that the first i calls can leave are the same                  *)
(* (S2N_ELRG_REACH). S2N_ELRG_FIELDS gives the entries of the table that     *)
(* s2n_extension_list_parse makes from its statement: for a received type    *)
(* the data pointer into the bytes of the stuffer, the size and the type of  *)
(* the extension (S2N_ELRG_DECODE locates the data of the extension in the   *)
(* bytes), and zeros otherwise.                                              *)
(*                                                                           *)
(* The constant data that s2n_extension_list_process reads (the entry of the *)
(* list, the table of the ids and the types) are carried over the calls as   *)
(* the predicate s2n_elrg_cdata_gcc13_O2 of the state, which the frame of    *)
(* the function preserves (S2N_ELRG_CDATA_PRESERVED), as in                  *)
(* s2n_extension_list_process_gen_proof.ml. For a NULL stuffer,              *)
(* s2n_extension_list_parse may change the bytes at 24 and 36 (its frame),   *)
(* which the statement assumes disjoint from the image.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ELRG_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_list_recv"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory (as in                                     *)
(* s2n_extension_list_process_proof.ml): the reads of parts of a region and  *)
(* the bytes of s2n_elp_put_gcc13_O2, the ids of the supported types, and    *)
(* the fields of the entries of the table after the first i calls.           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_ELRG_READ_WORDS = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_ELRG_BYTES_MOD = prove
 (`!z p m q. p + m <= q
             ==> s2n_elp_bytes_gcc13_O2 (z MOD 2 EXP (8 * q)) p m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `8 * q = 8 * p + 8 * (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_ELRG_BYTES_DIV = prove
 (`!z p m q. q <= p
             ==> s2n_elp_bytes_gcc13_O2 (z DIV 2 EXP (8 * q)) (p - q) m =
                 s2n_elp_bytes_gcc13_O2 z p m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_DIV] THEN
  REWRITE_TAC[GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_ELRG_PUT_PARTS = prove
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

let S2N_ELRG_BYTES_PUT = prove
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
  REWRITE_TAC[S2N_ELRG_PUT_PARTS] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELRG_BYTES_MOD th)]) THEN
    REWRITE_TAC[S2N_ELRG_PUT_PARTS];
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP S2N_ELRG_BYTES_DIV th)]) THEN
    REWRITE_TAC[S2N_ELRG_PUT_PARTS]]);;

let S2N_ELRG_INDEX = prove
 (`!(t:int16) l.
     (s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l) /\
     (MEM t l ==> EL (s2n_extension_index_gcc13_O2 t l) l = t) /\
     (~MEM t l ==> s2n_extension_index_gcc13_O2 t l = LENGTH l) /\
     (!k. PAIRWISE (\x y. ~(x = y)) l /\ k < LENGTH l /\ EL k l = t
          ==> s2n_extension_index_gcc13_O2 t l = k)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; CONJUNCT1 LT] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `t:int16 = h` THEN ASM_REWRITE_TAC[LT_0; EL; HD; LT_SUC] THEN
  REWRITE_TAC[TL; SUC_INJ] THEN ASM_REWRITE_TAC[] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; PAIRWISE; LT_SUC; NOT_SUC] THEN
  ASM_MESON_TAC[ALL_MEM; MEM_EL]);;

let S2N_ELRG_SUPPORTED_DISTINCT = prove
 (`PAIRWISE (\x y. ~(x = y)) s2n_supported_extensions_gcc13_O2`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; PAIRWISE; ALL] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_ELRG_LENGTH_SUPPORTED = prove
 (`LENGTH s2n_supported_extensions_gcc13_O2 = 21`,
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let S2N_ELRG_ID = prove
 (`(!t. s2n_extension_id_gcc13_O2 t < 21 <=>
        MEM t s2n_supported_extensions_gcc13_O2) /\
   (!t. s2n_extension_id_gcc13_O2 t <= 21) /\
   (!t. MEM t s2n_supported_extensions_gcc13_O2
        ==> EL (s2n_extension_id_gcc13_O2 t)
               s2n_supported_extensions_gcc13_O2 = t) /\
   (!t. ~MEM t s2n_supported_extensions_gcc13_O2
        ==> s2n_extension_id_gcc13_O2 t = 21) /\
   (!k t. k < 21 /\ EL k s2n_supported_extensions_gcc13_O2 = t
          ==> s2n_extension_id_gcc13_O2 t = k) /\
   (!t t'. MEM t s2n_supported_extensions_gcc13_O2
           ==> (s2n_extension_id_gcc13_O2 t' = s2n_extension_id_gcc13_O2 t <=>
                t' = t))`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(GEN `t:int16` (SPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_ELRG_INDEX)) THEN
  REWRITE_TAC[S2N_ELRG_LENGTH_SUPPORTED; S2N_ELRG_SUPPORTED_DISTINCT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!t. s2n_extension_index_gcc13_O2 t
                     s2n_supported_extensions_gcc13_O2 <= 21`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `MEM (t:int16) s2n_supported_extensions_gcc13_O2` THEN
    ASM_MESON_TAC[LT_IMP_LE; LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_TAC) THEN TRY(EQ_TAC) THEN ASM_MESON_TAC[LT_REFL]);;

let S2N_ELRG_BIT0_OR1 = prove
 (`!x:byte. bit 0 (word_or x (word 1))`,
  REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_ELRG_MARK_FIELDS = prove
 (`!t e e'.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     s2n_elp_pdata_gcc13_O2 t e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     s2n_elp_ptype_gcc13_O2 t e /\
     s2n_elp_pproc_gcc13_O2 (s2n_elp_mark_gcc13_O2 t e') e =
     (if e = e' then word_or (s2n_elp_pproc_gcc13_O2 t e) (word 1)
      else s2n_elp_pproc_gcc13_O2 t e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_mark_gcc13_O2] THEN
  ABBREV_TAC
   `v = val(word_or (s2n_elp_pproc_gcc13_O2 t e') (word 1):byte)` THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_ptype_gcc13_O2] THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN AP_TERM_TAC THEN
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `e <= e' \/ e' < e:num`) THEN AP_TERM_TAC THEN
    FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN
           ASM_ARITH_TAC;
           MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN
           ASM_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [s2n_elp_pproc_gcc13_O2] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_ELRG_BYTES_PUT)] THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[ARITH_RULE `8 * 1 = 8`] THEN
    SIMP_TAC[MOD_LT; REWRITE_RULE[DIMINDEX_8] (ISPEC `x:byte` VAL_BOUND);
             WORD_VAL];
    REWRITE_TAC[s2n_elp_pproc_gcc13_O2] THEN AP_TERM_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `e < e' \/ e' < e \/ e = e':num`) THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
     [MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELRG_BYTES_PUT)) THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]]]);;

let S2N_ELRG_TABLE_FIELDS = prove
 (`!iana pt i e.
     s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_pdata_gcc13_O2 pt e /\
     s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e =
     s2n_elp_ptype_gcc13_O2 pt e /\
     (bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i) e) <=>
      bit 0 (s2n_elp_pproc_gcc13_O2 pt e) \/
      (?j. j < i /\ s2n_extension_id_gcc13_O2 (iana j) = e))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_elp_table_gcc13_O2; S2N_ELRG_MARK_FIELDS; CONJUNCT1 LT]
  THEN X_GEN_TAC `e:num` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[S2N_ELRG_BIT0_OR1] THENL
   [MESON_TAC[LT]; ASM_MESON_TAC[LT]]);;

(* ------------------------------------------------------------------------- *)
(* The decoded extensions: lists (as in s2n_extension_list_parse_proof.ml),  *)
(* the data of the extension j at 2 + 4 bytes after the encodings of those   *)
(* before it in the bytes l, the distinct supported types, and the data of   *)
(* a type (s2n_elr_data_gcc13_O2).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_TLS_LIST_APPEND = prove
 (`!(e:A->byte list) xs ys.
     tls_list e (APPEND xs ys) = APPEND (tls_list e xs) (tls_list e ys)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]);;

let S2N_ELRG_SUB_LIST_SNOC = prove
 (`!(l:A list) i.
     i < LENGTH l ==> SUB_LIST(0,i + 1) l = APPEND (SUB_LIST(0,i) l) [EL i l]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_SPLIT; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_1]);;

let S2N_ELRG_TLS_LIST_EL = prove
 (`!es j.
     j < LENGTH es
     ==> tls_list tls_extension es =
         APPEND (tls_list tls_extension (SUB_LIST(0,j) es))
          (APPEND (tls_extension (EL j es))
            (tls_list tls_extension
              (SUB_LIST(j + 1,LENGTH es - (j + 1)) es)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`es:tls_exts`; `j + 1`] SUB_LIST_TOPSPLIT)] THEN
  ASM_SIMP_TAC[S2N_ELRG_SUB_LIST_SNOC] THEN
  REWRITE_TAC[S2N_ELRG_TLS_LIST_APPEND; TLS_LIST_CLAUSES;
              APPEND_NIL; GSYM APPEND_ASSOC]);;

let S2N_ELRG_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_ELRG_SUB_LIST_MID = prove
 (`!(p:A list) x q k m.
     LENGTH p = k /\ LENGTH x = m
     ==> SUB_LIST(k,m) (APPEND p (APPEND x q)) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A list`; `APPEND x (q:A list)`; `0`; `m:num`]
    S2N_ELRG_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUB_LIST_LENGTH]);;

let S2N_ELRG_EXTENSION = prove
 (`!e. tls_extension e =
       APPEND (tls_u16 (FST e))
        (APPEND (tls_uint 2 (LENGTH(SND e))) (SND e))`,
  REWRITE_TAC[FORALL_PAIR_THM; tls_extension; tls_vector]);;

let S2N_ELRG_DECODE = prove
 (`!l es r.
     s2n_get_extension_list_gcc13_O2 l = SOME(es,r)
     ==> s2n_extensions_distinct_gcc13_O2 es /\
         (LENGTH l < 2 ==> es = []) /\
         (!j. j < LENGTH es
              ==> 2 + LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4 +
                  LENGTH(SND(EL j es)) <= LENGTH l /\
                  SUB_LIST(2 + LENGTH(tls_list tls_extension
                                       (SUB_LIST(0,j) es)) + 4,
                           LENGTH(SND(EL j es))) l =
                  SND(EL j es))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_get_extension_list_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      rand(concl th) = `es:tls_exts`)) THEN
    REWRITE_TAC[LENGTH; CONJUNCT1 LT; s2n_extensions_distinct_gcc13_O2;
                MAP; FILTER; PAIRWISE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TLS_BIND_EQ_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:tls_exts` (X_CHOOSE_THEN `r0:byte list`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`0`; `l:byte list`; `es:tls_exts`; `r:byte list`]
   (REWRITE_RULE[tls_decodes]
     (MATCH_MP TLS_DECODES_GET_EXTENSIONS
       (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[tls_extensions; tls_vector] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
   (BINOP_CONV o ONCE_DEPTH_CONV o RAND_CONV o RAND_CONV)
   [MATCH_MP S2N_ELRG_TLS_LIST_EL th]) THEN
  REWRITE_TAC[S2N_ELRG_EXTENSION; GSYM APPEND_ASSOC] THEN
  ABBREV_TAC `P = tls_list tls_extension (SUB_LIST(0,j) es)` THEN
  ABBREV_TAC `U = tls_uint 2 (LENGTH(tls_list tls_extension es))` THEN
  ABBREV_TAC `T2 = tls_u16 (FST(EL j es:tls_ext))` THEN
  ABBREV_TAC `L2 = tls_uint 2 (LENGTH(SND(EL j es:tls_ext)))` THEN
  ABBREV_TAC `d = SND(EL j es:tls_ext)` THEN
  ABBREV_TAC `Q = tls_list tls_extension
    (SUB_LIST(j + 1,LENGTH es - (j + 1)) es)` THEN
  SUBGOAL_THEN `LENGTH(U:byte list) = 2 /\ LENGTH(T2:byte list) = 2 /\
                LENGTH(L2:byte list) = 2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "T2"; "L2"] THEN
    REWRITE_TAC[LENGTH_TLS_UINT; LENGTH_TLS_U16];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `APPEND (U:byte list) (APPEND P (APPEND T2 (APPEND L2 (APPEND d
      (APPEND Q r))))) =
    APPEND (APPEND U (APPEND P (APPEND T2 L2))) (APPEND d (APPEND Q r))`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM APPEND_ASSOC]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC S2N_ELRG_SUB_LIST_MID THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC]);;

let S2N_ELRG_DISTINCT_EL = prove
 (`!es j k.
     s2n_extensions_distinct_gcc13_O2 es /\ k < j /\ j < LENGTH es /\
     MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
     ==> ~(FST(EL k es) = FST(EL j es))`,
  REWRITE_TAC[s2n_extensions_distinct_gcc13_O2] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC; MAP; FILTER] THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[PAIRWISE; GSYM ALL_MEM] THEN
      STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `FST(EL j (t:tls_exts))` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[MEM_FILTER; MEM_MAP] THEN
      EXISTS_TAC `EL j (t:tls_exts)` THEN ASM_SIMP_TAC[MEM_EL];
      ASM_MESON_TAC[]];
    COND_CASES_TAC THEN REWRITE_TAC[PAIRWISE] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `k:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_ELRG_DATA_NONE = prove
 (`!t es. ~MEM t (MAP FST es) ==> s2n_elr_data_gcc13_O2 t es = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_elr_data_gcc13_O2; MAP; MEM] THEN
  ASM_MESON_TAC[]);;

let S2N_ELRG_DATA_EL = prove
 (`!es j. j < LENGTH es /\ (!k. k < j ==> ~(FST(EL k es) = FST(EL j es)))
          ==> s2n_elr_data_gcc13_O2 (FST(EL j es)) es = SND(EL j es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; s2n_elr_data_gcc13_O2; LT_SUC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LT_0; EL; HD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
  ASM_REWRITE_TAC[LT_SUC; EL; TL]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the table that s2n_extension_list_parse makes, from its    *)
(* statement.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_PT_FIELDS = prove
 (`!(list:int64) pt s e.
     read (memory :> bytes(list,704)) s = pt /\ e < 21
     ==> s2n_elp_pdata_gcc13_O2 pt e =
         read (memory :> bytes64(word_add list (word(32 * e)))) s /\
         s2n_elp_psize_gcc13_O2 pt e =
         read (memory :> bytes32
                (word_add (word_add list (word(32 * e))) (word 8))) s /\
         s2n_elp_ptype_gcc13_O2 pt e =
         read (memory :> bytes16
                (word_add (word_add list (word(32 * e))) (word 24))) s /\
         s2n_elp_pproc_gcc13_O2 pt e =
         read (memory :> bytes8
                (word_add (word_add list (word(32 * e))) (word 28))) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_psize_gcc13_O2;
              s2n_elp_ptype_gcc13_O2; s2n_elp_pproc_gcc13_O2;
              S2N_ELRG_READ_WORDS; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_ELRG_READ_BYTES THEN EXISTS_TAC `704` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_ELRG_ZERO_BYTES = prove
 (`!(list:int64) pt s e k m.
     read (memory :> bytes(list,704)) s = pt /\ e < 21 /\ k + m <= 32 /\
     read (memory :> bytes(word_add list (word(32 * e)),32)) s = 0
     ==> s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m = 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add list (word(32 * e + k)),m)) s =
    s2n_elp_bytes_gcc13_O2 pt (32 * e + k) m`
   (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC S2N_ELRG_READ_BYTES THEN EXISTS_TAC `704` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN
  MP_TAC(SPECL [`word_add list (word(32 * e)):int64`; `32`; `0`; `k:num`;
                `m:num`; `s:armstate`] S2N_ELRG_READ_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; DIV_0; MOD_0]);;

let S2N_ELRG_ZERO_ENTRY = prove
 (`!(list:int64) pt s e.
     read (memory :> bytes(list,704)) s = pt /\ e < 21 /\
     read (memory :> bytes(word_add list (word(32 * e)),32)) s = 0
     ==> s2n_elp_pdata_gcc13_O2 pt e = word 0 /\
         s2n_elp_psize_gcc13_O2 pt e = word 0 /\
         s2n_elp_pproc_gcc13_O2 pt e = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2; s2n_elp_psize_gcc13_O2;
              s2n_elp_pproc_gcc13_O2] THEN
  MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`; `e:num`]
    S2N_ELRG_ZERO_BYTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun (k,m) -> MP_TAC(SPECL [k;m] th))
    [`0`,`8`; `8`,`4`; `28`,`1`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ELRG_PARSED_EXTENSION = prove
 (`!p data e w s.
     s2n_parsed_extension_gcc13_O2 p data e w s <=>
     read (memory :> bytes64 p) s = data /\
     read (memory :> bytes32(word_add p (word 8))) s = word(LENGTH(SND e)) /\
     read (memory :> bytes32(word_add p (word 12))) s = word 0 /\
     ~bit 0 (read (memory :> bytes8(word_add p (word 16))) s) /\
     read (memory :> bytes16(word_add p (word 24))) s = FST e /\
     read (memory :> bytes16(word_add p (word 26))) s = word w /\
     read (memory :> bytes8(word_add p (word 28))) s = word 0`,
  REWRITE_TAC[FORALL_PAIR_THM; s2n_parsed_extension_gcc13_O2]);;

let S2N_ELRG_VAL_PTR = prove
 (`!(bdata:int64) (rc:int32) k m n.
     val bdata + n < 2 EXP 64 /\ val rc + k + m <= n
     ==> val(word_add (word_add bdata (word(val rc))) (word k)) =
         val bdata + val rc + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(val(rc:int32) + k) MOD 2 EXP 64 = val rc + k` SUBST1_TAC
  THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ELRG_FIELDS = prove
 (`!list bdata bsize rc wc l es r pt s.
     s2n_get_extension_list_gcc13_O2 l = SOME(es,r) /\
     ~(bdata = word 0) /\ val(rc:int32) <= val(wc:int32) /\
     val wc <= val(bsize:int32) /\
     val bdata + val bsize < 2 EXP 64 /\ LENGTH l = val wc - val rc /\
     s2n_parsed_extensions_list_gcc13_O2 list
      (word_add bdata (word(val rc + (if LENGTH l < 2 then 0 else 2))))
      es s /\
     read (memory :> bytes(list,704)) s = pt
     ==> !t. MEM t s2n_supported_extensions_gcc13_O2
             ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                          (s2n_extension_id_gcc13_O2 t)) /\
                 (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                  word 0 <=> ~MEM t (MAP FST es)) /\
                 (MEM t (MAP FST es)
                  ==> s2n_elp_ptype_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t) = t /\
                      ?k. s2n_elp_pdata_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2 t) =
                          word_add (word_add bdata (word(val rc))) (word k) /\
                          val(s2n_elp_psize_gcc13_O2 pt
                               (s2n_extension_id_gcc13_O2 t)) =
                          LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                          k + LENGTH(s2n_elr_data_gcc13_O2 t es) <= LENGTH l /\
                          SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                          s2n_elr_data_gcc13_O2 t es) /\
                 (~MEM t (MAP FST es)
                  ==> val(s2n_elp_psize_gcc13_O2 pt
                           (s2n_extension_id_gcc13_O2 t)) = 0 /\
                      s2n_elr_data_gcc13_O2 t es = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELRG_DECODE) THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 t < 21` ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_ELRG_ID]; ALL_TAC] THEN
  MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                `s2n_extension_id_gcc13_O2 t`] S2N_ELRG_PT_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[s2n_parsed_extensions_list_gcc13_O2] o
    check (fun th -> can (find_term (fun u -> is_const u &&
      fst(dest_const u) = "s2n_parsed_extensions_list_gcc13_O2"))
      (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rcvd")
    (CONJUNCTS_THEN2 (LABEL_TAC "zero") (K ALL_TAC))) THEN
  ASM_CASES_TAC `MEM (t:int16) (MAP FST (es:tls_exts))` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Received: the extension j of es *)
    FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[MEM_MAP; ISPEC `es:tls_exts` MEM_EXISTS_EL] o
      check (fun th -> concl th = `MEM (t:int16) (MAP FST (es:tls_exts))`))
    THEN
    DISCH_THEN(X_CHOOSE_THEN `x:tls_ext` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `x:tls_ext = EL j es`)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `t:int16 = FST(EL j (es:tls_exts))`)) THEN
    SUBGOAL_THEN `~(LENGTH(l:byte list) < 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `j < LENGTH(es:tls_exts)` THEN ASM_SIMP_TAC[LENGTH] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "rcvd" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[S2N_ELRG_PARSED_EXTENSION] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[BIT_WORD_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s2n_elr_data_gcc13_O2 (FST(EL j es)) es = SND(EL j (es:tls_exts))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_ELRG_DATA_EL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC S2N_ELRG_DISTINCT_EL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `k = 2 + LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4` THEN
    ABBREV_TAC `d = SND(EL j (es:tls_exts))` THEN
    SUBGOAL_THEN
     `word_add (word_add bdata (word(val(rc:int32) + 2)))
       (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) + 4)) =
      word_add (word_add bdata (word(val rc))) (word k):int64`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_ASSOC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `LENGTH(d:byte list) < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN
      MP_TAC(SPECL [`bdata:int64`; `rc:int32`; `k:num`;
                    `LENGTH(d:byte list)`; `val(bsize:int32)`]
        S2N_ELRG_VAL_PTR) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `~(bdata:int64 = word 0)` THEN
      REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC;
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    (* Not received: the entry of the id is zeros *)
    REMOVE_THEN "zero" (MP_TAC o SPEC `s2n_extension_id_gcc13_O2 t`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`t:int16`; `FST(EL j (es:tls_exts))`]
        (last(CONJUNCTS S2N_ELRG_ID))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~MEM (t:int16) (MAP FST (es:tls_exts))` THEN
      REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EL j (es:tls_exts)` THEN
      ASM_SIMP_TAC[MEM_EL];
      DISCH_TAC] THEN
    MP_TAC(SPECL [`list:int64`; `pt:num`; `s:armstate`;
                  `s2n_extension_id_gcc13_O2 t`] S2N_ELRG_ZERO_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[S2N_ELRG_DATA_NONE; BIT_WORD_0; VAL_WORD_0]]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists and regions inside the bytes of the stuffer.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_MEMORY_BYTES_TRIVIAL]);;

let S2N_ELRG_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_ELRG_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_ELRG_SPLIT3 = prove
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

let S2N_ELRG_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ELRG_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`] S2N_ELRG_SPLIT3) THEN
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
  REWRITE_TAC[S2N_ELRG_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_ELRG_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_ELRG_NONOVERLAPPING_SUB = prove
 (`!(a:int64) n k p b m.
     nonoverlapping (a,n) (b,m) /\ k + p <= n
     ==> nonoverlapping (word_add a (word k),p) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k + i:num`; `j:num`] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let S2N_ELRG_NONOVERLAPPING_0 = prove
 (`!(a:int64) b m. nonoverlapping (a,0) (b,m)`,
  REWRITE_TAC[NONOVERLAPPING; CONJUNCT1 LT]);;

let S2N_ELRG_DATA_REGION = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32) (wc:int32) (X:int64) m.
     nonoverlapping (bdata,val bsize) (X,m) /\
     val rc <= val wc /\ val wc <= val bsize
     ==> nonoverlapping (word_add bdata (word(val rc)),val wc - val rc) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ELRG_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `val(bsize:int32)` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reads over the owned regions, and the frame as a sequence of writes.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The constant data are preserved by the frame of the loop.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

(* Reads over the owned regions                                              *)

let S2N_ELRG_MAP_READ = prove
 (`(!a regions s s'.
      ALL (nonoverlapping (a,1)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,2)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
   (!a regions s s'.
      ALL (nonoverlapping (a,8)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!a n regions s s'.
      ALL (nonoverlapping (a,n)) regions /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
      ==> read (memory :> bytelist(a,n)) s' =
          read (memory :> bytelist(a,n)) s)`,
  REWRITE_TAC[bytes8; bytes16; bytes64] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    MESON_TAC[MAYCHANGE_REGIONS_PRESERVES];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:int64`; `n:num`; `regions:(int64#num)list`;
                  `s:armstate`; `s':armstate`]
      (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist; through; read] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* A frame a ,, (b ,, ... ,, z) as ((a ,, b) ,, ...) ,, z                    *)

let S2N_ELRG_LEFT_ASSOC_CONV =
  REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The call for one type in terms of the state of its entry, and the list:   *)
(* for a table whose entries of the supported types are processed for the    *)
(* types pre, and have data and their type for the types of es, the          *)
(* relations of s2n_extension_list_process_gen_spec.ml (for a table outside  *)
(* the connection) are those of s2n_extension_list_recv_gen_spec.ml.         *)
(* ------------------------------------------------------------------------- *)

let s2n_elrg_table_ok_gcc13_O2 = new_definition
 `s2n_elrg_table_ok_gcc13_O2 (pre:int16 list) (es:tls_exts) (pt:num) <=>
    !t. MEM t s2n_supported_extensions_gcc13_O2
        ==> ((bit 0 (s2n_elp_pproc_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t))
              <=> MEM t pre) /\
             (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
              word 0 <=> ~MEM t (MAP FST es)) /\
             (MEM t (MAP FST es)
              ==> s2n_elp_ptype_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
                  t))`;;

let S2N_ELRG_BIT0_IF = prove
 (`!b. bit 0 (if b then word 1:byte else word 0) <=> b`,
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_ELRG_OK_CONG = prove
 (`!iana resp minv av snt rcv rsp (p1:byte) (p2:byte) wo wl mw' mb R
    recd tyok m m' c c1.
     (bit 0 p1 <=> bit 0 p2) /\ (recd ==> tyok)
     ==> (s2n_epg_ok_gcc13_O2 F iana resp minv av snt rcv rsp p1 wo wl mw' mb
           R recd tyok m m' c c1 <=>
          s2n_epg_ok_gcc13_O2 F iana resp minv av snt rcv rsp p2 wo wl mw' mb
           R recd T m m' c c1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_epg_ok_gcc13_O2; s2n_epg_flag_gcc13_O2] THEN
  ASM_CASES_TAC `bit 0 (p2:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_ELRG_ERR_CONG = prove
 (`!iana resp minv av snt (p1:byte) (p2:byte) merr mb E recd tyok m m' e.
     (bit 0 p1 <=> bit 0 p2) /\ (recd ==> tyok)
     ==> (s2n_epg_err_gcc13_O2 iana resp minv av snt p1 merr mb E recd tyok
           m m' e <=>
          s2n_epg_err_gcc13_O2 iana resp minv av snt p2 merr mb E recd T
           m m' e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_epg_err_gcc13_O2] THEN
  ASM_CASES_TAC `bit 0 (p2:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `recd:bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* The facts of the entry of the type i in the table after the first i calls *)

let S2N_ELRG_ENTRY = prove
 (`!pre es iana pt i.
     s2n_elrg_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (bit 0 (s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
                  (s2n_extension_id_gcc13_O2 (iana i))) <=>
          s2n_elrg_proc_gcc13_O2 pre iana i) /\
         (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
             (s2n_extension_id_gcc13_O2 (iana i)) = word 0) <=>
          MEM (iana i) (MAP FST es)) /\
         (MEM (iana i) (MAP FST es)
          ==> s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
               (s2n_extension_id_gcc13_O2 (iana i)) = iana i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elrg_table_ok_gcc13_O2; s2n_elrg_proc_gcc13_O2;
              S2N_ELRG_TABLE_FIELDS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `(iana:num->int16) i`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. s2n_extension_id_gcc13_O2 ((iana:num->int16) j) =
        s2n_extension_id_gcc13_O2 (iana i) <=> iana j = iana i`
   (fun th -> REWRITE_TAC[th]) THEN ASM_MESON_TAC[S2N_ELRG_ID]);;

let S2N_ELRG_STEP = prove
 (`!pre es iana resp minv wo wl mw' mb R pt i m c m' c1.
     s2n_elrg_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_step_gcc13_O2 F iana resp minv wo wl mw' mb R pt i
           m c m' c1 <=>
          s2n_elrg_step_gcc13_O2 pre es iana resp minv wo wl mw' mb R i
           m c m' c1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP S2N_ELRG_ENTRY th)) THEN
  REWRITE_TAC[s2n_elg_step_gcc13_O2; s2n_elg_stept_gcc13_O2;
              s2n_elrg_step_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `s2n_elp_av_gcc13_O2 c`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_received 3`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_responses_received 3`;
    `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i))`;
    `if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0:byte`;
    `(wo:num->num) i`; `(wl:num->num) i`; `(mw':num->num->num) i c`;
    `(mb:num->num->bool) i c`;
    `(R:num->num->num->num->num->bool) i c`;
    `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))`;
    `s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = iana i`;
    `m:num`; `m':num`; `c:num`; `c1:num`] S2N_ELRG_OK_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_ELRG_BIT0_IF];
    ASM_REWRITE_TAC[]]);;

let S2N_ELRG_ERR = prove
 (`!pre es iana resp minv merr mb E pt i m c m' e.
     s2n_elrg_table_ok_gcc13_O2 pre es pt /\
     MEM (iana i) s2n_supported_extensions_gcc13_O2
     ==> (s2n_elg_error_gcc13_O2 iana resp minv merr mb E pt i m c m' e <=>
          s2n_elrg_error_gcc13_O2 pre es iana resp minv merr mb E i
           m c m' e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC th THEN MP_TAC(MATCH_MP S2N_ELRG_ENTRY th)) THEN
  REWRITE_TAC[s2n_elg_error_gcc13_O2; s2n_elg_errort_gcc13_O2;
              s2n_elrg_error_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`(iana:num->int16) i`; `(resp:num->byte) i`; `(minv:num->int16) i`;
    `s2n_elp_av_gcc13_O2 c`;
    `s2n_elp_bytes_gcc13_O2 c s2n_connection__extension_requests_sent 3`;
    `s2n_elp_pproc_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i))`;
    `if s2n_elrg_proc_gcc13_O2 pre iana i then word 1 else word 0:byte`;
    `(merr:num->num->num) i c`; `(mb:num->num->bool) i c`;
    `(E:num->num->num->num->num->bool) i c`;
    `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))`;
    `s2n_elp_ptype_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
      (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = iana i`;
    `m:num`; `m':num`; `e:num`] S2N_ELRG_ERR_CONG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[S2N_ELRG_BIT0_IF];
    ASM_REWRITE_TAC[]]);;

let S2N_ELRG_REACH = prove
 (`!pre es iana resp minv wo wl mw' mb R pt cc ma.
     s2n_elrg_table_ok_gcc13_O2 pre es pt
     ==> !k. (!j. j < k ==> MEM (iana j) s2n_supported_extensions_gcc13_O2)
             ==> !m c. s2n_elg_reach_gcc13_O2 F iana resp minv wo wl mw' mb
                        R pt cc ma k m c <=>
                       s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw'
                        mb R cc ma k m c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[s2n_elg_reach_gcc13_O2; s2n_elrg_reach_gcc13_O2];
    DISCH_TAC THEN
    SUBGOAL_THEN `!j. j < k ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2`
     (fun th -> ASSUME_TAC(MATCH_MP (ASSUME
       `(!j. j < k ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2)
        ==> !m c. s2n_elg_reach_gcc13_O2 F iana resp minv wo wl mw' mb
                        R pt cc ma k m c <=>
                       s2n_elrg_reach_gcc13_O2 pre es iana resp minv wo wl mw'
                        mb R cc ma k m c`) th)) THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `MEM ((iana:num->int16) k) s2n_supported_extensions_gcc13_O2`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[s2n_elg_reach_gcc13_O2; s2n_elrg_reach_gcc13_O2] THEN
    BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`pre:int16 list`; `es:tls_exts`; `iana:num->int16`;
      `resp:num->byte`; `minv:num->int16`; `wo:num->num`; `wl:num->num`;
      `mw':num->num->num`; `mb:num->num->bool`;
      `R:num->num->num->num->num->bool`; `pt:num`; `k:num`] S2N_ELRG_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant data that s2n_extension_list_process reads (the entry of the *)
(* list at L, the table of the ids and the types), as a predicate of the     *)
(* state that the frame of the function preserves (as in                     *)
(* s2n_extension_list_process_gen_proof.ml), so that they are carried over   *)
(* the calls of memset and s2n_extension_list_parse.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_elrg_cdata_gcc13_O2 = new_definition
 `s2n_elrg_cdata_gcc13_O2 (pc:num) (list_type:int32) (L:int64) (arr:int64)
     (n:num) (tys:num->int64) (iana:num->int16) (resp:num->byte)
     (minv:num->int16) (recvf:num->int64) (mfn:num->int64) (s:armstate) <=>
    (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
     ==> read (memory :> bytes64 L) s = arr /\
         read (memory :> bytes8(word_add L (word 8))) s = word n) /\
    (!i. i < 60
         ==> read (memory :> bytes8
                    (word(pc + data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    (!j. j < n
         ==> read (memory :> bytes64(word_add arr (word(8 * j)))) s =
             tys j /\
             read (memory :> bytes16(tys j)) s = iana j /\
             read (memory :> bytes8(word_add (tys j)
                    (word s2n_extension_type__is_response))) s = resp j /\
             read (memory :> bytes16(word_add (tys j)
                    (word s2n_extension_type__minimum_version))) s =
             minv j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__recv))) s = recvf j /\
             read (memory :> bytes64(word_add (tys j)
                    (word s2n_extension_type__if_missing))) s = mfn j)`;;

let s2n_elrg_frame_gcc13_O2 = new_definition
 `s2n_elrg_frame_gcc13_O2 (stackpointer:int64) (stuffer:int64) (conn:int64)
    (ka:int64) (kl:num) (tlsb:int64) (regions:(int64#num)list) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word 66512),66512);
              memory :> bytes(word_add stuffer (word 24),4);
              memory :> bytes(word_add stuffer (word 36),1);
              memory :> bytes(conn,s2n_connection_size);
              memory :> bytes(ka,kl);
              memory :> bytes(tlsb,libs2n_tls_size)] ,,
   MAYCHANGE (MAP (\r. memory :> bytes r) regions)`;;

let S2N_ELRG_CDATA_PRESERVED = prove
 (`!pc list_type L arr n tys iana resp minv recvf mfn stackpointer stuffer
    conn ka kl tlsb regions.
     (val list_type < S2N_EXTENSION_LIST_IDS_COUNT
      ==> ALL (nonoverlapping (L,16))
           [word_sub stackpointer (word 66512),66512; stuffer,40;
            conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (L,16)) regions) /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         [word_sub stackpointer (word 66512),66512; stuffer,40;
          conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word(pc + data_s2n_extension_ianas_to_ids),60))
         regions /\
     ALL (nonoverlapping (arr,8 * n))
         [word_sub stackpointer (word 66512),66512; stuffer,40;
          conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 66512),66512; stuffer,40;
                conn,s2n_connection_size; ka,kl; tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping (tys j,40)) regions)
     ==> !s s'.
           s2n_elrg_cdata_gcc13_O2 pc list_type L arr n tys iana resp minv
            recvf mfn s /\
           s2n_elrg_frame_gcc13_O2 stackpointer stuffer conn ka kl tlsb
            regions s s'
           ==> s2n_elrg_cdata_gcc13_O2 pc list_type L arr n tys iana resp
                minv recvf mfn s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elrg_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RATOR_CONV S2N_ELRG_LEFT_ASSOC_CONV))) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV) [seq] THEN
  BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s1:armstate`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elrg_cdata_gcc13_O2")) (concl th))) THEN
  REWRITE_TAC[s2n_elrg_cdata_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `16`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `arr:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `read (memory :> bytes64 L) s1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(el 2 (CONJUNCTS S2N_ELRG_MAP_READ)) THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC;
        EXPAND_TAC "s1" THEN S2N_ELRG_READ_FRAME_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `read (memory :> bytes8(word_add L (word 8))) s1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_MAP_READ)) THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC;
        EXPAND_TAC "s1" THEN S2N_ELRG_READ_FRAME_TAC THEN
        ASM_REWRITE_TAC[]]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `read (memory :> bytes8
                 (word(pc + data_s2n_extension_ianas_to_ids + i))) s1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_MAP_READ)) THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      ALL_NONOVERLAPPING_TAC;
      EXPAND_TAC "s1" THEN S2N_ELRG_READ_FRAME_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `recvf:num->int64`))
       (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `ty = (tys:num->int64) j` THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC (subst [`s1:armstate`,`s':armstate`] (lhand w))) THEN
    CONJ_TAC THEN
    TRY(FIRST [MATCH_MP_TAC(el 0 (CONJUNCTS S2N_ELRG_MAP_READ));
               MATCH_MP_TAC(el 1 (CONJUNCTS S2N_ELRG_MAP_READ));
               MATCH_MP_TAC(el 2 (CONJUNCTS S2N_ELRG_MAP_READ))] THEN
        EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
        ALL_NONOVERLAPPING_TAC THEN NO_TAC) THEN
    EXPAND_TAC "s1" THEN S2N_ELRG_READ_FRAME_TAC THEN ASM_SIMP_TAC[]]);;

let S2N_ELRG_GHOST_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(hd(conjuncts w))) in
    let hths = filter (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl in
    (match hths with
       (_,hth)::_ ->
         let hv = rand(rator(concl hth)) in
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?h'. (heap_repr:H->armstate->bool) h' (s:armstate) /\
                 (!b. MEM b (blocks:(int64#num)list) ==>
                      MEM b ((live:H->(int64#num)list) h'))`)
         ASSUME_TAC THENL
          [EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[];
           ALL_TAC]
     | [] -> ALL_TAC)) THEN
  TRY S2N_ERGA_GHOST_M_TAC THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_extension_list_process for the table that              *)
(* s2n_extension_list_parse makes (outside the connection), with the         *)
(* processing in terms of the extensions es, as the statement of             *)
(* s2n_extension_list_recv_gen_spec.ml gives it. The entries of the table    *)
(* are those of the decoding of the bytes l of the stuffer (the fields of    *)
(* S2N_ELRG_FIELDS), whose data lie in the region (bdata + rc,wc - rc).      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_PROCESS_STMT =
 `!list_type conn parsed n arr tys iana resp minv recvf mfn wo wl
   (R:num->num->num->num->num->bool) (E:num->num->num->num->num->bool)
   (mb:num->num->bool) (mw':num->num->num) (merr:num->num->num) cc
   bdata rc wc l es pt
   (h:H) (blocks:(int64#num)list) (cont:int64#num->num) ma pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K)
   regions align (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 65760 <= val stackpointer /\ n < 256 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!i m c. i < n /\
              s2n_elrg_reach_gcc13_O2 [] es iana resp minv wo wl mw' mb R cc
               ma i m c
              ==> (MEM (iana i) (MAP FST es)
                   ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i)
                        65536 pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl
                        ko regions heap_repr live conn c
                        (s2n_elr_data_gcc13_O2 (iana i) es) (R i c) (E i c)) /\
                  (~(MEM (iana i) (MAP FST es))
                   ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
                        (mfn i) 256 pc tga mmf msf tlsb ea el ev xa xl xv dv
                        conn c (word_add conn (word(wo i))) (wl i)
                        (s2n_elp_bytes_gcc13_O2 c (wo i) (wl i))
                        (mb i c) (mw' i c) (merr i c))) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; word_sub stackpointer (word 65760),65760;
       conn,s2n_connection_size]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760),65760))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       conn,s2n_connection_size] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl] /\
     ~(parsed = word 0) /\
     val parsed + s2n_parsed_extensions_list_size <= 2 EXP 64 /\
     nonoverlapping (parsed,s2n_parsed_extensions_list_size)
      (conn,s2n_connection_size) /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size)) regions /\
     ALL (nonoverlapping (parsed,s2n_parsed_extensions_list_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl] /\
     ALL (nonoverlapping (arr,8 * n))
      [word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (arr,8 * n)) regions /\
     (!j. j < n
          ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\ ~(mfn j = word 0) /\
              MEM (iana j) s2n_supported_extensions_gcc13_O2 /\
              ALL (nonoverlapping (tys j,40))
               [word_sub stackpointer (word 65760),65760;
                tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size;
                parsed,s2n_parsed_extensions_list_size] /\
              ALL (nonoverlapping (tys j,40)) regions /\
              wo j + wl j <= s2n_connection_size /\
              (wo j + wl j <= s2n_connection__extension_requests_sent \/
               s2n_connection__extension_requests_sent + 9 <= wo j) /\
              (wo j + wl j <= s2n_connection__client_hello__extensions \/
               s2n_connection__client_hello__extensions +
               s2n_parsed_extensions_list_size <= wo j) /\
              nonoverlapping (tys j,40)
               (word_add bdata (word(val rc)),val wc - val rc)) /\
     ~(bdata = word 0) /\ val bdata + val(wc:int32) < 2 EXP 64 /\
     val(rc:int32) <= val wc /\ LENGTH l = val wc - val rc /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word 65760),65760; tlsb,libs2n_tls_size;
       ea,el; xa,xl; ka,kl; conn,s2n_connection_size;
       parsed,s2n_parsed_extensions_list_size] /\
     ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
      regions /\
     (!t. MEM t s2n_supported_extensions_gcc13_O2
          ==> ~bit 0 (s2n_elp_pproc_gcc13_O2 pt
                       (s2n_extension_id_gcc13_O2 t)) /\
              (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 t) =
               word 0 <=> ~MEM t (MAP FST es)) /\
              (MEM t (MAP FST es)
               ==> s2n_elp_ptype_gcc13_O2 pt
                    (s2n_extension_id_gcc13_O2 t) = t /\
                   ?k. s2n_elp_pdata_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t) =
                       word_add (word_add bdata (word(val rc))) (word k) /\
                       val(s2n_elp_psize_gcc13_O2 pt
                            (s2n_extension_id_gcc13_O2 t)) =
                       LENGTH(s2n_elr_data_gcc13_O2 t es) /\
                       k + LENGTH(s2n_elr_data_gcc13_O2 t es) <=
                       LENGTH l /\
                       SUB_LIST(k,LENGTH(s2n_elr_data_gcc13_O2 t es)) l =
                       s2n_elr_data_gcc13_O2 t es) /\
              (~MEM t (MAP FST es)
               ==> val(s2n_elp_psize_gcc13_O2 pt
                        (s2n_extension_id_gcc13_O2 t)) = 0 /\
                   s2n_elr_data_gcc13_O2 t es = []))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_process) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = conn /\
               read X2 s = parsed /\
               s2n_elrg_cdata_gcc13_O2 pc list_type
                (word(pc + data_extension_lists +
                      s2n_extension_type_list_size * val list_type))
                arr n tys iana resp minv recvf mfn s /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(parsed,s2n_parsed_extensions_list_size))
                    s = pt /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = ma /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b blocks ==> MEM b (live h'))) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko ma /\
                     (if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
                      then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_SAFETY /\ m' = ma
                      else
                        (read X0 s = word 0xffffffff /\
                         (?i m c e.
                            i < n /\
                            s2n_elrg_reach_gcc13_O2 [] es iana resp minv wo
                             wl mw' mb R cc ma i m c /\
                            read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word e /\
                            s2n_elrg_error_gcc13_O2 [] es iana resp minv
                             merr mb E i m c m' e) \/
                         read X0 s = word 0 /\
                         (?c1. s2n_elrg_reach_gcc13_O2 [] es iana resp minv
                                wo wl mw' mb R cc ma n m' c1 /\
                               read (memory :> bytes(conn,
                                                     s2n_connection_size))
                                    s = c1)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65760),
                                      65760);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(parsed,s2n_parsed_extensions_list_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The proof of the corollary: the fields of the table give the contracts    *)
(* and the regions of the data for the table that the theorem of             *)
(* s2n_extension_list_process_gen_spec.ml takes (the processing for the      *)
(* table and for es being the same by S2N_ELRG_REACH and S2N_ELRG_ERR), and  *)
(* the facts of the data at the state are those of the predicate cdata and   *)
(* of the bytes of the stuffer.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_CONT_SUB = prove
 (`!(a:int64) k p m. k + p <= m
                     ==> contained (word_add a (word k),p) (a,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `0`; `p:num`; `m:num`]
    S2N_ERGA_CONTAINED_ADD) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELRG_ALL_0 = prove
 (`!(a:int64) l. ALL (nonoverlapping (a,0)) l`,
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; S2N_ELRG_NONOVERLAPPING_0]);;

let S2N_ELRG_FIELDS_TAC =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     type_of(fst(dest_forall(concl th))) = `:int16`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(MP (SPEC `(iana:num->int16) j` th)
      (ASSUME `MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2`)))
    else NO_TAC);;

(* The regions of the data of the entry of the type j, inside the bytes of   *)
(* the stuffer (or none)                                                     *)

let S2N_ELRG_PERJ_TAC =
  ASM_CASES_TAC `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `val(word_add (word_add bdata (word(val(rc:int32)))) (word k):int64) =
        val bdata + val rc + k` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_ELRG_VAL_PTR THEN
        MAP_EVERY EXISTS_TAC
         [`LENGTH(s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es)`;
          `val(wc:int32)`] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      REPEAT CONJ_TAC THEN
      FIRST
       [MATCH_MP_TAC S2N_ELRG_NONOVERLAPPING_SUB THEN
        EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
        MAP_EVERY EXISTS_TAC [`word_add bdata (word(val(rc:int32))):int64`;
                              `val(wc:int32) - val(rc:int32)`] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC S2N_ELRG_CONT_SUB THEN ASM_ARITH_TAC;
          FIRST_ASSUM ACCEPT_TAC]]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; S2N_ELRG_NONOVERLAPPING_0; VAL_BOUND_64;
                    S2N_ELRG_ALL_0]];;

(* The types of the list are supported, and the equivalence of the states    *)
(* that the first k calls can leave, for the table and for es                *)

let S2N_ELRG_SUP_FACT_TAC =
  SUBGOAL_THEN `!j. j < n ==> MEM ((iana:num->int16) j)
                                  s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [X_GEN_TAC `jj:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `jj:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `tys:num->int64`)) (concl th)
      && can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[];
    ALL_TAC];;

let S2N_ELRG_SUP_TAC k =
  FIRST_ASSUM(MATCH_MP_TAC o SPEC k o check (fun th ->
    concl th = `!j. j < n ==>
                    MEM ((iana:num->int16) j)
                        s2n_supported_extensions_gcc13_O2`)) THEN
  FIRST_ASSUM ACCEPT_TAC;;

let S2N_ELRG_REACH_EQ_TAC k =
  MP_TAC(SPECL [`[]:int16 list`; `es:tls_exts`; `iana:num->int16`;
     `resp:num->byte`; `minv:num->int16`; `wo:num->num`; `wl:num->num`;
     `mw':num->num->num`; `mb:num->num->bool`;
     `R:num->num->num->num->num->bool`; `pt:num`; `cc:num`; `ma:num`]
     S2N_ELRG_REACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC k) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      concl th = `!j. j < n ==> MEM ((iana:num->int16) j)
                                    s2n_supported_extensions_gcc13_O2`)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    DISCH_TAC];;

(* The two contracts of the callbacks of the type i for the table, from      *)
(* those for the extensions es at the same state                             *)

let S2N_ELRG_CONTRACT_PICK n =
  FIRST_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "s2n_extension_recv_recv_gcontract_gcc13_O2"))
       (concl th)
    then MATCH_MP_TAC(el n (CONJUNCTS th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[];;

let S2N_ELRG_CONTRACTS_TAC =
  X_GEN_TAC `i:num` THEN X_GEN_TAC `m:num` THEN X_GEN_TAC `c:num` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  S2N_ELRG_REACH_EQ_TAC `i:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elrg_reach_gcc13_O2")) (concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `m:num`; `c:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) =
      "s2n_extension_recv_recv_gcontract_gcc13_O2")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`[]:int16 list`; `es:tls_exts`; `iana:num->int16`;
    `pt:num`; `i:num`] S2N_ELRG_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM ((iana:num->int16) i) (MAP FST (es:tls_exts))` THENL
   [SUBGOAL_THEN
     `~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
         (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = word 0)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_iff(concl th) &&
        is_neg(lhand(concl th)) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elp_pdata_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN S2N_ELRG_CONTRACT_PICK 0];
    SUBGOAL_THEN
     `s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
       (s2n_extension_id_gcc13_O2 ((iana:num->int16) i)) = word 0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_iff(concl th) &&
        is_neg(lhand(concl th)) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elp_pdata_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN S2N_ELRG_CONTRACT_PICK 1]];;

(* The theorem of s2n_extension_list_process_gen_spec.ml for the table (not  *)
(* inside the connection) with the data of the entries of the extensions es  *)

let S2N_ELRG_INST_TAC =
  MP_TAC(BETA_RULE(SPECL [`list_type:int32`; `conn:int64`;
    `parsed:int64`; `F`; `n:num`; `arr:int64`; `tys:num->int64`;
    `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
    `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`; `wl:num->num`;
    `\j. s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es`;
    `R:num->num->num->num->num->bool`; `E:num->num->num->num->num->bool`;
    `mb:num->num->bool`; `mw':num->num->num`; `merr:num->num->num`;
    `cc:num`; `pt:num`; `h:H`; `blocks:(int64#num)list`;
    `cont:int64#num->num`; `ma:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_ELRG_TABLE_OK_TAC =
  SUBGOAL_THEN `s2n_elrg_table_ok_gcc13_O2 [] es pt` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_elrg_table_ok_gcc13_O2; MEM] THEN
    X_GEN_TAC `t:int16` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:int16` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:int16`)) THEN
    ASM_REWRITE_TAC[MEM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC];;

(* The facts of the data of the entry of the type j, for the table and the   *)
(* region of the bytes of the stuffer (with its flipped separation from the  *)
(* type)                                                                     *)

let S2N_ELRG_PERJ_GOAL_TAC =
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `tys:num->int64`)) (concl th) &&
      can (find_term ((=) `recvf:num->int64`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN S2N_ELRG_FIELDS_TAC THEN
  FIRST_ASSUM(fun th -> match concl th with
    Comb(Comb(Const("nonoverlapping",_),x),y)
      when x = `tys (j:num):int64,40` &&
           (match y with
              Comb(Comb(Const(",",_),a),_) ->
                a = `word_add bdata (word(val(rc:int32))):int64`
            | _ -> false) ->
      ASSUME_TAC(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) th)
    | _ -> NO_TAC) THEN
  S2N_ELRG_PERJ_TAC;;

(* The precondition: the facts of the data at a state from cdata and from    *)
(* the bytes of the stuffer                                                  *)

let S2N_ELRG_PRE_TAC =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_elrg_cdata_gcc13_O2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `arr:int64`)) (concl th))) THEN
    REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
     can (find_term ((=) `tys:num->int64`)) (concl th) &&
     can (find_term ((=) `s:armstate`)) (concl th)
    then MAP_EVERY ASSUME_TAC
          (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM ((iana:num->int16) j) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL [S2N_ELRG_SUP_TAC `j:num`; ALL_TAC] THEN
  S2N_ELRG_FIELDS_TAC THEN
  ASM_CASES_TAC `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rand(concl th) = `s2n_elr_data_gcc13_O2 ((iana:num->int16) j) es` &&
      can (find_term ((=) `SUB_LIST:num#num->byte list->byte list`))
          (concl th)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_ELRG_BYTELIST_SUB THEN
    EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) =
      `~MEM ((iana:num->int16) j) (MAP FST (es:tls_exts))`)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[S2N_ELRG_BYTELIST_0]];;

(* The frame: the frame of the theorem for either case of the list type is   *)
(* inside the frame of the corollary                                         *)

let S2N_ELRG_FRAME_SUBSUMED_TAC =
  W(fun (asl,w) ->
    S2N_ERGA_ALLOC_SUBSUMED_TAC (S2N_ERGA_FRAME_IDEMPOT_RULE (rand w)));;

let S2N_ELRG_FRAME_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THEN ASM_REWRITE_TAC[] THEN
  S2N_ELRG_FRAME_SUBSUMED_TAC;;

(* The postcondition: the results of the theorem for the table are those for *)
(* es, by S2N_ELRG_REACH and S2N_ELRG_ERR                                    *)

let S2N_ELRG_POST_TAC =
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
    ASSUME_TAC(REWRITE_RULE[ASSUME `~(parsed:int64 = word 0)`] th)
    else NO_TAC) THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THENL
   [FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
      ASSUME_TAC(REWRITE_RULE[ASSUME `10 <= val(list_type:int32)`] th)
      else NO_TAC) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> if is_cond(concl th) then
      ASSUME_TAC(REWRITE_RULE[ASSUME `~(10 <= val(list_type:int32))`] th)
      else NO_TAC) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THENL
     [DISJ1_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `m:num`; `c:num`; `e:num`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [S2N_ELRG_REACH_EQ_TAC `i:num` THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num`]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL [`[]:int16 list`; `es:tls_exts`; `iana:num->int16`;
        `resp:num->byte`; `minv:num->int16`; `merr:num->num->num`;
        `mb:num->num->bool`; `E:num->num->num->num->num->bool`; `pt:num`;
        `i:num`; `m:num`; `c:num`; `m':num`; `e:num`] S2N_ELRG_ERR) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [S2N_ELRG_SUP_TAC `i:num`; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_elg_reach_gcc13_O2")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `c1:num` THEN ASM_REWRITE_TAC[] THEN
      S2N_ELRG_REACH_EQ_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`m':num`; `c1:num`]) THEN
      ASM_REWRITE_TAC[]]];;

let S2N_ELRG_PROCESS = prove
 (S2N_ELRG_PROCESS_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  S2N_ELRG_TABLE_OK_TAC THEN S2N_ELRG_SUP_FACT_TAC THEN
  S2N_ELRG_INST_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [S2N_ELRG_CONTRACTS_TAC; S2N_ELRG_PERJ_GOAL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [S2N_ELRG_PRE_TAC; S2N_ELRG_FRAME_TAC; S2N_ELRG_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regions of the writable data of the library, and the bytes of the         *)
(* stuffer inside its data.                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Regions of the writable data of the library: the entry of the list type   *)
(* and the table of the ids are inside the region (pc + libs2n_data,         *)
(* libs2n_data_size), whose separation from the regions that the calls       *)
(* write the statement gives.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_CONT_DATA = prove
 (`!pc x n. 1016080 <= x /\ (x - 1016080) + n <= 205832
            ==> contained (word(pc + x):int64,n)
                          (word(pc + 1016080):int64,205832)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word pc:int64`; `x:num`; `1016080`; `n:num`; `205832`]
    S2N_ERGA_CONTAINED_ADD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD]]);;

let S2N_ELRG_CONT_L = prove
 (`!pc v. v < 10
          ==> contained (word(pc + data_extension_lists +
                              s2n_extension_type_list_size * v):int64,16)
                        (word(pc + libs2n_data):int64,libs2n_data_size)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_ELRG_CONT_DATA THEN ASM_ARITH_TAC);;

let S2N_ELRG_CONT_IANAS = prove
 (`!pc. contained (word(pc + data_s2n_extension_ianas_to_ids):int64,60)
                  (word(pc + libs2n_data):int64,libs2n_data_size)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ELRG_CONT_DATA THEN ARITH_TAC);;

let S2N_ELRG_SHRINK_FACTS_TAC big (cth:thm) =
  let sub1,sub2 = CONJ_PAIR S2N_ERGA_SUB_NONOV in
  let sym = CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) in
  W(fun (asl,w) ->
    let facts = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),x),y) when x = big ->
          let th1 = MATCH_MP sub1 (CONJ cth th) in [th1; sym th1]
      | Comb(Comb(Const("nonoverlapping",_),x),y) when y = big ->
          let th1 = MATCH_MP sub1 (CONJ cth (sym th)) in [th1; sym th1]
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),l)
          when x = big ->
          [MATCH_MP sub2 (CONJ cth th)]
      | _ -> failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat facts));;

(* ------------------------------------------------------------------------- *)
(* The constant data of the list at a state from those at an earlier one     *)
(* and the frame since (which the frame of the function subsumes).           *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_IS_DATA_PRES th =
  is_forall(concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elrg_cdata_gcc13_O2")) (concl th) &&
  can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "s2n_elrg_frame_gcc13_O2")) (concl th);;

let S2N_ELRG_IS_DATA th =
  match fst(strip_comb(concl th)) with
    Const("s2n_elrg_cdata_gcc13_O2",_) -> true | _ -> false;;

(* A goal F sb sv for a frame F with the owned regions, from the assumption  *)
(* between the same states, whose frame it subsumes                          *)

let S2N_ELRG_FRAME_FROM_TAC sb sv =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  W(fun (asl,w) ->
    let f = rator(rator w) in
    let idem_th = S2N_ERGA_FRAME_IDEMPOT_RULE f in
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP pth o
                check (is_frame_between sb sv)) THEN
    REWRITE_TAC[ETA_AX] THEN
    S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th);;

let S2N_ELRG_DATA_FRAME_TAC sb sv =
  FIRST_ASSUM(MATCH_MP_TAC o check S2N_ELRG_IS_DATA_PRES) THEN
  EXISTS_TAC sb THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_elrg_frame_gcc13_O2;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    S2N_ELRG_FRAME_FROM_TAC sb sv];;

let S2N_ELRG_DATA_NOW_TAC sv =
  W(fun (asl,w) ->
    let sbs = mapfilter (fun (_,th) ->
      if S2N_ELRG_IS_DATA th then rand(concl th) else failwith "") asl in
    if mem sv sbs then ALL_TAC else
    let sb = find (fun sb -> exists (fun (_,th) ->
                      is_frame_between sb sv th) asl) sbs in
    let dth = snd(find (fun (_,th) -> S2N_ELRG_IS_DATA th) asl) in
    SUBGOAL_THEN (mk_comb(rator(concl dth),sv)) ASSUME_TAC THENL
     [S2N_ELRG_DATA_FRAME_TAC sb sv; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the stack of the callee and the table inside the region of *)
(* the function, the bytes of the stuffer inside its data, and the call of   *)
(* the corollary S2N_ELRG_PROCESS (with the stack pointer of the callee).    *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_STK_CONT = prove
 (`!x:int64. contained (x,65760) (x,66512)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `0`; `65760`; `66512`] S2N_ELRG_CONT_SUB) THEN
  REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELRG_TAB_CONT = prove
 (`!x:int64. contained (word_add x (word 65808),704) (x,66512)`,
  GEN_TAC THEN MATCH_MP_TAC S2N_ELRG_CONT_SUB THEN ARITH_TAC);;

let S2N_ELRG_WSUBADD = prove
 (`!x:int64. word_sub (word_add x (word 65760)) (word 65760) = x`,
  GEN_TAC THEN CONV_TAC WORD_RULE);;

let S2N_ELRG_SP_VAL = prove
 (`!sp:int64. val sp + 66512 < 2 EXP 64
              ==> val(word_add sp (word 65760)) = val sp + 65760 /\
                  65760 <= val(word_add sp (word 65760))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add sp (word 65760):int64) = val sp + 65760`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* The bytes of the stuffer from the read cursor, apart from a region        *)

let S2N_ELRG_REGION_TYS = prove
 (`!(t:int64) (bdata:int64) (bsize:int32) (rc:int32) (wc:int32).
     nonoverlapping (t,40) (bdata,val bsize) /\ val rc <= val wc /\
     val wc <= val bsize
     ==> nonoverlapping (t,40)
          (word_add bdata (word(val rc)),val wc - val rc)`,
  REPEAT STRIP_TAC THEN S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC S2N_ELRG_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `val(bsize:int32)` THEN
  CONJ_TAC THENL [S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]);;

let S2N_ELRG_REGION_ALL = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32) (wc:int32) l.
     ALL (nonoverlapping (bdata,val bsize)) l /\ val rc <= val wc /\
     val wc <= val bsize
     ==> ALL (nonoverlapping (word_add bdata (word(val rc)),val wc - val rc))
          l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`bdata:int64`; `val(bsize:int32)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_ELRG_CONT_SUB THEN ASM_ARITH_TAC);;

let S2N_ELRG_TYS_STK = prove
 (`!(t:int64#num) sp:int64. nonoverlapping t (sp,66512)
     ==> nonoverlapping t (sp,65760) /\
         nonoverlapping t (word_add sp (word 65808),704)`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sp:int64,66512)` THEN
  ASM_REWRITE_TAC[S2N_ELRG_STK_CONT; S2N_ELRG_TAB_CONT] THEN
  S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The facts of the regions for the call of s2n_extension_list_process:      *)
(* the stack of the callee and the table inside the region of the function,  *)
(* the bytes of the stuffer from the read cursor, and the types              *)

let S2N_ELRG_FACTS_TAC =
  S2N_ELRG_DATA_NOW_TAC `s27:armstate` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELRG_SP_VAL o
    check (fun th -> concl th = `val(stackpointer:int64) + 66512 < 2 EXP 64`))
  THEN
  ASSUM_LIST(fun ths ->
    let ar = CONJ (ASSUME `val(rc:int32) <= val(wc:int32)`)
                  (ASSUME `val(wc:int32) <= val(bsize:int32)`) in
    MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP S2N_ELRG_DATA_REGION (CONJ th ar))
      with Failure _ -> ALL_TAC) ths) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `ALL (nonoverlapping (bdata:int64,val(bsize:int32))) regions`
    then ASSUME_TAC(MATCH_MP S2N_ELRG_REGION_ALL
      (CONJ th (CONJ (ASSUME `val(rc:int32) <= val(wc:int32)`)
                     (ASSUME `val(wc:int32) <= val(bsize:int32)`))))
    else NO_TAC) THEN
  SUBGOAL_THEN `!j. j < n ==> nonoverlapping ((tys:num->int64) j,40)
      (word_add bdata (word(val(rc:int32))),val(wc:int32) - val rc)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL [`(tys:num->int64) j`; `bdata:int64`; `bsize:int32`;
                        `rc:int32`; `wc:int32`] S2N_ELRG_REGION_TYS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      (match concl th with
         Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
           Comb(Comb(Const("nonoverlapping",_),_),_)))) -> true
       | _ -> false) &&
      can (find_term ((=) `bsize:int32`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_ELRG_SHRINK_FACTS_TAC `stackpointer:int64,66512`
    (SPEC `stackpointer:int64` S2N_ELRG_STK_CONT) THEN
  S2N_ELRG_SHRINK_FACTS_TAC `stackpointer:int64,66512`
    (SPEC `stackpointer:int64` S2N_ELRG_TAB_CONT);;

let S2N_ELRG_INSTANCE =
  [`word_zx(x0:int64):int32`; `conn:int64`;
   `word_add stackpointer (word 65808):int64`; `n:num`; `arr:int64`;
   `tys:num->int64`; `iana:num->int16`; `resp:num->byte`;
   `minv:num->int16`; `recvf:num->int64`; `mfn:num->int64`; `wo:num->num`;
   `wl:num->num`; `R:num->num->num->num->num->bool`;
   `E:num->num->num->num->num->bool`; `mb:num->num->bool`;
   `mw':num->num->num`; `merr:num->num->num`; `cc:num`; `bdata:int64`;
   `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`; `pt:num`; `h:H`;
   `blocks:(int64#num)list`; `cont:int64#num->num`; `ma:num`; `pc:num`;
   `word(pc + 282484):int64`; `word_add stackpointer (word 65760):int64`;
   `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`;
   `ko:num->K`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`];;

(* The call of the corollary with the facts of the instance; the end of the  *)
(* function follows from its outcomes                                        *)

let S2N_ELRG_CALL_TAC =
  MP_TAC(REWRITE_RULE[S2N_ELRG_WSUBADD]
    (SPECL S2N_ELRG_INSTANCE S2N_ELRG_PROCESS)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; ALLPAIRS] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) `tys:num->int64`)) (concl th) &&
        can (find_term ((=) `recvf:num->int64`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "nonoverlapping")) (concl th)
      then MAP_EVERY ASSUME_TAC
            (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
      else NO_TAC) THEN
    MP_TAC(SPECL [`tys (j:num):int64,40`; `stackpointer:int64`]
      S2N_ELRG_TYS_STK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        (match concl th with
           Comb(Const("!",_),Abs(_,Comb(Comb(Const("==>",_),_),
             Comb(Comb(Const("nonoverlapping",_),_),_)))) -> true
         | _ -> false) &&
        can (find_term ((=) `word_add bdata (word(val(rc:int32))):int64`))
            (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `read W0 s27 = word_zx(x0:int64):int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_ERGA_SUB_TAC (S2N_ELRG_EXEC, th) [] 28);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the registers saved by the function, the start (memset of *)
(* the table in the frame at 0x44f50 through the PLT) and the call of        *)
(* s2n_extension_list_parse, the path of a NULL stuffer (the parse fails,    *)
(* for the bytes that the stuffer would have), the path of bytes that are    *)
(* not decoded, and the path of decoded extensions es (the table and its     *)
(* entries from the statement of the parse, the call of the corollary of     *)
(* s2n_extension_list_process_gen_spec.ml, and the result by its sign).      *)
(* ------------------------------------------------------------------------- *)

let S2N_ELRG_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22`;;

let S2N_ELRG_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ELRG_EXEC, th);;

(* The stack pointer (offset by the 66512 bytes of the stack), which does    *)
(* not wrap around the end of the address space: the table at                *)
(* stackpointer + 65808 is not NULL                                          *)

let S2N_ELRG_SP_FACTS = prove
 (`!sp:int64.
     66512 <= val(word_add sp (word 66512))
     ==> val sp + 66512 < 2 EXP 64 /\
         val(word_add sp (word 65808)) = val sp + 65808 /\
         ~(word_add sp (word 65808) = word 0) /\
         val(word_add sp (word 65808)) + 704 <= 2 EXP 64`,
  GEN_TAC THEN MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REPEAT STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `66512 < 18446744073709551616`;
           ARITH_RULE `65808 < 18446744073709551616`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_ELRG_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`list_type:int32`; `conn:int64`; `stuffer:int64`;
    `n:num`; `arr:int64`; `tys:num->int64`; `iana:num->int16`;
    `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
    `mfn:num->int64`; `wo:num->num`; `wl:num->num`;
    `R:num->num->num->num->num->bool`; `E:num->num->num->num->num->bool`;
    `mb:num->num->bool`; `mw':num->num->num`; `merr:num->num->num`;
    `cc:num`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `fl:byte`; `l:byte list`; `es:tls_exts`; `r:byte list`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `ma:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 66512 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  REWRITE_TAC[ALL; ALLPAIRS] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `memset_contract a b c d`) (concl th)
    then LABEL_TAC "memset" (REWRITE_RULE[memset_contract] th)
    else NO_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ELRG_SP_FACTS o
    check (fun th -> concl th =
      `66512 <= val(word_add (stackpointer:int64) (word 66512))`));;

let S2N_ELRG_START_TAC extra =
  S2N_ELRG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ERGA_SNAP0_TAC THEN extra THEN
  ARM_STEPS_TAC S2N_ELRG_EXEC (1--13) THEN S2N_PLT_TAC S2N_ELRG_EXEC 13 THEN
  S2N_CALL_TAC "memset" S2N_ELRG_EXEC
   [`word_add stackpointer (word 65808):int64`; `word 0:int64`;
    `word 704:int64`; `read X30 s`] 18 THEN
  ARM_STEPS_TAC S2N_ELRG_EXEC (19--21);;

let S2N_ELRG_CALL_ARGS =
  [`pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_ELRG_PARSE_ARGS =
  [`stuffer:int64`; `word_add stackpointer (word 65808):int64`;
   `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `fl:byte`;
   `l:byte list`];;

(* The statement of s2n_extension_list_parse for decoded extensions, without *)
(* its universal quantifier over the results (as in                          *)
(* s2n_client_hello_parse_raw_proof.ml)                                      *)

let S2N_ELRG_PARSE_OK =
  let stmt = S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,imp = strip_forall stmt in
  let h,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let q' =
   `\s. read PC s = returnaddress /\ read X0 s = word 0 /\
        read (memory :> bytes32(word_add stuffer (word 24))) s =
        word(val(wc:int32) - LENGTH(r:byte list)) /\
        read (memory :> bytes8(word_add stuffer (word 36))) s =
        word_or (fl:byte) (word 4) /\
        s2n_parsed_extensions_list_gcc13_O2 list
         (word_add bdata
           (word(val(rc:int32) + (if LENGTH(l:byte list) < 2 then 0 else 2))))
         es s` in
  let extra = [`~(stuffer:int64 = word 0)`; `~(list:int64 = word 0)`;
               `s2n_get_extension_list_gcc13_O2 l = SOME(es,r)`] in
  let (vs1,vs2) = chop_list 8 vs in
  let tm = list_mk_forall(vs1 @ [`es:tls_exts`; `r:byte list`] @ vs2,
             mk_imp(list_mk_conj(h::extra),
                    list_mk_comb(ensc,
                                 [el 0 args; el 1 args; q'; el 3 args]))) in
  prove(tm,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_POSTCONDITION_THM) THEN
    X_GEN_TAC `s:armstate` THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    MESON_TAC[]);;

(* A NULL stuffer: the bytes at 24 and 36 that s2n_extension_list_parse may  *)
(* change are disjoint from what the statement separates the stuffer from    *)

let S2N_ELRG_NULL_STUFFER_FACTS = REWRITE_RULE[WORD_ADD_0] (prove
 (`!X:int64 m.
     nonoverlapping (word 0,40) (X,m)
     ==> nonoverlapping (word_add (word 0) (word 24),4) (X,m) /\
         nonoverlapping (word_add (word 0) (word 36),1) (X,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ELRG_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `40` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC));;

let S2N_ELRG_NULL_CONT24 = prove
 (`contained (word 24:int64,4) (word 0,40)`,
  MP_TAC(ISPECL [`word 0:int64`; `24`; `4`; `40`] S2N_ELRG_CONT_SUB) THEN
  REWRITE_TAC[WORD_RULE `word_add (word 0:int64) (word k) = word k`] THEN
  ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELRG_NULL_CONT36 = prove
 (`contained (word 36:int64,1) (word 0,40)`,
  MP_TAC(ISPECL [`word 0:int64`; `36`; `1`; `40`] S2N_ELRG_CONT_SUB) THEN
  REWRITE_TAC[WORD_RULE `word_add (word 0:int64) (word k) = word k`] THEN
  ANTS_TAC THENL [ARITH_TAC; REWRITE_TAC[]]);;

let S2N_ELRG_NULL_ALL_FACTS = prove
 (`!l. ALL (nonoverlapping (word 0:int64,40)) l
       ==> ALL (nonoverlapping (word 24:int64,4)) l /\
           ALL (nonoverlapping (word 36:int64,1)) l`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
  MAP_EVERY EXISTS_TAC [`word 0:int64`; `40`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_ELRG_NULL_CONT24; S2N_ELRG_NULL_CONT36]);;

let S2N_ELRG_NULL_FACTS_TAC =
  ASSUM_LIST(fun ths ->
    let sym = CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) in
    let w040 = `word 0:int64,40` in
    let facts = List.concat(map (fun th ->
      try
        let th1 = (match concl th with
            Comb(Comb(Const("nonoverlapping",_),x),_) when x = w040 -> th
          | Comb(Comb(Const("nonoverlapping",_),_),y) when y = w040 -> sym th
          | _ -> failwith "no") in
        let l = CONJUNCTS(MATCH_MP S2N_ELRG_NULL_STUFFER_FACTS th1) in
        l @ map sym l
      with Failure _ ->
        (try CONJUNCTS(MATCH_MP S2N_ELRG_NULL_ALL_FACTS th)
         with Failure _ -> [])) ths) in
    MAP_EVERY ASSUME_TAC facts);;

let S2N_ELRG_END_TAC =
  S2N_RUN_TAC (S2N_ELRG_EXEC, []) THEN
  W(fun (asl,w) -> S2N_ERGA_FINAL_TAC (rand w)) THEN
  S2N_ELRG_GHOST_POST_TAC;;

let S2N_ELRG_NULL_TAC =
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `stuffer:int64 = word 0`)) THEN
  S2N_ELRG_NULL_FACTS_TAC THEN
  S2N_ELRG_START_TAC ALL_TAC THEN
  S2N_ELRG_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   ([`word 0:int64`; `word_add stackpointer (word 65808):int64`;
     `read (memory :> bytes64 (word 0)) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 24))) s`;
     `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
     `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
     `read (memory :> bytelist
        (word_add (read (memory :> bytes64 (word 0)) s)
          (word(val(read (memory :> bytes32 (word_add (word 0) (word 24)))
                     s))),
         val(read (memory :> bytes32 (word_add (word 0) (word 28))) s) -
         val(read (memory :> bytes32 (word_add (word 0) (word 24))) s)))
       s`] @ S2N_ELRG_CALL_ARGS) 22 THEN
  S2N_ELRG_END_TAC;;

let S2N_ELRG_NONE_TAC =
  ASM_REWRITE_TAC[] THEN S2N_ELRG_START_TAC ALL_TAC THEN
  S2N_ELRG_SIM S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (S2N_ELRG_PARSE_ARGS @ S2N_ELRG_CALL_ARGS) 22 THEN
  S2N_ELRG_END_TAC;;

(* The constant data of the list are preserved by the frame of the function: *)
(* the preservation of s2n_elrg_cdata_gcc13_O2 given by                      *)
(* S2N_ELRG_CDATA_PRESERVED, from the separation that the statement gives    *)

let S2N_ELRG_CDATA_PRES_TAC =
  MP_TAC(REWRITE_RULE[WORD_RULE
   `word_sub (word_add (sp:int64) (word 66512)) (word 66512) = sp`]
  (SPECL [`pc:num`; `list_type:int32`;
   `word(pc + data_extension_lists +
         s2n_extension_type_list_size * val(list_type:int32)):int64`;
   `arr:int64`; `n:num`; `tys:num->int64`; `iana:num->int16`;
   `resp:num->byte`; `minv:num->int16`; `recvf:num->int64`;
   `mfn:num->int64`; `word_add stackpointer (word 66512):int64`;
   `stuffer:int64`; `conn:int64`; `ka:int64`; `kl:num`; `tlsb:int64`;
   `regions:(int64#num)list`] S2N_ELRG_CDATA_PRESERVED)) THEN
  ANTS_TAC THENL
   [S2N_ELRG_SHRINK_FACTS_TAC `word(pc + libs2n_data):int64,libs2n_data_size`
      (SPEC `pc:num` S2N_ELRG_CONT_IANAS) THEN
    REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      S2N_ELRG_SHRINK_FACTS_TAC
       `word(pc + libs2n_data):int64,libs2n_data_size`
       (MP (SPECL [`pc:num`; `val(list_type:int32)`] S2N_ELRG_CONT_L)
           (ASSUME `val(list_type:int32) < 10`)) THEN
      REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         can (find_term ((=) `tys:num->int64`)) (concl th) &&
         can (find_term ((=) `recvf:num->int64`)) (concl th) &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "nonoverlapping")) (concl th)
       then MAP_EVERY ASSUME_TAC
             (CONJUNCTS(MP (SPEC `j:num` th) (ASSUME `j < n`)))
       else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC];;

let S2N_ELRG_SOME_TAC =
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
    lhand(concl th) =
    `s2n_get_extension_list_gcc13_O2 l = SOME(es:tls_exts,r:byte list)`
    then ASSUME_TAC(MP th (ASSUME
      `s2n_get_extension_list_gcc13_O2 l = SOME(es:tls_exts,r:byte list)`))
    else NO_TAC) THEN
  S2N_ELRG_CDATA_PRES_TAC THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  S2N_ELRG_START_TAC
   (S2N_WARG_TAC `list_type:int32` `x0:int64` THEN
    SUBGOAL_THEN
     `s2n_elrg_cdata_gcc13_O2 pc (word_zx(x0:int64))
       (word(pc + data_extension_lists +
             s2n_extension_type_list_size * val(word_zx x0:int32)))
       arr n tys iana resp minv recvf mfn s0`
    ASSUME_TAC THENL
     [REWRITE_TAC[s2n_elrg_cdata_gcc13_O2] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `val(word_zx(x0:int64):int32) < 10` &&
        can (find_term ((=) `arr:int64`)) (concl th))) THEN
      REWRITE_TAC[ADD_CLAUSES; GSYM WORD_ADD; ADD_ASSOC] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ELRG_BYTELIST_LENGTH o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `l:byte list`))) THEN
  S2N_ELRG_SIM S2N_ELRG_PARSE_OK
   (S2N_ELRG_PARSE_ARGS @ [`es:tls_exts`; `r:byte list`] @
    S2N_ELRG_CALL_ARGS) 22 THEN
  ABBREV_TAC
   `pt = read (memory :> bytes(word_add stackpointer (word 65808),704)) s22`
  THEN
  MP_TAC(SPECL [`word_add stackpointer (word 65808):int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `es:tls_exts`;
    `r:byte list`; `pt:num`; `s22:armstate`] S2N_ELRG_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC S2N_ELRG_EXEC (23--27) THEN
  S2N_ELRG_FACTS_TAC THEN
  ASM_CASES_TAC `10 <= val(word_zx(x0:int64):int32)` THENL
   [S2N_ELRG_CALL_TAC THEN S2N_ELRG_END_TAC;
    S2N_ELRG_CALL_TAC THENL
     [S2N_ELRG_END_TAC THEN DISJ1_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `m:num`; `c:num`; `e:num`] THEN
      ASM_REWRITE_TAC[];
      S2N_ELRG_END_TAC THEN DISJ2_TAC THEN EXISTS_TAC `c1:num` THEN
      ASM_REWRITE_TAC[]]];;

let S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_ELRG_SETUP_TAC THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THENL
   [S2N_ELRG_NULL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(bdata:int64) + val(wc:int32) < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_get_extension_list_gcc13_O2")) (concl th)))
  THENL [S2N_ELRG_NONE_TAC; S2N_ELRG_SOME_TAC]);;
