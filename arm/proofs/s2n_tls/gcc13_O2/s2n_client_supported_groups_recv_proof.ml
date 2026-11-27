(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_supported_groups_recv_spec.ml. The     *)
(* NULL tests, the extension ignored and the errors of                       *)
(* s2n_connection_get_ecc_preferences are single paths. Otherwise, with gs   *)
(* the list of the client (k groups, G i the code of group i), the proof is  *)
(* a sequence: the main loop over the groups (ENSURES_WHILE_UP_TAC), whose   *)
(* invariant holds the eight slots of the arrays for the first i groups,     *)
(* then the choice. In an iteration, the search of the curves is unrolled    *)
(* for each count nc (at most 4), and the search of the hybrid groups and    *)
(* the choice among the slots are loops from head to head (WHILE below,      *)
(* which allows no iterations), unrolled for each index, up to the first     *)
(* match (s2n_sg_recv_first). The facts about the tables (pointers, codes,   *)
(* curves, KEMs), which the simulation drops at the first store, are one     *)
(* predicate (s2n_sg_recv_tables) of the invariants that the frame keeps     *)
(* (ENSURES_KEEP: the tables do not overlap what the function writes), and   *)
(* they are instantiated at the indices of each path.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_supported_groups_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lists of codes, sublists, and the decoders for the cases of the code:     *)
(* the decoder of the function and that of the count, unwound for the        *)
(* length n of the vector.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_GET_LIST = prove
 (`!b ss r. tls_get_list (LENGTH b) tls_get_u16 b = SOME(ss,r) <=>
            b = tls_list tls_u16 ss /\ r = []`,
  MP_TAC(ISPECL [`tls_get_u16`; `tls_u16`; `\w:int16. T`] TLS_GET_LIST) THEN
  REWRITE_TAC[TLS_DECODES_GET_U16; ALL_T; GSYM LENGTH_EQ_NIL;
              LENGTH_TLS_U16; ARITH_EQ] THEN
  MESON_TAC[LE_REFL]);;

let S2N_SG_RECV_U16S = prove
 (`!(l:byte list) m k.
     m + 2 * k <= LENGTH l
     ==> tls_list tls_u16
          (list_of_seq (\j. word(tls_num(SUB_LIST(m + 2 * j,2) l))) k) =
         SUB_LIST(m,2 * k) l`,
  let tth = prove
   (`!x:byte list. LENGTH x = 2 ==> tls_u16(word(tls_num x)) = x`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[tls_u16; VAL_WORD; DIMINDEX_16] THEN
    MP_TAC(SPEC `x:byte list` TLS_NUM_BOUND) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[TLS_UINT_TLS_NUM])
  and ath = prove
   (`!xs ys. tls_list tls_u16 (APPEND xs ys) =
             APPEND (tls_list tls_u16 xs) (tls_list tls_u16 ys)`,
    LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC[APPEND; TLS_LIST_CLAUSES; APPEND_ASSOC]) in
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[list_of_seq; TLS_LIST_CLAUSES; MULT_CLAUSES;
              SUB_LIST_CLAUSES] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[ath; TLS_LIST_CLAUSES; APPEND_NIL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) tth o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUB_LIST_SPLIT] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC);;

let S2N_SG_RECV_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_SG_RECV_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_SG_RECV_SPLIT3 = prove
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

let S2N_SG_RECV_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`] S2N_SG_RECV_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_SG_RECV_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_SG_RECV_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;

let S2N_SG_RECV_DECODE = prove
 (`!l n. 2 <= LENGTH l /\ tls_num(SUB_LIST(0,2) l) = n
         ==> s2n_get_supported_groups_gcc13_O2 l =
             if LENGTH l < 2 + n \/ ODD n then NONE
             else SOME(list_of_seq
                        (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) l))) (n DIV 2),
                       SUB_LIST(2 + n,LENGTH l - (2 + n)) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_supported_groups_gcc13_O2; tls_get_vector_of;
                  tls_get_vector; tls_get_uint; tls_get_bytes; tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL; LE_0] THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  ASM_SIMP_TAC[LENGTH_SUB_LIST; ARITH_RULE `2 <= l ==> MIN 2 (l - 0) = 2`]
  THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `n <= 65535 <=> n < 65536`] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> (n <= l - 2 <=> ~(l < 2 + n))`] THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2 + n` THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  SUBGOAL_THEN
   `SUB_LIST(0,n) (SUB_LIST(2,LENGTH l - 2) l) = SUB_LIST(2,n) (l:byte list) /\
    SUB_LIST(n,LENGTH l - 2 - n) (SUB_LIST(2,LENGTH l - 2) l) =
    SUB_LIST(2 + n,LENGTH l - (2 + n)) l`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) S2N_SG_RECV_SUB_LIST_SUB_LIST o
      lhand o snd) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(2,n) (l:byte list)) = n` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [(* odd: no list of codes has an odd length *)
    SUBGOAL_THEN
     `!x. ~(tls_get_list n tls_get_u16 (SUB_LIST(2,n) (l:byte list)) =
            SOME x)` ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`ss:int16 list`; `r:byte list`] THEN
      MP_TAC(SPECL [`SUB_LIST(2,n) (l:byte list)`; `ss:int16 list`;
                    `r:byte list`] S2N_SG_RECV_GET_LIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `ODD n` THEN
      FIRST_X_ASSUM(fun th ->
        if concl th = `LENGTH(SUB_LIST(2,n) (l:byte list)) = n`
        then SUBST1_TAC(SYM th) else failwith "") THEN
      ASM_REWRITE_TAC[S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S;
                      ODD_MULT; ARITH_ODD];
      ALL_TAC] THEN
    MP_TAC(ISPEC `tls_get_list n tls_get_u16 (SUB_LIST(2,n) (l:byte list))`
      (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[tls_bind];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  MP_TAC(ISPECL [`l:byte list`; `2`; `k:num`] S2N_SG_RECV_U16S) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(SPECL [`tls_list tls_u16 (list_of_seq
     (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) (l:byte list)))) k)`;
     `list_of_seq (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) (l:byte list))))
      k:int16 list`; `[]:byte list`] S2N_SG_RECV_GET_LIST) THEN
  REWRITE_TAC[S2N_GET_SUPPORTED_GROUPS_COUNT_GCC13_O2_LENGTH_U16S;
              LENGTH_LIST_OF_SEQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; tls_bind]));;

let S2N_SG_RECV_COUNT_DECODE = prove
 (`!l n. 2 <= LENGTH l /\ tls_num(SUB_LIST(0,2) l) = n
         ==> s2n_get_supported_groups_count_gcc13_O2 l =
             if LENGTH l < 2 + n \/ ODD n then NONE
             else SOME(n DIV 2,SUB_LIST(2,LENGTH l - 2) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_supported_groups_count_gcc13_O2; tls_get_uint;
                  tls_get_bytes; tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> (l - 2 < n <=> l < 2 + n)`]);;


let S2N_SG_RECV_DECODE_SHORT = prove
 (`!l. LENGTH l < 2
       ==> s2n_get_supported_groups_gcc13_O2 l = NONE /\
           s2n_get_supported_groups_count_gcc13_O2 l = NONE`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_get_supported_groups_gcc13_O2;
              s2n_get_supported_groups_count_gcc13_O2; tls_get_vector_of;
              tls_get_vector; tls_get_uint; tls_get_bytes] THEN
  ASM_REWRITE_TAC[GSYM NOT_LT; tls_bind]);;

let S2N_SG_RECV_DECODERS = prove
 (`!l. (s2n_get_supported_groups_gcc13_O2 l = NONE <=>
        LENGTH l < 2 \/ s2n_get_supported_groups_count_gcc13_O2 l = NONE) /\
       (!gs r. s2n_get_supported_groups_gcc13_O2 l = SOME(gs,r)
               ==> 2 + 2 * LENGTH gs <= LENGTH l /\
                   s2n_get_supported_groups_count_gcc13_O2 l =
                   SOME(LENGTH gs,SUB_LIST(2,LENGTH l - 2) l) /\
                   gs = list_of_seq
                         (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) l)))
                         (LENGTH gs) /\
                   r = SUB_LIST(2 + 2 * LENGTH gs,
                                LENGTH l - (2 + 2 * LENGTH gs)) l)`,
  GEN_TAC THEN ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL
   [ASM_SIMP_TAC[S2N_SG_RECV_DECODE_SHORT; option_DISTINCT]; ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `tls_num(SUB_LIST(0,2) l)`]
    S2N_SG_RECV_DECODE) THEN
  MP_TAC(SPECL [`l:byte list`; `tls_num(SUB_LIST(0,2) l)`]
    S2N_SG_RECV_COUNT_DECODE) THEN
  ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DE_MORGAN_THM; NOT_ODD]) THEN
  REWRITE_TAC[NOT_LT] THEN
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  REWRITE_TAC[EVEN_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_REWRITE_TAC[]);;

let S2N_SG_RECV_UNWIND2 = prove
 (`!P (a:A) (b:B). (!x y. a = x /\ b = y ==> P x y) <=> P a b`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Byte lists in memory, the code of a group at the read cursor, and the     *)
(* read cursor after a group (from s2n_client_cookie_recv_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_SG_RECV_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_SG_RECV_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_SG_RECV_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_SG_RECV_SPLIT3) THEN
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
  REWRITE_TAC[S2N_SG_RECV_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND; S2N_SG_RECV_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_SG_RECV_BYTEREVERSE = prove
 (`!(x:byte) (y:byte).
     val(word_bytereverse(word(val x + 256 * val y):int16)) =
     256 * val x + val y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word(val(x:byte) + 256 * val(y:byte)):int16 =
                word_join (y:byte) (x:byte)` SUBST1_TAC THENL
   [REWRITE_TAC[word_join; DIMINDEX_8] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_bytereverse(word_join (y:byte) (x:byte):int16) =
                word_join x y` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN MP_TAC(ISPEC `y:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SG_RECV_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_SG_RECV_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_SG_RECV_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_SG_RECV_BYTELIST_SUB th) THEN
    ASSUME_TAC(MATCH_MP S2N_SG_RECV_BYTELIST_LENGTH (CONJUNCT1 th))
    THEN ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_SG_RECV_LENGTH_EQ_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_SG_RECV_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_SG_RECV_BYTEREVERSE] THEN
  ARITH_TAC);;

let S2N_SG_RECV_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_SG_RECV_GROUP_WORD = prove
 (`!(bdata:int64) (rc:int32) (wc:int32) l i s.
     read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc))
          s = l /\
     val rc + 2 + 2 * i + 2 <= val wc
     ==> read (memory :> bytes16(word_add bdata
                (word(val(word(val rc + 2 + 2 * i):int32))))) s =
         word_bytereverse(word(tls_num(SUB_LIST(2 + 2 * i,2) l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word(val(rc:int32) + 2 + 2 * i):int32) = val rc + 2 + 2 * i`
  SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`word_add bdata (word(val(rc:int32))):int64`;
                `val(wc:int32) - val(rc:int32)`; `l:byte list`;
                `2 + 2 * i`; `s:armstate`] S2N_SG_RECV_BYTES16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL; WORD_BYTEREVERSE_BYTEREVERSE]);;

let S2N_SG_RECV_CURSOR_0 = prove
 (`!rc:int32. word_add rc (word 2) = word(val rc + 2 + 2 * 0)`,
  REWRITE_TAC[ARITH_RULE `x + 2 + 2 * 0 = x + 2`] THEN
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_SG_RECV_CURSOR_STEP = prove
 (`!rc:int32 i.
     word_add (word(val rc + 2 + 2 * i)) (word 2):int32 =
     word(val rc + 2 + 2 * (i + 1))`,
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: the zero extensions of codes and counts, the comparisons of        *)
(* codes, the version test, bit 0 of the result of                           *)
(* s2n_kem_group_is_available, the stack buffers (not NULL) and the          *)
(* test of the main loop.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_CMP16 = prove
 (`!a b:int16.
     val(word_sub (word_zx(word_zx(word_zx a:int32):int64):int32)
                  (word_zx(word_zx b:int64):int32)) = 0 <=> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SIMP_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `a:int16` VAL_BOUND) THEN MP_TAC(ISPEC `b:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x < 2 EXP 16 ==> x MOD 2 EXP 32 = x /\ x MOD 2 EXP 64 = x`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `x < 2 EXP 16` THEN ARITH_TAC);;

let S2N_SG_RECV_ZX_ZX16 = prove
 (`!x:int16. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:int16) MOD 2 EXP 32 = val x /\
                val(x:int16) MOD 2 EXP 64 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SG_RECV_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word n:int16):int32):int64 = word n /\
           word_zx(word n:int16):int32 = word n /\
           val(word_zx(word_zx(word_zx(word n:int16):int32):int64):int32) =
           n /\
           val(word n:int32) = n /\ val(word n:int16) = n /\
           val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_SG_RECV_COUNT_BOUND = prove
 (`!l k r. s2n_get_supported_groups_count_gcc13_O2 l = SOME(k,r)
           ==> k < 32768`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN
  ASM_SIMP_TAC[S2N_SG_RECV_DECODE_SHORT; option_DISTINCT] THEN
  MP_TAC(SPECL [`l:byte list`; `tls_num(SUB_LIST(0,2) l)`]
    S2N_SG_RECV_COUNT_DECODE) THEN
  ASM_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_SG_RECV_ZX8 = prove
 (`!n. n < 256
       ==> val(word_zx(word n:byte):int32) = n /\
           val(word_zx(word_zx(word n:byte):int32):int64) = n /\
           val(word_zx(word_zx(word_zx(word n:byte):int32):int64):int32) =
           n /\
           val(word n:byte) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `n < 2 EXP 8 /\ n < 2 EXP 32 /\ n < 2 EXP 64`
   (fun th -> SIMP_TAC[th; MOD_LT]) THEN
  UNDISCH_TAC `n < 256` THEN ARITH_TAC);;

let S2N_SG_RECV_VERSION = prove
 (`!v:byte.
     val(word_zx(word_zx(word_and (word_zx(word_zx v:int64):int32)
                                  (word 255):int32):int64):int32) = val v`,
  GEN_TAC THEN TRANS_TAC EQ_TRANS `val(word_zx(v:byte):int32)` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32] THEN
    MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `v:byte` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC]);;
let S2N_SG_RECV_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_SG_RECV_BIT01 = prove
 (`(bit 0 (word_zx(word 1:int64):int32) <=> T) /\
   (bit 0 (word_zx(word 0:int64):int32) <=> F)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let S2N_SG_RECV_BUF_NONZERO = prove
 (`!sp:int64.
     304 <= val(word_add sp (word 304))
     ==> ~(word_add sp (word 284) = word 0) /\
         ~(word_add sp (word 286) = word 0) /\
         ~(word_add sp (word 288) = word 0) /\
         ~(word_add sp (word 296) = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD;
                           DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!c. c < 2 EXP 64 ==> c MOD 2 EXP 64 = c` (fun th ->
    SIMP_TAC[th; ARITH_RULE `284 < 2 EXP 64 /\ 286 < 2 EXP 64 /\
                             288 < 2 EXP 64 /\ 296 < 2 EXP 64 /\
                             304 < 2 EXP 64`]) THENL
   [SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_ADD_CASES; ARITH_RULE `284 < 2 EXP 64 /\ 286 < 2 EXP 64 /\
                             288 < 2 EXP 64 /\ 296 < 2 EXP 64 /\
                             304 < 2 EXP 64`] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_SG_RECV_WORD_NE = prove
 (`!i k. i < k /\ k < 2 EXP 64
         ==> ~(val(word_sub (word i:int64) (word k)) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64]
  THEN SUBGOAL_THEN `i MOD 2 EXP 64 = i /\ k MOD 2 EXP 64 = k`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The slots after one more group G i of the client: the step of the         *)
(* definitions, the slots unchanged when no curve or hybrid group has        *)
(* the code, and the slot of the group recorded.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_MEM_SEQ = prove
 (`!(G:num->A) i x.
     MEM x (list_of_seq G (i + 1)) <=> MEM x (list_of_seq G i) \/ x = G i`,
  REWRITE_TAC[GSYM ADD1; list_of_seq; MEM_APPEND; MEM]);;

let S2N_SG_RECV_COND_TAC =
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[];;

let S2N_SG_RECV_CSLOT_STEP = prove
 (`!nc cp cid (G:num->int16) oldc i j.
     s2n_sg_curve_slot_gcc13_O2 nc cp cid (list_of_seq G (i + 1)) oldc j =
     if j < nc /\ cid j = G i /\ (!i'. i' < j ==> ~(cid i' = G i))
     then cp j
     else s2n_sg_curve_slot_gcc13_O2 nc cp cid (list_of_seq G i) oldc j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2;
              S2N_SG_RECV_MEM_SEQ] THEN
  ASM_CASES_TAC `(cid:num->int16) j = (G:num->int16) i` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `A <=> !i'. i' < j ==> ~((cid:num->int16) i' = (G:num->int16) i)` THEN
  ABBREV_TAC `M <=> MEM ((G:num->int16) i) (list_of_seq G i)` THEN
  S2N_SG_RECV_COND_TAC);;

let S2N_SG_RECV_KSLOT_STEP = prove
 (`!tls13 nc cid nk kg ka kid (G:num->int16) oldk i k.
     s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
       (list_of_seq G (i + 1)) oldk k =
     if k < nk /\ tls13 /\ ka k /\ kid k = G i /\
        (!j. j < nc ==> ~(cid j = G i)) /\
        (!k'. k' < k ==> ~(ka k' /\ kid k' = G i))
     then kg k
     else s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
            (list_of_seq G i) oldk k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sg_kem_slot_gcc13_O2; s2n_sg_kem_recorded_gcc13_O2;
              S2N_SG_RECV_MEM_SEQ] THEN
  ASM_CASES_TAC `(kid:num->int16) k = (G:num->int16) i` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `A <=> !k'. k' < k ==> ~((ka:num->bool) k' /\
                            (kid:num->int16) k' = (G:num->int16) i)` THEN
  ABBREV_TAC
   `B <=> !j. j < nc ==> ~((cid:num->int16) j = (G:num->int16) i)` THEN
  ABBREV_TAC `M <=> MEM ((G:num->int16) i) (list_of_seq G i)` THEN
  S2N_SG_RECV_COND_TAC);;

let S2N_SG_RECV_SLOTS_NIL = prove
 (`(!nc cp cid oldc j.
      s2n_sg_curve_slot_gcc13_O2 nc cp cid (list_of_seq (G:num->int16) 0)
        oldc j = oldc j) /\
   (!tls13 nc cid nk kg ka kid oldk k.
      s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
        (list_of_seq (G:num->int16) 0) oldk k = oldk k)`,
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_kem_slot_gcc13_O2;
              s2n_sg_curve_recorded_gcc13_O2; s2n_sg_kem_recorded_gcc13_O2;
              list_of_seq; MEM]);;

let S2N_SG_RECV_CSLOT_SAME = prove
 (`!nc cp cid (G:num->int16) oldc i.
     (!j. j < nc ==> ~(cid j = G i))
     ==> !j. s2n_sg_curve_slot_gcc13_O2 nc cp cid
               (list_of_seq G (i + 1)) oldc j =
             s2n_sg_curve_slot_gcc13_O2 nc cp cid (list_of_seq G i) oldc j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_SG_RECV_CSLOT_STEP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_SG_RECV_KSLOT_SAME = prove
 (`!tls13 nc cid nk kg ka kid (G:num->int16) oldk i.
     ~tls13 \/ (!k. k < nk ==> ~(ka k /\ kid k = G i))
     ==> !k. s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
               (list_of_seq G (i + 1)) oldk k =
             s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
               (list_of_seq G i) oldk k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[S2N_SG_RECV_KSLOT_STEP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_SG_RECV_KSLOT_MATCH = prove
 (`!tls13 nc cid nk kg ka kid (G:num->int16) oldk i m.
     tls13 /\ m < nk /\ ka m /\ kid m = G i /\
     (!j. j < nc ==> ~(cid j = G i)) /\
     (!k. k < m ==> ~(ka k /\ kid k = G i))
     ==> !k. s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
               (list_of_seq G (i + 1)) oldk k =
             if k = m then kg m
             else s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
                    (list_of_seq G i) oldk k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "nocurve") (LABEL_TAC "min")))))) THEN
  GEN_TAC THEN REWRITE_TAC[S2N_SG_RECV_KSLOT_STEP] THEN
  ASM_CASES_TAC `k:num = m` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  DISJ_CASES_TAC(ARITH_RULE `k < m \/ m < k \/ k = m:num`) THENL
   [USE_THEN "min" (fun th -> MP_TAC(MP (SPEC `k:num` th)
      (ASSUME `k < m`))) THEN
    REWRITE_TAC[ASSUME `(ka:num->bool) k`;
                ASSUME `(kid:num->int16) k = (G:num->int16) i`];
    FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) && free_in `kid:num->int16` (concl th) &&
           not(free_in `m:num` (concl th))
        then MP_TAC(MP (SPEC `m:num` th) (ASSUME `m < k`))
        else failwith "") THEN
      REWRITE_TAC[ASSUME `(ka:num->bool) m`;
                  ASSUME `(kid:num->int16) m = (G:num->int16) i`];
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The choice: the hybrid group chosen, the curve chosen as nested           *)
(* conditionals for a numeral count, and first indices.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_KEM_CHOICE = prove
 (`!nk kslot (ka:num->bool) k0.
     (s2n_sg_kem_choice_gcc13_O2 nk kslot ka = SOME k0 <=>
      k0 < nk /\ ~(kslot k0 = word 0) /\ ka k0 /\
      !i. i < k0 ==> ~(~(kslot i = word 0) /\ ka i)) /\
     (s2n_sg_kem_choice_gcc13_O2 nk kslot ka = NONE <=>
      !i. i < nk ==> ~(~(kslot i = word 0) /\ ka i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sg_kem_choice_gcc13_O2; S2N_SG_CHOICE_GCC13_O2_SOME] THEN
  CONJ_TAC THENL
   [EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < nk` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `i < k0` THEN UNDISCH_TAC `k0 < nk` THEN ARITH_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    MESON_TAC[]]);;

let S2N_SG_RECV_CURVE_CHOICE = prove
 (`(!cslot. s2n_sg_curve_choice_gcc13_O2 0 cslot = word 0) /\
   (!n cslot. s2n_sg_curve_choice_gcc13_O2 (SUC n) cslot =
              if ~(cslot 0 = word 0) then cslot 0
              else s2n_sg_curve_choice_gcc13_O2 n (\j. cslot(SUC j)))`,
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2; CONJUNCT1 LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(cslot:num->int64) 0 = word 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THENL
   [ALL_TAC;
    SUBGOAL_THEN `?j. j < SUC n /\ ~((cslot:num->int64) j = word 0)`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT_0]; ALL_TAC] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`\j. j < SUC n /\ ~((cslot:num->int64) j = word 0)`; `0`]
      S2N_SG_CHOICE_GCC13_O2_UNIQUE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[LT_0; CONJUNCT1 LT]] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `(?j. j < SUC n /\ ~((cslot:num->int64) j = word 0)) <=>
    (?j. j < n /\ ~(cslot(SUC j) = word 0))` SUBST1_TAC THENL
   [EQ_TAC THEN STRIP_TAC THENL
     [UNDISCH_TAC `~((cslot:num->int64) j = word 0)` THEN
      UNDISCH_TAC `j < SUC n` THEN
      STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
      ASM_REWRITE_TAC[LT_SUC] THEN REPEAT DISCH_TAC THEN
      EXISTS_TAC `n':num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[LT_SUC]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
  ABBREV_TAC `m = minimal j. j < n /\ ~((cslot:num->int64)(SUC j) = word 0)`
  THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min")) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\j. j < SUC n /\ ~((cslot:num->int64) j = word 0)`;
                 `SUC m`] S2N_SG_CHOICE_GCC13_O2_UNIQUE) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LT_SUC] THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
    USE_THEN "min" (MATCH_MP_TAC o SPEC `i:num`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;

(* The choice of the curve, as nested conditionals for a numeral count    *)
let rec S2N_SG_RECV_CURVE_CHOICE_CONV tm =
  match tm with
    Comb(Comb(Const("s2n_sg_curve_choice_gcc13_O2",_),n),c)
      when is_numeral n ->
      let k = dest_small_numeral n in
      if k = 0 then REWRITE_CONV[CONJUNCT1 S2N_SG_RECV_CURVE_CHOICE] tm
      else
        let th1 = AP_THM (AP_TERM (rator(rator tm)) (num_CONV n)) c in
        let th2 = TRANS th1
          (ISPECL [mk_small_numeral(k - 1); c]
             (CONJUNCT2 S2N_SG_RECV_CURVE_CHOICE)) in
        let th3 = CONV_RULE(RAND_CONV(DEPTH_CONV BETA_CONV THENC
                                      DEPTH_CONV NUM_SUC_CONV)) th2 in
        CONV_RULE(RAND_CONV(RAND_CONV S2N_SG_RECV_CURVE_CHOICE_CONV)) th3
  | _ -> failwith "S2N_SG_RECV_CURVE_CHOICE_CONV";;

let s2n_sg_recv_first = new_definition
 `s2n_sg_recv_first n (P:num->bool) =
    if ?i. i < n /\ P i then minimal i. i < n /\ P i else n`;;

let S2N_SG_RECV_FIRST = prove
 (`!n P. s2n_sg_recv_first n P <= n /\
         (!i. i < s2n_sg_recv_first n P ==> ~P i) /\
         (s2n_sg_recv_first n P < n ==> P(s2n_sg_recv_first n P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sg_recv_first] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o BETA_RULE o GEN_REWRITE_RULE I [MINIMAL]) THEN
    ABBREV_TAC `m = minimal i. i < n /\ (P:num->bool) i` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min")) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "min" (fun th -> MP_TAC(MP (SPEC `i:num` th)
        (ASSUME `i < m`))) THEN
      SUBGOAL_THEN `i < n` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `i < m` THEN UNDISCH_TAC `m < n` THEN ARITH_TAC;
      DISCH_THEN(K ALL_TAC) THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[LE_REFL; LT_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tables: the facts about the ECC and KEM preferences as one            *)
(* predicate of the state, which a frame that does not touch them keeps      *)
(* (KEEP_TAC removes it from a postcondition), and loops from head to        *)
(* head that may have no iterations (WHILE).                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_sg_recv_tables = new_definition
 `s2n_sg_recv_tables nc (carr:int64) (cp:num->int64) (cid:num->int16)
                     nk (garr:int64) (kg:num->int64) (kid:num->int16)
                     (kcv:num->int64) (kkm:num->int64) (knid:num->int32)
                     (s:armstate) <=>
    (!j. j < nc
         ==> read (memory :> bytes64(word_add carr (word(8 * j)))) s = cp j /\
             read (memory :> bytes16(cp j)) s = cid j) /\
    (!k. k < nk
         ==> read (memory :> bytes64(word_add garr (word(8 * k)))) s = kg k /\
             (~(kg k = word 0)
              ==> read (memory :> bytes16(word_add (kg k)
                         (word s2n_kem_group__iana_id))) s = kid k /\
                  read (memory :> bytes64(word_add (kg k)
                         (word s2n_kem_group__curve))) s = kcv k /\
                  read (memory :> bytes64(word_add (kg k)
                         (word s2n_kem_group__kem))) s = kkm k /\
                  (~(kcv k = word 0) /\ ~(kkm k = word 0)
                   ==> read (memory :> bytes32(word_add (kkm k)
                              (word s2n_kem__kem_nid))) s = knid k)))`;;

let S2N_SG_RECV_READ_KEEP = prove
 (`!(a:int64) s s'.
     (read (memory :> bytes(a,1)) s' = read (memory :> bytes(a,1)) s
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     (read (memory :> bytes(a,2)) s' = read (memory :> bytes(a,2)) s
      ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s) /\
     (read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
     (read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s)`,
  REWRITE_TAC[bytes8; bytes16; bytes32; bytes64; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

let S2N_SG_RECV_TABLES_KEEP = prove
 (`!nc carr cp cid nk garr kg kid kcv kkm knid
    (b1:int64) m1 (b2:int64) m2 (b3:int64) m3 (b4:int64) m4 s s'.
     (!a n. nonoverlapping (a,n) (b1,m1) /\ nonoverlapping (a,n) (b2,m2) /\
            nonoverlapping (a,n) (b3,m3) /\ nonoverlapping (a,n) (b4,m4)
            ==> read (memory :> bytes(a,n)) s' =
                read (memory :> bytes(a,n)) s) /\
     (!j. j < nc
          ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8))
                  [b1,m1; b2,m2; b3,m3; b4,m4] /\
              ALL (nonoverlapping (cp j,2)) [b1,m1; b2,m2; b3,m3; b4,m4]) /\
     (!k. k < nk
          ==> ALL (nonoverlapping (word_add garr (word(8 * k)),8))
                  [b1,m1; b2,m2; b3,m3; b4,m4] /\
              (~(kg k = word 0)
               ==> ALL (nonoverlapping (word_add (kg k)
                          (word s2n_kem_group__iana_id),24))
                       [b1,m1; b2,m2; b3,m3; b4,m4] /\
                   (~(kcv k = word 0) /\ ~(kkm k = word 0)
                    ==> ALL (nonoverlapping (word_add (kkm k)
                               (word s2n_kem__kem_nid),4))
                            [b1,m1; b2,m2; b3,m3; b4,m4]))) /\
     s2n_sg_recv_tables nc carr cp cid nk garr kg kid kcv kkm knid s
     ==> s2n_sg_recv_tables nc carr cp cid nk garr kg kid kcv kkm knid s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_sg_recv_tables; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "keep")
   (CONJUNCTS_THEN2 (LABEL_TAC "nj")
     (CONJUNCTS_THEN2 (LABEL_TAC "nk") (CONJUNCTS_THEN2
       (LABEL_TAC "tj") (LABEL_TAC "tk"))))) THEN
  let keep_tac =
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL S2N_SG_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 1 (CONJUNCTS(SPEC_ALL S2N_SG_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL S2N_SG_RECV_READ_KEEP))) ORELSE
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL S2N_SG_RECV_READ_KEEP))) in
  let rd_tac =
    W(fun (asl,w) ->
      let l = lhs w in
      SUBGOAL_THEN (mk_eq(l,vsubst [`s:armstate`,`s':armstate`] l))
       SUBST1_TAC THENL
       [keep_tac THEN USE_THEN "keep" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
        ALL_TAC]) in
  let inst lab x hyp =
    USE_THEN lab (fun th -> STRIP_ASSUME_TAC(MP (SPEC x th) (ASSUME hyp))) in
  let mp_last hyp =
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = hyp
      then STRIP_ASSUME_TAC(MP th (ASSUME hyp)) else failwith "") in
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    inst "nj" `j:num` `j < nc` THEN inst "tj" `j:num` `j < nc` THEN
    CONJ_TAC THEN rd_tac THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    inst "nk" `k:num` `k < nk` THEN inst "tk" `k:num` `k < nk` THEN
    CONJ_TAC THENL [rd_tac THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    mp_last `~((kg:num->int64) k = word 0)` THEN
    mp_last `~((kg:num->int64) k = word 0)` THEN
    REPEAT CONJ_TAC THEN TRY(rd_tac THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    DISCH_TAC THEN
    mp_last `~((kcv:num->int64) k = word 0) /\ ~((kkm:num->int64) k = word 0)`
    THEN mp_last
     `~((kcv:num->int64) k = word 0) /\ ~((kkm:num->int64) k = word 0)` THEN
    rd_tac THEN ASM_REWRITE_TAC[]]);;

let S2N_SG_RECV_SEQ_KEEPS = prove
 (`!(r1:armstate->armstate->bool) r2 (c:(armstate,V)component).
     (!s s'. r1 s s' ==> read c s' = read c s) /\
     (!s s'. r2 s s' ==> read c s' = read c s)
     ==> !s s'. (r1 ,, r2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_SG_RECV_MAYCHANGE_KEEP_TAC : tactic =
  fun (asl,w) ->
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th ->
      match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allg = lhand(lhand(concl pth)) in
    let allth = TAC_PROOF((asl,allg),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w);;

let rec S2N_SG_RECV_KEEPS_TAC g =
  ((MATCH_MP_TAC S2N_SG_RECV_SEQ_KEEPS THEN CONJ_TAC THEN
    S2N_SG_RECV_KEEPS_TAC) ORELSE
   (REPEAT GEN_TAC THEN DISCH_TAC THEN S2N_SG_RECV_MAYCHANGE_KEEP_TAC)) g;;

(* The memory outside the connection, the stack, the TLS block and the     *)
(* stuffer is kept by the frame c of the goal                              *)
let S2N_SG_RECV_FRAME_TAC =
  W(fun (asl,w) ->
    let c = rand w in
    let tm = list_mk_forall([`s:armstate`; `s':armstate`],
      mk_imp(list_mk_comb(c,[`s:armstate`; `s':armstate`]),
       `!a n. nonoverlapping (a,n) (conn:int64,4280) /\
              nonoverlapping (a,n) (stackpointer:int64,304) /\
              nonoverlapping (a,n) (tlsb:int64,36) /\
              nonoverlapping (a,n) (extension:int64,40)
              ==> read (memory :> bytes(a,n)) s' =
                  read (memory :> bytes(a,n)) s`)) in
    SUBGOAL_THEN tm (LABEL_TAC "frame") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC (list_mk_comb(c,[`s:armstate`; `s':armstate`])) THEN
      SPEC_TAC(`s':armstate`,`s':armstate`) THEN
      SPEC_TAC(`s:armstate`,`s:armstate`) THEN
      S2N_SG_RECV_KEEPS_TAC;
      ALL_TAC]);;

let S2N_SG_RECV_ENSURES_KEEP = prove
 (`!(P:armstate->bool) Q Q' C J.
     (!s s'. J s /\ C s s' ==> J s') /\ (!s. P s ==> J s) /\
     (!s. Q' s /\ J s ==> Q s) /\ ensures arm P Q' C
     ==> ensures arm P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN STRIP_TAC THEN
  X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:armstate`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;

let S2N_SG_RECV_WHILE = prove
 (`!k (P:num->armstate->bool) Q C.
     C ,, C = C /\
     (!i. i < k ==> ensures arm (P i) (P(i + 1)) C) /\
     ensures arm (P k) Q C
     ==> ensures arm (P 0) Q C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j <= k ==> ensures arm (P(k - j)) Q C`
   (MP_TAC o SPEC `k:num`) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SUB_0]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [UNDISCH_TAC `SUC j <= k` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(P:num->armstate->bool)(k - SUC j + 1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `SUC j <= k` THEN
      ARITH_TAC;
      SUBGOAL_THEN `k - SUC j + 1 = k - j` SUBST1_TAC THENL
       [UNDISCH_TAC `SUC j <= k` THEN ARITH_TAC; ASM_REWRITE_TAC[]]];
    REWRITE_TAC[SUB_REFL; LE_REFL]]);;

(* Carrying the tables: KEEP_TAC removes the conjunct of the tables from   *)
(* the postcondition of the goal, which the frame keeps ("keepJ")          *)
let S2N_SG_RECV_KEEP_TAC =
  let isj t = (try fst(dest_const(fst(strip_comb t))) = "s2n_sg_recv_tables"
               with Failure _ -> false) in
  W(fun (asl,w) ->
    let ensc,c = dest_comb w in
    let ensp,q = dest_comb ensc in
    let sv,body = dest_abs q in
    let cs = conjuncts body in
    let jt = find isj cs in
    let cs' = filter (not o isj) cs in
    let q' = mk_abs(sv,list_mk_conj cs') in
    let jl = mk_abs(sv,jt) in
    MATCH_MP_TAC S2N_SG_RECV_ENSURES_KEEP THEN
    EXISTS_TAC q' THEN EXISTS_TAC jl THEN
    REPEAT CONJ_TAC THENL
     [BETA_TAC THEN USE_THEN "keepJ" MATCH_ACCEPT_TAC;
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[s2n_sg_recv_tables] THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]);;

let S2N_SG_RECV_KEEPJ_TAC =
  let regs = `[conn:int64,4280; stackpointer:int64,304; tlsb:int64,36;
               extension:int64,40]` in
  let nj = `!j. j < nc
                ==> ALL (nonoverlapping (word_add carr (word(8 * j)),8))
                        [conn:int64,4280; stackpointer:int64,304;
                         tlsb:int64,36; extension:int64,40] /\
                    ALL (nonoverlapping ((cp:num->int64) j,2))
                        [conn:int64,4280; stackpointer:int64,304;
                         tlsb:int64,36; extension:int64,40]`
  and nk = `!k. k < nk
                ==> ALL (nonoverlapping (word_add garr (word(8 * k)),8))
                        [conn:int64,4280; stackpointer:int64,304;
                         tlsb:int64,36; extension:int64,40] /\
                    (~((kg:num->int64) k = word 0)
                     ==> ALL (nonoverlapping (word_add (kg k)
                               (word s2n_kem_group__iana_id),24))
                             [conn:int64,4280; stackpointer:int64,304;
                              tlsb:int64,36; extension:int64,40] /\
                         (~((kcv:num->int64) k = word 0) /\
                          ~((kkm:num->int64) k = word 0)
                          ==> ALL (nonoverlapping (word_add (kkm k)
                                    (word s2n_kem__kem_nid),4))
                                  [conn:int64,4280; stackpointer:int64,304;
                                   tlsb:int64,36; extension:int64,40]))` in
  let _ = regs in
  SUBGOAL_THEN nj (LABEL_TAC "nj") THENL
   [REWRITE_TAC[ALL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in `oldc:num->int64` (concl th)
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < nc`))
      else failwith "") THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN nk (LABEL_TAC "nk") THENL
   [REWRITE_TAC[ALL] THEN X_GEN_TAC `k':num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in `oldk:num->int64` (concl th)
      then MP_TAC(MP (SPEC `k':num` th) (ASSUME `k' < nk`))
      else failwith "") THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let c = rand w in
    let jt s = list_mk_comb(`s2n_sg_recv_tables`,
      [`nc:num`; `carr:int64`; `cp:num->int64`; `cid:num->int16`; `nk:num`;
       `garr:int64`; `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
       `kkm:num->int64`; `knid:num->int32`; s]) in
    let tm = list_mk_forall([`s:armstate`; `s':armstate`],
      mk_imp(mk_conj(jt `s:armstate`,
                     list_mk_comb(c,[`s:armstate`; `s':armstate`])),
             jt `s':armstate`)) in
    SUBGOAL_THEN tm (LABEL_TAC "keepJ") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`nc:num`; `carr:int64`; `cp:num->int64`; `cid:num->int16`; `nk:num`;
        `garr:int64`; `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
        `kkm:num->int64`; `knid:num->int32`;
        `conn:int64`; `4280`; `stackpointer:int64`; `304`; `tlsb:int64`;
        `36`; `extension:int64`; `40`; `s:armstate`; `s':armstate`]
       S2N_SG_RECV_TABLES_KEEP) THEN
      CONJ_TAC THENL
       [USE_THEN "frame" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* s2n_supported_groups_parse_count with the count of the decoder (its       *)
(* postcondition has the count under a quantifier).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_PARSE_COUNT_OK =
  let th =
    S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,body = strip_forall(concl th) in
  let hyp,ens = dest_imp body in
  let ensc,_ = dest_comb ens in
  let ensp,_ = dest_comb ensc in
  let extra =
   `~(count:int64 = word 0) /\ ~(extension:int64 = word 0) /\
    ~(LENGTH(l:byte list) < 2) /\
    s2n_get_supported_groups_count_gcc13_O2 l = SOME(k0,r0)`
  and post =
   `\s. read PC s = returnaddress /\
        read (memory :> bytes32(word_add extension (word 24))) s =
        word_add rc (word 2) /\
        read X0 s = word 0 /\
        read (memory :> bytes16 count) s = word k0`
  and frame =
   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [memory :> bytes(word_sub stackpointer (word 160),160)] ,,
    MAYCHANGE [memory :> bytes(count,2);
               memory :> bytes(word_add extension (word 24),4);
               memory :> bytes(tlsb,libs2n_tls_size)]` in
  let stmt =
    list_mk_forall(vs @ [`k0:num`; `r0:byte list`],
      mk_imp(mk_conj(hyp,extra),mk_comb(mk_comb(ensp,post),frame))) in
  prove(stmt,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th' ->
      MP_TAC(MP (SPECL vs th) (CONJUNCT1 th')) THEN
      STRIP_ASSUME_TAC(CONJUNCT2 th')) THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)) THEN
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k0:num`; `r0:byte list`] o
      check (is_forall o concl)) THEN
    REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The predicates of the proof: the facts that hold from the call of         *)
(* s2n_supported_groups_parse_count on, the invariant of the main loop       *)
(* (slots for the first i groups), after the main loop, in an iteration      *)
(* (after the ECC preferences, at the hybrid groups), and in the choice.     *)
(* ------------------------------------------------------------------------- *)

let s2n_sg_recv_pred n cs =
  parse_term
   ("\\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\\ " ^
    "read PC s = word(pc + " ^ string_of_int n ^ ") /\\ " ^
    String.concat " /\\ " cs);;

let s2n_sg_recv_q cs =
  parse_term ("\\s. " ^ String.concat " /\\ " cs);;

let s2n_sg_recv_inv v cs =
  parse_term ("\\" ^ v ^ " s. " ^ String.concat " /\\ " cs);;

(* The facts that hold from the call of s2n_supported_groups_parse_count  *)
(* to the end: the frame, the saved registers, the fields read and the    *)
(* tables.                                                                 *)

let s2n_sg_recv_common =
 ["read SP s = word_add stackpointer (word 160)";
  "read X20 s = conn";
  "read (memory :> bytes64 (word_add stackpointer (word 160))) s = x29_init";
  "read (memory :> bytes64 (word_add stackpointer (word 168))) s = " ^
  "returnaddress";
  "read (memory :> bytes64 (word_add stackpointer (word 176))) s = x19_init";
  "read (memory :> bytes64 (word_add stackpointer (word 184))) s = x20_init";
  "read (memory :> bytes64 (word_add stackpointer (word 192))) s = x21_init";
  "read (memory :> bytes64 (word_add stackpointer (word 200))) s = x22_init";
  "read (memory :> bytes64 (word_add conn (word 8))) s = config";
  "read (memory :> bytes64 (word_add conn (word 16))) s = override";
  "read (memory :> bytes8 (word_add conn (word 163))) s = actual";
  "read (memory :> bytes32 (word_add conn (word 92))) s = mode";
  "read (memory :> bytes8 (word_add conn (word 161))) s = cv";
  "read (memory :> bytes8 (word_add conn (word 162))) s = sv";
  "read (memory :> bytes64 (word_add config (word 96))) s = cpolicy";
  "read (memory :> bytes64 (word_add policy (word 40))) s = ep";
  "read (memory :> bytes64 (word_add policy (word 16))) s = kp";
  "read (memory :> bytes8 ep) s = word nc";
  "read (memory :> bytes64 (word_add ep (word 8))) s = carr";
  "read (memory :> bytes8 (word_add kp (word 16))) s = word nk";
  "read (memory :> bytes64 (word_add kp (word 24))) s = garr";
  "read (memory :> bytes64 extension) s = bdata";
  "read (memory :> bytes32 (word_add extension (word 8))) s = bsize";
  "read (memory :> bytes32 (word_add extension (word 28))) s = wc";
  "read (memory :> bytelist (word_add bdata (word (val (rc:int32))), " ^
  "val wc - val rc)) s = l";
  "read (memory :> bytes64 (word (pc + 1047856))) s = tga";
  "read (memory :> bytes64 (word (pc + 1047848))) s = mmf";
  "read (memory :> bytes64 (word (pc + 1048120))) s = word (pc + 1017552)";
  "read (memory :> bytes8 (word (pc + 1147304))) s = word 0";
  "read (memory :> bytes (ea,el)) s = ev"];;

let s2n_sg_recv_tables_tm =
  "s2n_sg_recv_tables nc carr cp cid nk garr kg kid kcv kkm knid s";;

(* The slots for the first i groups of the client (the prefix pre)        *)
let s2n_sg_recv_slots pre =
  map (fun j ->
    "read (memory :> bytes64 (word_add conn (word " ^
    string_of_int(616 + 8 * j) ^
    "))) s = s2n_sg_curve_slot_gcc13_O2 nc cp cid (" ^ pre ^ ") oldc " ^
    string_of_int j) (0--3) @
  map (fun j ->
    "read (memory :> bytes64 (word_add conn (word " ^
    string_of_int(872 + 8 * j) ^
    "))) s = s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid (" ^ pre ^
    ") oldk " ^ string_of_int j) (0--3);;

(* The registers and stack slots of the main loop                          *)
let s2n_sg_recv_loop_regs =
 ["read X21 s = word_add stackpointer (word 288)";
  "read X22 s = extension";
  "read X23 s = word_add stackpointer (word 286)";
  "read X24 s = word k";
  "read X25 s = word_add stackpointer (word 288)";
  "read (memory :> bytes64 (word_add stackpointer (word 208))) s = x23_init";
  "read (memory :> bytes64 (word_add stackpointer (word 216))) s = x24_init";
  "read (memory :> bytes64 (word_add stackpointer (word 224))) s = x25_init";
  "read (memory :> bytes64 (word_add stackpointer (word 232))) s = x26_init";
  "read (memory :> bytes64 (word_add stackpointer (word 240))) s = x27_init";
  "read (memory :> bytes64 (word_add stackpointer (word 248))) s = x28_init";
  "read (memory :> bytes64 (word_add stackpointer (word 264))) s = " ^
  "word_add stackpointer (word 296)"];;

let s2n_sg_recv_INV =
  s2n_sg_recv_inv "i"
   (s2n_sg_recv_common @ s2n_sg_recv_loop_regs @
    ["read X19 s = word i";
     "read (memory :> bytes32 (word_add extension (word 24))) s = " ^
     "word(val rc + 2 + 2 * i)"] @
    s2n_sg_recv_slots "list_of_seq (G:num->int16) i" @
    [s2n_sg_recv_tables_tm]);;

let s2n_sg_recv_saved2326 =
 ["read (memory :> bytes64 (word_add stackpointer (word 208))) s = x23_init";
  "read (memory :> bytes64 (word_add stackpointer (word 216))) s = x24_init";
  "read (memory :> bytes64 (word_add stackpointer (word 224))) s = x25_init";
  "read (memory :> bytes64 (word_add stackpointer (word 232))) s = x26_init"];;

let s2n_sg_recv_cursor n =
  "read (memory :> bytes32 (word_add extension (word 24))) s = " ^
  "word(val rc + 2 + 2 * " ^ n ^ ")";;

let s2n_sg_recv_fslots =
  map (fun j ->
    "read (memory :> bytes64 (word_add conn (word " ^
    string_of_int(616 + 8 * j) ^
    "))) s = cslotF " ^ string_of_int j) (0--3) @
  map (fun j ->
    "read (memory :> bytes64 (word_add conn (word " ^
    string_of_int(872 + 8 * j) ^
    "))) s = kslotF " ^ string_of_int j) (0--3);;

let s2n_sg_recv_cleared =
 ["read (memory :> bytes64 (word_add conn (word 600))) s = word 0";
  "read (memory :> bytes64 (word_add conn (word 664))) s = word 0";
  "read (memory :> bytes64 (word_add conn (word 672))) s = word 0";
  "read (memory :> bytes64 (word_add conn (word 752))) s = word 0"];;

(* At 0x43e10, after the main loop *)
let s2n_sg_recv_AFTER =
  s2n_sg_recv_q
   (s2n_sg_recv_common @ s2n_sg_recv_saved2326 @
    ["read X25 s = word_add stackpointer (word 288)";
     "read X27 s = x27_init"; "read X28 s = x28_init";
     s2n_sg_recv_cursor "k"] @
    s2n_sg_recv_slots "list_of_seq (G:num->int16) k" @
    [s2n_sg_recv_tables_tm]);;

(* After get_ecc_preferences in the main loop (0x43dc8) and at the start   *)
(* of the hybrid groups (0x43edc)                                         *)
let s2n_sg_recv_B1 extra =
  s2n_sg_recv_q
   (s2n_sg_recv_common @ s2n_sg_recv_loop_regs @
    ["read X19 s = word i";
     "read X27 s = word_zx ((G:num->int16) i)";
     s2n_sg_recv_cursor "(i + 1)"] @ extra @
    s2n_sg_recv_slots "list_of_seq (G:num->int16) i" @
    [s2n_sg_recv_tables_tm]);;

(* The loop over the hybrid groups for the group i, at 0x43f38 *)
let s2n_sg_recv_INV5 =
  s2n_sg_recv_inv "j"
   (s2n_sg_recv_common @ s2n_sg_recv_loop_regs @
    ["read X19 s = word i";
     "read X27 s = word_zx ((G:num->int16) i)";
     s2n_sg_recv_cursor "(i + 1)";
     "read X0 s = kp"; "read X28 s = word j";
     "read (memory :> bytes64 (word_add stackpointer (word 296))) s = kp"] @
    s2n_sg_recv_slots "list_of_seq (G:num->int16) i" @
    [s2n_sg_recv_tables_tm]);;

(* The choice: at the loop over the slots of the hybrid groups (0x43e68)  *)
let s2n_sg_recv_CH =
  s2n_sg_recv_inv "j"
   (s2n_sg_recv_common @ s2n_sg_recv_saved2326 @
    ["read X19 s = word j";
     "read X22 s = word_add conn (word 872)";
     "read X1 s = kp";
     "read (memory :> bytes64 (word_add stackpointer (word 288))) s = ep";
     "read (memory :> bytes64 (word_add stackpointer (word 296))) s = kp";
     "read X27 s = x27_init"; "read X28 s = x28_init";
     s2n_sg_recv_cursor "k"] @ s2n_sg_recv_cleared @ s2n_sg_recv_fslots @
    [s2n_sg_recv_tables_tm]);;

(* At the choice of the curve (0x43e90), when no hybrid group is chosen    *)
let s2n_sg_recv_KC =
  s2n_sg_recv_q
   (s2n_sg_recv_common @ s2n_sg_recv_saved2326 @
    ["read (memory :> bytes64 (word_add stackpointer (word 288))) s = ep";
     "read X27 s = x27_init"; "read X28 s = x28_init";
     s2n_sg_recv_cursor "k"] @ s2n_sg_recv_cleared @ s2n_sg_recv_fslots @
    ["s2n_sg_kem_choice_gcc13_O2 nk kslotF ka = NONE"]);;

(* The precondition at the loop head (pc offset n) and the target of a    *)
(* sequence from a loop invariant \j s. body                               *)
let s2n_sg_recv_wp n inv =
  let v,b = dest_abs inv in
  let sv,bb = dest_abs b in
  mk_abs(v,mk_abs(sv,
    mk_conj(`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
            mk_conj(mk_eq(`read PC s`,
                          mk_comb(`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc:num`
                                    (mk_small_numeral n))),
                    bb))));;
let s2n_sg_recv_at inv n =
  let v,b = dest_abs inv in vsubst [n,v] b;;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC of common.ml, stopping also at the given offsets (the         *)
(* ends of the parts of the proof).                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_SG_RECV_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_SG_RECV_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_SG_RECV_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n when mem n stops -> ALL_TAC gl
      | Some n ->
         (if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_SG_RECV_RUN_TAC: TLS variable")
              | None -> failwith "S2N_SG_RECV_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The simulation: the calls of the callees in the image, by their entry     *)
(* (the arguments read from the state s at the call), and the zero           *)
(* extensions of the counts k and nk.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_sg_recv_ex = S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_EXEC;;

let s2n_sg_recv_sim th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_sg_recv_ex, th);;

let S2N_SG_RECV_PCOUNT_TAC = s2n_sg_recv_sim S2N_SG_RECV_PARSE_COUNT_OK
  [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`; `rc:int32`;
   `wc:int32`; `l:byte list`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
   `k:num`; `SUB_LIST(2,LENGTH l - 2) (l:byte list)`];;

let S2N_SG_RECV_RU_TAC =
  s2n_sg_recv_sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
   `word(val(rc:int32) + 2 + 2 * i):int32`; `wc:int32`;
   `word_bytereverse((G:num->int16) i)`;
   `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SG_RECV_ECC_TAC = s2n_sg_recv_sim
  S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `read X1 s`; `config:int64`; `override:int64`;
   `cpolicy:int64`; `ep:int64`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SG_RECV_KEMP_TAC = s2n_sg_recv_sim
  S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `read X1 s`; `config:int64`; `override:int64`;
   `cpolicy:int64`; `kp:int64`; `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_SG_RECV_PQ_TAC = s2n_sg_recv_sim
  S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`pc:num`; `read X30 s`];;

let S2N_SG_RECV_VER_TAC = s2n_sg_recv_sim
  S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
   `pc:num`; `read X30 s`];;

let s2n_sg_recv_zx8nk =
  MP (SPEC `nk:num` S2N_SG_RECV_ZX8) (ASSUME `nk < 256`);;

let s2n_sg_recv_zx16k =
  MP (SPEC `k:num` S2N_SG_RECV_ZX16)
     (MP (ARITH_RULE `k < 32768 ==> k < 65536`) (ASSUME `k < 32768`));;

(* S2N_PC_TAC with the numeral words of the branch condition evaluated     *)

let S2N_SG_RECV_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV))) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The search of the curves for the group i, unrolled for each count nc:     *)
(* the facts of the tables at the indices, the comparisons, and the          *)
(* first match or none.                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_INST_CP_TAC n =
  if n = 0 then ALL_TAC else
  FIRST_ASSUM(fun th ->
    if fst(strip_comb(concl th)) = `s2n_sg_recv_tables` &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT1(REWRITE_RULE[s2n_sg_recv_tables] th) in
     MAP_EVERY (fun j ->
       let jt = mk_small_numeral j in
       let lt = ARITH_RULE(mk_comb(mk_comb(`(<):num->num->bool`,jt),
                                   mk_small_numeral n)) in
       STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (REWRITE_RULE[WORD_ADD_0]
          (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (MP (SPEC jt th') lt)))))
     (0--(n-1))
    else failwith "S2N_SG_RECV_INST_CP_TAC");;

let S2N_SG_RECV_RUN2_TAC =
  let run2 = S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex, [], [0x43e04; 0x43edc])
  and pcres = S2N_PC_TAC[S2N_SG_RECV_CMP16] in
  run2 THEN TRY(pcres THEN run2 THEN TRY(pcres THEN run2 THEN
    TRY(pcres THEN run2 THEN TRY(pcres THEN run2))));;

let S2N_SG_RECV_NC_SPLIT_TAC =
  MP_TAC(ARITH_RULE
   `nc <= 4 ==> nc = 0 \/ nc = 1 \/ nc = 2 \/ nc = 3 \/ nc = 4`)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC;;

let S2N_SG_RECV_CONTRA_TAC n =
  FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`] THEN
  (if n = 0 then REWRITE_TAC[CONJUNCT1 LT]
   else CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_SG_RECV_SLOTS_STEP_TAC =
  REWRITE_TAC[WORD_ADD; S2N_SG_RECV_CSLOT_STEP; S2N_SG_RECV_KSLOT_STEP] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];;

let S2N_SG_RECV_MATCH_PATH_TAC n =
  ENSURES_INIT_TAC "s0" THEN S2N_SG_RECV_INST_CP_TAC n THEN
  S2N_SG_RECV_RUN2_TAC THEN S2N_FINAL_TAC THEN S2N_SG_RECV_SLOTS_STEP_TAC;;

let rec S2N_SG_RECV_CURVE_CASES_TAC n j =
  if j = n then S2N_SG_RECV_CONTRA_TAC n
  else
    ASM_CASES_TAC (subst [mk_small_numeral j,`j:num`]
      `(cid:num->int16) j = (G:num->int16) i`) THENL
     [S2N_SG_RECV_MATCH_PATH_TAC n; S2N_SG_RECV_CURVE_CASES_TAC n (j + 1)];;

let S2N_SG_RECV_NOMATCH_TAC n =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(dest_neg(concl th)))) THEN
  (if n = 0 then DISCH_THEN(K ALL_TAC) else
   REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`] THEN
   CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN STRIP_TAC) THEN
  S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_SG_RECV_INST_CP_TAC n THEN S2N_SG_RECV_RUN2_TAC THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The hybrid groups for the group i (TLS 1.3): an iteration of the          *)
(* search for each index, without a match (the cases of the                  *)
(* availability) or with it, and the loop up to the first match.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_MP_COND_TAC hyp =
  SUBGOAL_THEN hyp (fun hth ->
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = hyp
      then STRIP_ASSUME_TAC(MP th hth) else failwith "")) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC];;

let S2N_SG_RECV_LT_RULE t =
  if is_numeral(rand t) then EQT_ELIM(NUM_REDUCE_CONV t) else ASSUME t;;

let S2N_SG_RECV_INST_KG_TAC j =
  let jt = mk_small_numeral j in
  let mp th = let th1 = SPEC jt th in
              MP th1 (S2N_SG_RECV_LT_RULE(lhand(concl th1))) in
  FIRST_ASSUM(fun th ->
    if fst(strip_comb(concl th)) = `s2n_sg_recv_tables` &&
       free_in `s0:armstate` (concl th) then
     let th' = CONJUNCT2(REWRITE_RULE[s2n_sg_recv_tables] th) in
     STRIP_ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_RED_CONV)
      (REWRITE_RULE[WORD_ADD_0]
        (CONV_RULE(DEPTH_CONV NUM_RED_CONV)(mp th'))))
    else failwith "S2N_SG_RECV_INST_KG_TAC") THEN
  USE_THEN "nk" (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[ALL] (mp th)));;

let S2N_SG_RECV_RUN5_TAC j =
  let kga = s2n_sg_recv_sim
    S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (map (fun t -> subst [mk_small_numeral j,`j:num`] t)
    [`(kg:num->int64) j`; `(kcv:num->int64) j`; `(kkm:num->int64) j`;
     `(knid:num->int32) j`; `pc:num`; `read X30 s`; `read SP s`]) in
  let run = S2N_SG_RECV_RUN_TAC
    (s2n_sg_recv_ex, [layout "s2n_kem_group_is_available", kga],
     [0x43e04; 0x43f38])
  and pcres = S2N_SG_RECV_PC_TAC[S2N_SG_RECV_BIT01; S2N_SG_RECV_CMP16;
                                 s2n_sg_recv_zx8nk] in
  ARM_STEPS_TAC s2n_sg_recv_ex [1] THEN run THEN
  TRY(pcres THEN run THEN TRY(pcres THEN run THEN TRY(pcres THEN run)));;

(* An iteration without a match at j: the cases of the availability       *)
let S2N_SG_RECV_KEM_NOMATCH_ITER_TAC j final =
  let jt = mk_small_numeral j in
  let sub t = subst [jt,`j:num`] t in
  let path = S2N_SG_RECV_RUN5_TAC j THEN final in
  ENSURES_INIT_TAC "s0" THEN S2N_SG_RECV_INST_KG_TAC j THEN
  ASM_CASES_TAC (sub `(kg:num->int64) j = word 0`) THENL
   [path;
    S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
    S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
    ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
     [path;
      ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
       [path;
        S2N_SG_RECV_MP_COND_TAC
         (sub `~((kcv:num->int64) j = word 0) /\
               ~((kkm:num->int64) j = word 0)`)
        THEN S2N_SG_RECV_MP_COND_TAC
         (sub `~((kcv:num->int64) j = word 0) /\
               ~((kkm:num->int64) j = word 0)`)
        THEN ASM_CASES_TAC (sub `(knid:num->int32) j = word 0`) THENL
         [path;
          SUBGOAL_THEN (sub `~((kid:num->int16) j = (G:num->int16) i)`)
           ASSUME_TAC THENL
           [FIRST_X_ASSUM(MP_TAC o check (fun th ->
              concl th = sub `~((ka:num->bool) j /\
                                (kid:num->int16) j = (G:num->int16) i)`)) THEN
            EXPAND_TAC "ka" THEN
            REWRITE_TAC[s2n_sg_kem_available_gcc13_O2] THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          path]]]];;

let S2N_SG_RECV_KEM_MATCH_ITER_TAC j final =
  let jt = mk_small_numeral j in
  let sub t = subst [jt,`j:num`] t in
  ENSURES_INIT_TAC "s0" THEN S2N_SG_RECV_INST_KG_TAC j THEN
  SUBGOAL_THEN (sub `~((kg:num->int64) j = word 0) /\
                     ~((kcv:num->int64) j = word 0) /\
                     ~((kkm:num->int64) j = word 0) /\
                     ~((knid:num->int32) j = word 0)`) STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC (sub `(ka:num->bool) j`) THEN EXPAND_TAC "ka" THEN
    REWRITE_TAC[s2n_sg_kem_available_gcc13_O2];
    ALL_TAC] THEN
  S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
  S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
  S2N_SG_RECV_MP_COND_TAC
   (sub `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)`)
  THEN S2N_SG_RECV_MP_COND_TAC
   (sub `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)`)
  THEN S2N_SG_RECV_RUN5_TAC j THEN final;;

let S2N_SG_RECV_NK_SPLIT_TAC =
  MP_TAC(ARITH_RULE
   `nk <= 4 ==> nk = 0 \/ nk = 1 \/ nk = 2 \/ nk = 3 \/ nk = 4`)
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC;;

let S2N_SG_RECV_LOOP5_TAC =
  let pm = `\k. (ka:num->bool) k /\ (kid:num->int16) k = (G:num->int16) i` in
  let wp5 = s2n_sg_recv_wp 0x43f38 s2n_sg_recv_INV5 in
  let final_same =
    S2N_FINAL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
    ASM_SIMP_TAC[S2N_SG_RECV_CSLOT_SAME; S2N_SG_RECV_KSLOT_SAME]
  and final_match j =
    S2N_FINAL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
    ASM_SIMP_TAC[S2N_SG_RECV_CSLOT_SAME;
                 INST [mk_small_numeral j,`m:num`]
                  (SPEC_ALL S2N_SG_RECV_KSLOT_MATCH)] THEN
    CONV_TAC NUM_REDUCE_CONV in
  ABBREV_TAC(mk_eq(`m5:num`,list_mk_comb(`s2n_sg_recv_first`,[`nk:num`; pm])))
  THEN
  MP_TAC(BETA_RULE(ISPECL [`nk:num`; pm] S2N_SG_RECV_FIRST)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kmin") ASSUME_TAC)) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`if m5 < nk then m5 else nk - 1`; wp5]
    S2N_SG_RECV_WHILE)) THEN
  CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; CONJ_TAC] THENL
   [(* Iterations without a match *)
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < m5 /\ j + 1 < nk` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j < (if m5 < nk then m5 else nk - 1)`;
                             `m5 <= nk`; `~(nk = 0)`] THEN
      COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "kmin" (fun th -> ASSUME_TAC(MP (SPEC `j:num` th)
      (ASSUME `j < m5`))) THEN
    SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j + 1 < nk`; `nk <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    S2N_SG_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THENL
     (map (fun j ->
        let sub t = subst [mk_small_numeral j,`j:num`] t in
        SUBGOAL_THEN (sub `j < nk`) ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          (concl(CONV_RULE NUM_REDUCE_CONV (ASSUME (sub `j + 1 < nk`))))
          ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         (concl(CONV_RULE NUM_REDUCE_CONV (ASSUME (sub `~(nk <= j + 1)`))))
          ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        S2N_SG_RECV_KEM_NOMATCH_ITER_TAC j
          (S2N_FINAL_TAC THEN CONV_TAC NUM_REDUCE_CONV)) (0--2));
    (* The last iteration *)
    ASM_CASES_TAC `m5 < nk` THEN ASM_REWRITE_TAC[] THENL
     [(* The match at m5 *)
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `m5 < nk`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `m5 = 0 \/ m5 = 1 \/ m5 = 2 \/ m5 = 3` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`m5 < nk`; `nk <= 4`] THEN ARITH_TAC;
        ALL_TAC] THEN
      STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
       (map (fun j -> S2N_SG_RECV_KEM_MATCH_ITER_TAC j (final_match j))
         (0--3));
      (* No match: the iteration at nk - 1 *)
      SUBGOAL_THEN `m5:num = nk` ASSUME_TAC THENL
       [UNDISCH_TAC `m5 <= nk` THEN UNDISCH_TAC `~(m5 < nk)` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `!k. k < nk ==> ~((ka:num->bool) k /\
                                     (kid:num->int16) k = (G:num->int16) i)`
      ASSUME_TAC THENL
       [USE_THEN "kmin" (fun th ->
          ACCEPT_TAC(REWRITE_RULE[ASSUME `m5:num = nk`] th));
        ALL_TAC] THEN
      S2N_SG_RECV_NK_SPLIT_TAC THEN CONV_TAC NUM_REDUCE_CONV THENL
       (map (fun n ->
          let j = n - 1 in
          let sub t = subst [mk_small_numeral j,`j:num`] t in
          let _ = sub in
          FIRST_ASSUM(fun th -> if is_forall(concl th) &&
            free_in `ka:num->bool` (concl th) &&
            not(free_in `m5:num` (concl th)) &&
            is_imp(snd(dest_forall(concl th))) &&
            not(can (find_term (fun t -> is_const t &&
                       mem (fst(dest_const t)) ["read"; "nonoverlapping"]))
                    (concl th)) &&
            not(can (find_term ((=) `oldk:num->int64`)) (concl th))
            then
              let th1 = SPEC (mk_small_numeral j) th in
              ASSUME_TAC(MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))))
            else failwith "") THEN
          S2N_SG_RECV_KEM_NOMATCH_ITER_TAC j final_same) (1--4))]];;

(* ------------------------------------------------------------------------- *)
(* The main loop: no groups (k = 0), the entry, the back edge and the exit.  *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_K0_TAC =
  S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex,
   [layout "s2n_supported_groups_parse_count", S2N_SG_RECV_PCOUNT_TAC],
   [0x43e10]) THEN
  S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[S2N_SG_RECV_SLOTS_NIL; S2N_SG_RECV_CURSOR_0; WORD_ADD_0];;

let S2N_SG_RECV_ENTRY_TAC =
  let run = S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex,
    [layout "s2n_supported_groups_parse_count", S2N_SG_RECV_PCOUNT_TAC],
    [0x43d90]) in
  S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  run THEN S2N_PC_TAC[s2n_sg_recv_zx16k] THEN run THEN
  S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[S2N_SG_RECV_SLOTS_NIL; S2N_SG_RECV_CURSOR_0;
                  s2n_sg_recv_zx16k];;

let S2N_SG_RECV_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN S2N_SG_RECV_KEEP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`i:num`; `k:num`] S2N_SG_RECV_WORD_NE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `k < 32768` THEN UNDISCH_TAC `i < k` THEN ARITH_TAC;
    DISCH_TAC] THEN
  ARM_STEPS_TAC s2n_sg_recv_ex (1--2) THEN S2N_FINAL_TAC;;

let S2N_SG_RECV_EXIT_TAC =
  S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC s2n_sg_recv_ex (1--3) THEN S2N_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* An iteration of the main loop for the group i: its code G i read by       *)
(* s2n_stuffer_read_uint16 and the ECC preferences (SEG1), the search of     *)
(* the curves (SEG2), and if no curve has the code, the hybrid groups        *)
(* (SEG3).                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_GROUP_FACT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `l:byte list` &&
         free_in s (concl th)
      then MP_TAC(MATCH_MP S2N_SG_RECV_GROUP_WORD
             (CONJ th (ASSUME
               `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)`)))
      else failwith "") THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_SG_RECV_SEG1_TAC =
  let ru_post =
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_BYTEREVERSE_BYTEREVERSE;
                                S2N_SG_RECV_CURSOR_STEP]) in
  S2N_SG_RECV_KEEP_TAC THEN
  SUBGOAL_THEN `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)` ASSUME_TAC
  THENL
   [MAP_EVERY UNDISCH_TAC
     [`i < k`; `2 + 2 * k <= LENGTH(l:byte list)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) <= val(wc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word(val(rc:int32) + 2 + 2 * i):int32) <= val(wc:int32) /\
    ~(val wc < val(word(val(rc:int32) + 2 + 2 * i):int32) + 2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(word(val(rc:int32) + 2 + 2 * i):int32) =
                  val rc + 2 + 2 * i` SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)` THEN
      ARITH_TAC;
      UNDISCH_TAC `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `G:num->int16`
    then ASSUME_TAC(BETA_RULE(AP_THM th `i:num`)) else failwith "") THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex,
   [layout "s2n_stuffer_read_uint16",
    (fun n -> S2N_SG_RECV_GROUP_FACT_TAC THEN S2N_SG_RECV_RU_TAC n THEN
              ru_post);
    layout "s2n_connection_get_ecc_preferences", S2N_SG_RECV_ECC_TAC],
   [0x43dc8]) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[S2N_SG_RECV_ZX_ZX16];;

let S2N_SG_RECV_SEG3_TAC =
  let run3 = S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex,
    [layout "s2n_pq_is_enabled", S2N_SG_RECV_PQ_TAC;
     layout "s2n_connection_get_protocol_version", S2N_SG_RECV_VER_TAC;
     layout "s2n_connection_get_kem_preferences", S2N_SG_RECV_KEMP_TAC],
    [0x43e04; 0x43f38])
  and ver = S2N_PC_TAC[S2N_SG_RECV_HI33; S2N_SG_RECV_VERSION] in
  let final =
    S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ADD] THEN
    ASM_SIMP_TAC[S2N_SG_RECV_CSLOT_SAME; S2N_SG_RECV_KSLOT_SAME;
                 CONJUNCT1 LT] in
  FIRST_ASSUM(fun th ->
    if is_neg(concl th) && is_exists(dest_neg(concl th)) then
      ASSUME_TAC(REWRITE_RULE[NOT_EXISTS_THM;
                              TAUT `~(a /\ b) <=> (a ==> ~b)`] th)
    else failwith "") THEN
  ASM_CASES_TAC `tls13:bool` THENL
   [ASM_CASES_TAC `nk = 0` THENL
     [ENSURES_INIT_TAC "s0" THEN run3 THEN ver THEN run3 THEN
      TRY(S2N_PC_TAC[s2n_sg_recv_zx8nk] THEN run3) THEN final;
      ENSURES_SEQUENCE_TAC `pc + 0x43f38`
        (s2n_sg_recv_at s2n_sg_recv_INV5 `0`) THEN
      CONJ_TAC THENL
       [S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
        run3 THEN ver THEN run3 THEN
        TRY(S2N_PC_TAC[s2n_sg_recv_zx8nk] THEN run3) THEN S2N_FINAL_TAC;
        S2N_SG_RECV_LOOP5_TAC]];
    ENSURES_INIT_TAC "s0" THEN run3 THEN ver THEN run3 THEN final];;

let S2N_SG_RECV_SEG2_TAC =
  ASM_CASES_TAC `?j. j < nc /\ (cid:num->int16) j = (G:num->int16) i` THENL
   [S2N_SG_RECV_NC_SPLIT_TAC THENL
     (map (fun n -> if n = 0 then S2N_SG_RECV_CONTRA_TAC 0
                    else S2N_SG_RECV_CURVE_CASES_TAC n 0) (0--4));
    ENSURES_SEQUENCE_TAC `pc + 0x43edc` (s2n_sg_recv_B1 []) THEN
    CONJ_TAC THENL
     [S2N_SG_RECV_NC_SPLIT_TAC THENL (map S2N_SG_RECV_NOMATCH_TAC (0--4));
      S2N_SG_RECV_SEG3_TAC]];;

let S2N_SG_RECV_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN S2N_SG_RECV_KEEP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x43dc8` (s2n_sg_recv_B1 ["read X0 s = ep"])
  THEN CONJ_TAC THENL [S2N_SG_RECV_SEG1_TAC; S2N_SG_RECV_SEG2_TAC];;
(* ------------------------------------------------------------------------- *)
(* The choice: the curve (from 0x43e90, a lemma of the proof used on         *)
(* both ways there), the slots of the hybrid groups up to the first one      *)
(* that is not NULL and is available.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_RUNC_TAC =
  let run = S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex, [], []) in
  run THEN TRY(S2N_PC_TAC[VAL_EQ_0] THEN run THEN
    TRY(S2N_PC_TAC[VAL_EQ_0] THEN run THEN
      TRY(S2N_PC_TAC[VAL_EQ_0] THEN run THEN
        TRY(S2N_PC_TAC[VAL_EQ_0] THEN run))));;

let S2N_SG_RECV_CC_PATH_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_SG_RECV_RUNC_TAC THEN S2N_FINAL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_SG_RECV_CURVE_CHOICE_CONV) THEN
  ASM_REWRITE_TAC[option_DISTINCT];;

let rec S2N_SG_RECV_CC_CASES_TAC n j =
  if j = n then S2N_SG_RECV_CC_PATH_TAC
  else
    ASM_CASES_TAC (subst [mk_small_numeral j,`j:num`]
      `(cslotF:num->int64) j = word 0`) THENL
     [S2N_SG_RECV_CC_CASES_TAC n (j + 1); S2N_SG_RECV_CC_PATH_TAC];;

let S2N_SG_RECV_CURVE_TAC =
  S2N_SG_RECV_NC_SPLIT_TAC THENL
   (map (fun n -> S2N_SG_RECV_CC_CASES_TAC n 0) (0--4));;

let S2N_SG_RECV_RUNCH_TAC stops j =
  let kga = s2n_sg_recv_sim
    S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   (map (fun t -> subst [mk_small_numeral j,`j:num`] t)
    [`(kg:num->int64) j`; `(kcv:num->int64) j`; `(kkm:num->int64) j`;
     `(knid:num->int32) j`; `pc:num`; `read X30 s`; `read SP s`])
  and ecc = S2N_SG_RECV_ECC_TAC and kemp = S2N_SG_RECV_KEMP_TAC in
  let run = S2N_SG_RECV_RUN_TAC (s2n_sg_recv_ex,
    [layout "s2n_kem_group_is_available", kga;
     layout "s2n_connection_get_ecc_preferences", ecc;
     layout "s2n_connection_get_kem_preferences", kemp], stops)
  and pcres =
    S2N_SG_RECV_PC_TAC[S2N_SG_RECV_BIT01; VAL_EQ_0; s2n_sg_recv_zx8nk] in
  run THEN TRY(pcres THEN run THEN TRY(pcres THEN run THEN
    TRY(pcres THEN run THEN TRY(pcres THEN run))));;

(* An iteration of the loop over the slots without a choice at j          *)
let S2N_SG_RECV_CH_NOCHOICE_ITER_TAC stops j final =
  let jt = mk_small_numeral j in
  let sub t = subst [jt,`j:num`] t in
  let path = ARM_STEPS_TAC s2n_sg_recv_ex [1] THEN
             S2N_SG_RECV_RUNCH_TAC stops j THEN
             final in
  ENSURES_INIT_TAC "s0" THEN
  USE_THEN "kslot" (fun th ->
    let th1 = SPEC jt th in
    DISJ_CASES_TAC(MP th1 (S2N_SG_RECV_LT_RULE(lhand(concl th1))))) THENL
   [path;
    ASM_CASES_TAC (sub `(kg:num->int64) j = word 0`) THENL
     [path;
      S2N_SG_RECV_INST_KG_TAC j THEN
      S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
      S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
      ASM_CASES_TAC (sub `(kcv:num->int64) j = word 0`) THENL
       [path;
        ASM_CASES_TAC (sub `(kkm:num->int64) j = word 0`) THENL
         [path;
          S2N_SG_RECV_MP_COND_TAC
           (sub `~((kcv:num->int64) j = word 0) /\
                 ~((kkm:num->int64) j = word 0)`) THEN
          S2N_SG_RECV_MP_COND_TAC
           (sub `~((kcv:num->int64) j = word 0) /\
                 ~((kkm:num->int64) j = word 0)`) THEN
          SUBGOAL_THEN (sub `(knid:num->int32) j = word 0`) ASSUME_TAC THENL
           [FIRST_X_ASSUM(MP_TAC o check (fun th ->
              concl th = sub `~(~((kslotF:num->int64) j = word 0) /\
                                (ka:num->bool) j)`)) THEN
            ASM_REWRITE_TAC[] THEN EXPAND_TAC "ka" THEN
            REWRITE_TAC[s2n_sg_kem_available_gcc13_O2] THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          path]]]];;

(* The chosen slot m: the available group kg m                             *)
let S2N_SG_RECV_CH_CHOSEN_TAC j final =
  let jt = mk_small_numeral j in
  let sub t = subst [jt,`j:num`] t in
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN (sub `(kslotF:num->int64) j = kg j`) ASSUME_TAC THENL
   [USE_THEN "kslot" (fun th ->
      let th1 = SPEC jt th in
      MP_TAC(MP th1 (S2N_SG_RECV_LT_RULE(lhand(concl th1))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (sub `~((kg:num->int64) j = word 0) /\
                     ~((kcv:num->int64) j = word 0) /\
                     ~((kkm:num->int64) j = word 0) /\
                     ~((knid:num->int32) j = word 0)`) STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC (sub `(ka:num->bool) j`) THEN EXPAND_TAC "ka" THEN
    REWRITE_TAC[s2n_sg_kem_available_gcc13_O2];
    ALL_TAC] THEN
  S2N_SG_RECV_INST_KG_TAC j THEN
  S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
  S2N_SG_RECV_MP_COND_TAC (sub `~((kg:num->int64) j = word 0)`) THEN
  S2N_SG_RECV_MP_COND_TAC
   (sub `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)`)
  THEN S2N_SG_RECV_MP_COND_TAC
   (sub `~((kcv:num->int64) j = word 0) /\ ~((kkm:num->int64) j = word 0)`)
  THEN ARM_STEPS_TAC s2n_sg_recv_ex [1] THEN
  S2N_SG_RECV_RUNCH_TAC [] j THEN final;;

let S2N_SG_RECV_CURVE_LEMMA_TAC curve_tac =
  W(fun (asl,w) ->
    let post = rand(rator w) and c = rand w in
    let pre = s2n_sg_recv_wp 0x43e90 (mk_abs(`j:num`,s2n_sg_recv_KC)) in
    let tm = mk_comb(mk_comb(mk_comb(rator(rator(rator w)),
                                     s2n_sg_recv_at pre `0`),post),c) in
    SUBGOAL_THEN tm (LABEL_TAC "curve") THENL [curve_tac; ALL_TAC]);;

let S2N_SG_RECV_KSLOT_TAC =
  SUBGOAL_THEN `!j. j < nk ==> (kslotF:num->int64) j = word 0 \/
                               kslotF j = (kg:num->int64) j`
  (LABEL_TAC "kslot") THENL
   [EXPAND_TAC "kslotF" THEN REWRITE_TAC[s2n_sg_kem_slot_gcc13_O2] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) && free_in `oldk:num->int64` (concl th)
      then MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < nk`))
      else failwith "") THEN
    MESON_TAC[];
    ALL_TAC];;

let S2N_SG_RECV_LOOP3_TAC =
  let pm3 = `\j. ~((kslotF:num->int64) j = word 0) /\ (ka:num->bool) j` in
  let wpch = s2n_sg_recv_wp 0x43e68 s2n_sg_recv_CH in
  let kc = s2n_sg_recv_KC in
  let final_nc =
    S2N_FINAL_TAC THEN CONV_TAC NUM_REDUCE_CONV in
  ABBREV_TAC(mk_eq(`m3:num`,list_mk_comb(`s2n_sg_recv_first`,[`nk:num`; pm3])))
  THEN
  MP_TAC(BETA_RULE(ISPECL [`nk:num`; pm3] S2N_SG_RECV_FIRST)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cmin") ASSUME_TAC)) THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`if m3 < nk then m3 else nk - 1`; wpch]
    S2N_SG_RECV_WHILE)) THEN
  CONJ_TAC THENL [MAYCHANGE_IDEMPOT_TAC; CONJ_TAC] THENL
   [(* Iterations without a choice *)
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < m3 /\ j + 1 < nk` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j < (if m3 < nk then m3 else nk - 1)`;
                             `m3 <= nk`; `~(nk = 0)`] THEN
      COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "cmin" (fun th -> ASSUME_TAC(MP (SPEC `j:num` th)
      (ASSUME `j < m3`))) THEN
    SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j + 1 < nk`; `nk <= 4`] THEN ARITH_TAC;
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    S2N_SG_RECV_KEEP_TAC THEN CONV_TAC NUM_REDUCE_CONV THENL
     (map (fun j ->
        let sub t = subst [mk_small_numeral j,`j:num`] t in
        SUBGOAL_THEN (sub `j < nk`) ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          (concl(CONV_RULE NUM_REDUCE_CONV (ASSUME (sub `j + 1 < nk`))))
          ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          (concl(CONV_RULE NUM_REDUCE_CONV (ASSUME (sub `~(nk <= j + 1)`))))
          ASSUME_TAC THENL
         [UNDISCH_TAC (sub `j + 1 < nk`) THEN ARITH_TAC; ALL_TAC] THEN
        S2N_SG_RECV_CH_NOCHOICE_ITER_TAC [0x43e68; 0x43e90] j final_nc)
      (0--2));
    (* The last iteration *)
    ASM_CASES_TAC `m3 < nk` THEN ASM_REWRITE_TAC[] THENL
     [(* The slot m3 is chosen *)
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `m3 < nk`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `s2n_sg_kem_choice_gcc13_O2 nk kslotF ka = SOME m3`
      ASSUME_TAC THENL
       [REWRITE_TAC[S2N_SG_RECV_KEM_CHOICE] THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cmin" ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `m3 = 0 \/ m3 = 1 \/ m3 = 2 \/ m3 = 3` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`m3 < nk`; `nk <= 4`] THEN ARITH_TAC;
        ALL_TAC] THEN
      STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
       (map (fun j -> S2N_SG_RECV_CH_CHOSEN_TAC j
          (S2N_FINAL_TAC THEN
           ASM_REWRITE_TAC[option_INJ; option_DISTINCT; FORALL_UNWIND_THM1]))
        (0--3));
      (* No slot is chosen: the iteration at nk - 1, then the curve *)
      SUBGOAL_THEN `m3:num = nk` ASSUME_TAC THENL
       [UNDISCH_TAC `m3 <= nk` THEN UNDISCH_TAC `~(m3 < nk)` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `!j. j < nk ==> ~(~((kslotF:num->int64) j = word 0) /\
                                     (ka:num->bool) j)` ASSUME_TAC THENL
       [USE_THEN "cmin" (fun th ->
          ACCEPT_TAC(REWRITE_RULE[ASSUME `m3:num = nk`] th));
        ALL_TAC] THEN
      SUBGOAL_THEN `s2n_sg_kem_choice_gcc13_O2 nk kslotF ka = NONE`
      ASSUME_TAC THENL
       [REWRITE_TAC[S2N_SG_RECV_KEM_CHOICE] THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x43e90` kc THEN CONJ_TAC THENL
       [S2N_SG_RECV_NK_SPLIT_TAC THEN CONV_TAC NUM_REDUCE_CONV THENL
         (map (fun n ->
            let j = n - 1 in
            FIRST_ASSUM(fun th -> if is_forall(concl th) &&
              free_in `kslotF:num->int64` (concl th) &&
              free_in `ka:num->bool` (concl th) &&
              not(free_in `m3:num` (concl th)) &&
              not(free_in `kg:num->int64` (concl th))
              then
                let th1 = SPEC (mk_small_numeral j) th in
                ASSUME_TAC(MP th1
                  (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))))
              else failwith "") THEN
            S2N_SG_RECV_CH_NOCHOICE_ITER_TAC [0x43e90] j final_nc)
          (1--4));
        USE_THEN "curve" ACCEPT_TAC]]];;

let S2N_SG_RECV_PART2_TAC curve_tac =
  let kc = s2n_sg_recv_KC in
  ABBREV_TAC `cslotF = s2n_sg_curve_slot_gcc13_O2 nc cp cid
                         (list_of_seq (G:num->int16) k) oldc` THEN
  ABBREV_TAC `kslotF = s2n_sg_kem_slot_gcc13_O2 tls13 nc cid nk kg ka kid
                         (list_of_seq (G:num->int16) k) oldk` THEN
  S2N_SG_RECV_KSLOT_TAC THEN S2N_SG_RECV_CURVE_LEMMA_TAC curve_tac THEN
  ASM_CASES_TAC `nk = 0` THENL
   [ENSURES_SEQUENCE_TAC `pc + 0x43e90` kc THEN CONJ_TAC THENL
     [ENSURES_INIT_TAC "s0" THEN S2N_SG_RECV_RUNCH_TAC [0x43e90] 0 THEN
      S2N_FINAL_TAC THEN
      ASM_REWRITE_TAC[S2N_SG_RECV_KEM_CHOICE; CONJUNCT1 LT];
      USE_THEN "curve" ACCEPT_TAC];
    ENSURES_SEQUENCE_TAC `pc + 0x43e68` (s2n_sg_recv_at s2n_sg_recv_CH `0`)
    THEN CONJ_TAC THENL
     [S2N_SG_RECV_KEEP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      S2N_SG_RECV_RUNCH_TAC [0x43e68] 0 THEN
      TRY(S2N_SG_RECV_PC_TAC[GSYM VAL_EQ_0; s2n_sg_recv_zx8nk] THEN
          S2N_SG_RECV_RUNCH_TAC [0x43e68] 0) THEN
      S2N_FINAL_TAC;
      S2N_SG_RECV_LOOP3_TAC]];;

(* ------------------------------------------------------------------------- *)
(* The NULL tests, the extension ignored, and the errors of                  *)
(* s2n_connection_get_ecc_preferences.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_PRESERVED_TAC =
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
  ENSURES_PRESERVED_TAC "x27_init" `X27` THEN
  ENSURES_PRESERVED_TAC "x28_init" `X28`;;

let S2N_SG_RECV_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let s2n_sg_recv_cs_tac = S2N_CALCULATE_STACKTRACE_TAC s2n_sg_recv_ex;;

(* A NULL conn or extension: the error reports                             *)
let S2N_SG_RECV_NULL_TAC =
  STRIP_TAC THEN S2N_SG_RECV_PRESERVED_TAC THEN S2N_SG_RECV_VALS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RUN_TAC (s2n_sg_recv_ex, [layout "s2n_calculate_stacktrace",
                    (fun k -> s2n_sg_recv_cs_tac [`pc:num`; `read X30 s`] k)])
  THEN S2N_FINAL_TAC;;

(* The extension ignored: s2n_supported_groups_parse_count fails           *)
let S2N_SG_RECV_IGNORED_TAC =
  let pc0 = s2n_sg_recv_sim
    S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`; `rc:int32`;
     `wc:int32`; `l:byte list`; `pc:num`; `read X30 s`; `read SP s`;
     `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  STRIP_TAC THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_SG_RECV_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I
    [CONJUNCT1(SPEC `l:byte list` S2N_SG_RECV_DECODERS)] o check (fun th ->
      is_eq(concl th) && rand(concl th) = `NONE:(int16 list#byte list)option`))
  THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THENL
   [ALL_TAC;
    SUBGOAL_THEN `s2n_get_supported_groups_count_gcc13_O2 l = NONE`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[];
      ALL_TAC]] THEN
  S2N_SG_RECV_PRESERVED_TAC THEN S2N_SG_RECV_VALS_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_RUN_TAC (s2n_sg_recv_ex,
    [layout "s2n_supported_groups_parse_count", pc0]) THEN
  S2N_FINAL_TAC;;

(* No configuration, no policy or no ECC preferences: the error of          *)
(* s2n_connection_get_ecc_preferences, at once (no groups) or after the     *)
(* first group is read                                                      *)
let S2N_SG_RECV_ERR_TAC =
  let ru0 = s2n_sg_recv_sim
    S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`extension:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
     `word_add rc (word 2):int32`; `wc:int32`;
     `read (memory :> bytes16(word_add bdata
        (word(val(word_add rc (word 2):int32))))) s`;
     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let run = S2N_RUN_TAC (s2n_sg_recv_ex,
    [layout "s2n_supported_groups_parse_count", S2N_SG_RECV_PCOUNT_TAC;
     layout "s2n_stuffer_read_uint16", ru0;
     layout "s2n_connection_get_ecc_preferences", S2N_SG_RECV_ECC_TAC]) in
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_SG_RECV_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`gs:int16 list`; `r:byte list`]
    (CONJUNCT2(SPEC `l:byte list` S2N_SG_RECV_DECODERS))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `k = LENGTH(gs:int16 list)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SG_RECV_COUNT_BOUND o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `s2n_get_supported_groups_count_gcc13_O2`))
        (lhs(concl th)))) THEN
  SUBGOAL_THEN `~(LENGTH(l:byte list) < 2)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 + 2 * k <= LENGTH(l:byte list)` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_SG_RECV_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_SG_RECV_BYTELIST_LENGTH))
  THEN
  S2N_SG_RECV_PRESERVED_TAC THEN S2N_SG_RECV_VALS_TAC THEN
  ASM_CASES_TAC `k = 0` THENL
   [ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC;
    SUBGOAL_THEN `val(word_add rc (word 2):int32) <= val(wc:int32) /\
                  ~(val wc < val(word_add rc (word 2):int32) + 2)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `val(word_add rc (word 2):int32) = val rc + 2`
       SUBST1_TAC THENL
       [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
        CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        MAP_EVERY UNDISCH_TAC
         [`2 + 2 * k <= LENGTH(l:byte list)`;
          `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
          `val(rc:int32) <= val(wc:int32)`] THEN
        ARITH_TAC;
        MAP_EVERY UNDISCH_TAC
         [`~(k = 0)`; `2 + 2 * k <= LENGTH(l:byte list)`;
          `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
          `val(rc:int32) <= val(wc:int32)`] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN run THEN
    S2N_PC_TAC[MP (SPEC `k:num` S2N_SG_RECV_ZX16)
                 (MP (ARITH_RULE `k < 32768 ==> k < 65536`)
                     (ASSUME `k < 32768`))] THEN
    run THEN S2N_FINAL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The success case: the values of the decoder, the abbreviations, the frame *)
(* facts, the main loop (with no groups, a single path) and the choice.      *)
(* ------------------------------------------------------------------------- *)

let S2N_SG_RECV_SUCCESS_TAC =
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ADD_0] THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  ABBREV_TAC `G = \j. word(tls_num(SUB_LIST(2 + 2 * j,2) l)):int16` THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `tls13 <=> 33 < val(s2n_connection_protocol_version_gcc13_O2
                                    actual mode cv sv)` THEN
  ABBREV_TAC `ka = s2n_sg_kem_available_gcc13_O2 kg kcv kkm knid` THEN
  MP_TAC(SPECL [`gs:int16 list`; `r:byte list`]
    (CONJUNCT2(SPEC `l:byte list` S2N_SG_RECV_DECODERS))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `k = LENGTH(gs:int16 list)` THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
    lhs(concl th) = `gs:int16 list` then SUBST_ALL_TAC th else failwith "")
  THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
    lhs(concl th) = `r:byte list` then SUBST_ALL_TAC th else failwith "")
  THEN
  S2N_SG_RECV_PURE_TAC `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP S2N_SG_RECV_BYTELIST_LENGTH))
  THEN
  SUBGOAL_THEN
   `val(wc:int32) -
    LENGTH(SUB_LIST(2 + 2 * k,LENGTH l - (2 + 2 * k)) (l:byte list)) =
    val(rc:int32) + 2 + 2 * k` SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN
    MAP_EVERY UNDISCH_TAC
     [`2 + 2 * k <= LENGTH(l:byte list)`;
      `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`;
      `val(rc:int32) <= val(wc:int32)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  S2N_SG_RECV_PRESERVED_TAC THEN
  S2N_SG_RECV_FRAME_TAC THEN S2N_SG_RECV_KEEPJ_TAC THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_SG_RECV_COUNT_BOUND o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `s2n_get_supported_groups_count_gcc13_O2`))
        (lhs(concl th)))) THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_SG_RECV_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(LENGTH(l:byte list) < 2) /\ nk < 256` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `2 + 2 * k <= LENGTH(l:byte list)` THEN
    UNDISCH_TAC `nk <= 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_SG_RECV_VALS_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x43e10` s2n_sg_recv_AFTER THEN CONJ_TAC THENL
   [ASM_CASES_TAC `k = 0` THENL
     [S2N_SG_RECV_K0_TAC;
      ENSURES_WHILE_UP_TAC `k:num` `pc + 0x43d90` `pc + 0x43e04`
        s2n_sg_recv_INV THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        S2N_SG_RECV_ENTRY_TAC;
        S2N_SG_RECV_BODY_TAC;
        S2N_SG_RECV_BACK_TAC;
        S2N_SG_RECV_EXIT_TAC]];
    S2N_SG_RECV_PART2_TAC S2N_SG_RECV_CURVE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `ep:int64`; `kp:int64`; `nc:num`;
    `carr:int64`; `cp:num->int64`; `cid:num->int16`; `nk:num`;
    `garr:int64`; `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
    `kkm:num->int64`; `knid:num->int32`; `oldc:num->int64`;
    `oldk:num->int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 304 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spbound,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spbound THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN ASSUME_TAC mmc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SG_RECV_NULL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `extension:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SG_RECV_NULL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `s2n_get_supported_groups_gcc13_O2 l = NONE` THEN
  ASM_REWRITE_TAC[] THENL [S2N_SG_RECV_IGNORED_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term ((=) `s2n_get_supported_groups_gcc13_O2`)) (concl th)))
  THEN
  MP_TAC(ISPEC `s2n_get_supported_groups_gcc13_O2 l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
    (X_CHOOSE_THEN `gs:int16 list` (X_CHOOSE_THEN `r:byte list` ASSUME_TAC)))
  THEN REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ; S2N_SG_RECV_UNWIND2] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SG_RECV_ERR_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THEN
  ASM_REWRITE_TAC[] THENL [S2N_SG_RECV_ERR_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ep:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_SG_RECV_ERR_TAC; ALL_TAC] THEN
  S2N_SG_RECV_SUCCESS_TAC);;
