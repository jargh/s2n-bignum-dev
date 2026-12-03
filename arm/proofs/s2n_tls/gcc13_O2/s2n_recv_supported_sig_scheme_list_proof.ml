(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_recv_supported_sig_scheme_list_spec.ml. The   *)
(* decoder is computed in sublists of the bytes l for the cases of the code  *)
(* (DECODE): fewer than 2 bytes, a vector longer than the bytes left, an odd *)
(* length (s2n_stuffer_skip_read), more than 128 schemes (the error report), *)
(* no scheme, and the loop over the k = n DIV 2 schemes, proved with         *)
(* ENSURES_WHILE_UP_TAC and an invariant that holds the first i entries as   *)
(* one number, num_of_wordlist of their list, and the bytes of the list      *)
(* after them up to the byte 256 as the bytes of lv there (split before each *)
(* store). The cases are split before the simulation, with the conditions of *)
(* the branches as assumptions in the forms that the simulation produces.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_recv_supported_sig_scheme_list"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Sublists, and the decoder for the cases of the code.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_APPEND_RIGHT = prove
 (`!(p:A list) l k m. SUB_LIST(LENGTH p + k,m) (APPEND p l) = SUB_LIST(k,m) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[SUB_LIST_CLAUSES]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_APPEND_LEFT = prove
 (`!(l1:A list) l2 k m.
     k + m <= LENGTH l1 ==> SUB_LIST(k,m) (APPEND l1 l2) = SUB_LIST(k,m) l1`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC; CONS_11] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SPLIT3 = prove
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

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n k m.
     k + m <= n /\ j + n <= LENGTH l
     ==> SUB_LIST(k,m) (SUB_LIST(j,n) l) = SUB_LIST(j + k,m) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A list`; `j:num`; `n:num`]
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SPLIT3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,j) (l:A list)) = j /\
                LENGTH(SUB_LIST(j,n) (l:A list)) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o
    LAND_CONV) [SYM th]) THEN
  REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_APPEND_RIGHT] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[]);;


let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_U16S = prove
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

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_DECODE = prove
 (`!l n. 2 <= LENGTH l /\ tls_num(SUB_LIST(0,2) l) = n
         ==> s2n_get_sig_scheme_list_gcc13_O2 l =
             if LENGTH l < 2 + n then SOME(NONE,SUB_LIST(2,LENGTH l - 2) l)
             else if ODD n
             then SOME(NONE,SUB_LIST(2 + n,LENGTH l - (2 + n)) l)
             else if 128 < n DIV 2 then NONE
             else SOME(SOME(list_of_seq
                             (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) l)))
                             (n DIV 2)),
                       SUB_LIST(2 + n,LENGTH l - (2 + n)) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_get_sig_scheme_list_gcc13_O2; tls_get_uint;
                  tls_get_bytes; tls_bind] THEN
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= l ==> (l - 2 < n <=> l < 2 + n)`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(l < 2 + n) ==> n <= l - 2`; tls_bind] THEN
  SUBGOAL_THEN
   `SUB_LIST(0,n) (SUB_LIST(2,LENGTH l - 2) l) = SUB_LIST(2,n) (l:byte list) /\
    SUB_LIST(n,LENGTH l - 2 - n) (SUB_LIST(2,LENGTH l - 2) l) =
    SUB_LIST(2 + n,LENGTH l - (2 + n)) l`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SUB_LIST_SUB_LIST o lhand o snd) THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
    REWRITE_RULE[NOT_ODD; EVEN_EXISTS]) THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  MP_TAC(ISPECL [`l:byte list`; `2`; `k:num`]
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_U16S) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[S2N_GET_SIG_SCHEME_LIST_GCC13_O2_GET_LIST_EQ; tls_bind]);;

(* ------------------------------------------------------------------------- *)
(* Memory.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_APPEND = prove
 (`!(a:int64) l1 l2 s.
     read (memory :> bytelist(a,LENGTH l1 + LENGTH l2)) s = APPEND l1 l2 <=>
     read (memory :> bytelist(a,LENGTH l1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(LENGTH l1)),LENGTH l2)) s =
     l2`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; GSYM LENGTH_APPEND] THEN
  REWRITE_TAC[read_bytelist_append]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_SUB = prove
 (`!(a:int64) n l k m s.
     read (memory :> bytelist(a,n)) s = l /\ k + m <= n
     ==> read (memory :> bytelist(word_add a (word k),m)) s = SUB_LIST(k,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_LENGTH) THEN
  MP_TAC(ISPECL [`l:byte list`; `k:num`; `m:num`]
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SPLIT3) THEN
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
  REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_APPEND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[LENGTH_APPEND;
              S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_APPEND] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTEREVERSE = prove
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

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_LENGTH_EQ_2 = prove
 (`!l:A list. LENGTH l = 2 <=> ?x y. l = [x;y]`,
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ_BYTES16 = prove
 (`!(a:int64) s.
     read (memory :> bytes16 a) s = word(read (memory :> bytes(a,2)) s)`,
  REWRITE_TAC[bytes16; READ_COMPONENT_COMPOSE; asword; through; read]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES16 = prove
 (`!(a:int64) n l k s.
     read (memory :> bytelist(a,n)) s = l /\ k + 2 <= n
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add a (word k))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_SUB th)
    THEN
    ASSUME_TAC(MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_LENGTH
      (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,2) (l:byte list)) = 2` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_LENGTH_EQ_2;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:byte`; `y:byte`] THEN DISCH_TAC THEN
  UNDISCH_TAC `read (memory :> bytelist (word_add a (word k),2)) s =
               SUB_LIST (k,2) l` THEN
  ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ_BYTES16] THEN
  REWRITE_TAC[num_of_bytelist; tls_num; REVERSE; APPEND] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES;
              S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTEREVERSE] THEN
  ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ16 = prove
 (`!(bdata:int64) rc m l k s.
     read (memory :> bytelist(word_add bdata (word rc),m)) s = l /\ k + 2 <= m
     ==> val(word_bytereverse
              (read (memory :> bytes16(word_add bdata (word(rc + k)))) s)) =
         tls_num(SUB_LIST(k,2) l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (bdata:int64) (word(rc + k)) =
                         word_add (word_add bdata (word rc)) (word k)`] THEN
  MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES16 THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ENTRIES_STEP = prove
 (`!(list:int64) i (x:int16) N s.
     read (memory :> bytes(list,2 * i)) s = N /\
     read (memory :> bytes16(word_add list (word(2 * i)))) s = x
     ==> read (memory :> bytes(list,2 * (i + 1))) s =
         N + 2 EXP (16 * i) * val x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 * (i + 1) = 2 * i + 2`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 2 * i = 16 * i`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `x:int16`)) THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
              S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ_BYTES16] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`word_add list (word(2 * i)):int64`; `2`;
                 `read memory s`] READ_BYTES_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SEQ_STEP = prove
 (`!(f:num->int16) i.
     num_of_wordlist(list_of_seq f (i + 1)) =
     num_of_wordlist(list_of_seq f i) + 2 EXP (16 * i) * val(f i)`,
  REWRITE_TAC[GSYM ADD1; list_of_seq; NUM_OF_WORDLIST_APPEND;
              NUM_OF_WORDLIST_SING; LENGTH_LIST_OF_SEQ; DIMINDEX_16]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NUM_EL = prove
 (`!(ss:int16 list) i.
     i < LENGTH ss
     ==> (num_of_wordlist ss DIV 2 EXP (16 * i)) MOD 2 EXP 16 = val(EL i ss)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; MULT_CLAUSES; EXP; DIV_1] THENL
   [REWRITE_TAC[GSYM DIMINDEX_16; NUM_OF_WORDLIST_MOD]; ALL_TAC] THEN
  REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  REWRITE_TAC[GSYM DIMINDEX_16; NUM_OF_WORDLIST_DIV] THEN
  REWRITE_TAC[DIMINDEX_16] THEN ASM_SIMP_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ENTRIES_EL = prove
 (`!(list:int64) (ss:int16 list) s.
     read (memory :> bytes(list,2 * LENGTH ss)) s = num_of_wordlist ss
     ==> !i. i < LENGTH ss
             ==> read (memory :> bytes16(word_add list (word(2 * i)))) s =
                 EL i ss`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ_BYTES16] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NUM_EL th)]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; ARITH_RULE `16 * i = 8 * (2 * i)`;
              READ_BYTES_DIV; ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`;
              READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: the zero extensions and comparisons of the code for the length n   *)
(* of the vector, the count k = n DIV 2 and the index i of the loop, the     *)
(* bytes left after the length, the stack buffers (not NULL), and the        *)
(* condition HI after CMP with 257.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX16 = prove
 (`!n. n < 65536
       ==> word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 =
           word n /\
           word_zx(word_zx(word n:int16):int32):int64 = word n /\
           val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 16 = n /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_AVAIL = prove
 (`!rc wc:int32 k.
     val rc + k <= val wc /\ k < 2 EXP 32
     ==> val(word_sub wc (word_add rc (word k))) = val wc - (val rc + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add rc (word k):int32) = val rc + k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_VAL_ADD = prove
 (`!(x:int32) k.
     val x + k < 2 EXP 32 ==> val(word_add x (word k)) = val x + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_COUNT = prove
 (`!n k. n = 2 * k /\ k <= 128
         ==> word_ushr (word n:int32) 1 = word k /\
             word_zx(word k:int32):int64 = word k /\
             val(word k:int32) = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_32; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `k <= 128 ==> 2 * k < 2 EXP 32`;
               ARITH_RULE `k <= 128 ==> k < 2 EXP 32`;
               ARITH_RULE `k <= 128 ==> k < 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `k <= 128 ==> k < 4294967296`;
               ARITH_RULE `k <= 128 ==> k < 18446744073709551616`]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX8 = prove
 (`!i. i < 256
       ==> word_zx(word_zx(word i:byte):int32):int64 = word i /\
           word_zx(word i:byte):int32 = word i /\
           word_zx(word i:int32):int64 = word i /\
           word_zx(word i:int64):int32 = word i /\
           val(word i:int64) = i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 8 = i /\ i MOD 2 EXP 32 = i /\ i MOD 2 EXP 64 = i`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX16_16 = prove
 (`!x:int16. word_zx(word_zx x:int32):int16 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NEXT = prove
 (`!i. i + 1 < 256
       ==> word_zx(word_add (word i:int32) (word 1)):byte = word(i + 1) /\
           word_add (word i:int64) (word 1) = word(i + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `i + 1 < 256` THEN ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NE = prove
 (`!i k. i < 256 /\ k < 256 /\ ~(i = k)
         ==> ~(val(word_sub (word i:int64) (word k)) = 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0]) THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i /\ k MOD 2 EXP 64 = k`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BUF_NONZERO = prove
 (`!sp:int64.
     aligned 16 (word_add sp (word 192))
     ==> ~(word_add sp (word 188) = word 0) /\
         ~(word_add sp (word 190) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `aligned 16 (word_add sp (word 192):int64)` THENL
   [SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 192) =
                          word_add (word_add sp (word 188)) (word 4)`);
    SUBST1_TAC(WORD_RULE `word_add (sp:int64) (word 192) =
                          word_add (word_add sp (word 190)) (word 2)`)] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_HI257 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 257:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The 257 bytes of the list: the first 256 of lv, the bytes after the       *)
(* first i entries (from those after i - 1 entries, before the store of the  *)
(* entry i), and the 257 bytes from the entries, the bytes after them and    *)
(* the number in the byte 256.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_LV256 = prove
 (`!(a:int64) lv s.
     read (memory :> bytes(a,257)) s = lv
     ==> read (memory :> bytes(a,256)) s = lv MOD 2 EXP (8 * 256)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `MIN 257 256 = 256`]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_TAIL_STEP = prove
 (`!(list:int64) lv i s.
     i < 128 /\
     read (memory :> bytes(word_add list (word(2 * i)),256 - 2 * i)) s =
     (lv DIV 2 EXP (16 * i)) MOD 2 EXP (8 * (256 - 2 * i))
     ==> read (memory :> bytes(word_add list (word(2 * (i + 1))),
                               256 - 2 * (i + 1))) s =
         (lv DIV 2 EXP (16 * (i + 1))) MOD 2 EXP (8 * (256 - 2 * (i + 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\x. x DIV 2 EXP (8 * 2)`) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `2 * i + 2 = 2 * (i + 1)`;
              ARITH_RULE `(256 - 2 * i) - 2 = 256 - 2 * (i + 1)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `16 * (i + 1) = 16 * i + 8 * 2`; EXP_ADD;
              GSYM DIV_DIV] THEN
  SUBGOAL_THEN `8 * (256 - 2 * i) = 8 * 2 + 8 * (256 - 2 * (i + 1))`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; DIV_MOD]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES8 = prove
 (`!(a:int64) s x. read (memory :> bytes8 a) s = x
                   ==> read (memory :> bytes(a,1)) s = val x`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES257 = prove
 (`!(list:int64) k s A B c.
     2 * k <= 256 /\ c < 256 /\
     read (memory :> bytes(list,2 * k)) s = A /\
     read (memory :> bytes(word_add list (word(2 * k)),256 - 2 * k)) s = B /\
     read (memory :> bytes8(word_add list (word 256))) s = word c
     ==> read (memory :> bytes(list,257)) s =
         A + 2 EXP (16 * k) * B + 2 EXP (8 * 256) * c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES8 o
    check (fun th ->
      can (find_term ((=) `bytes8:int64->(int64->byte,byte)component`))
          (concl th))) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_8; MOD_LT;
               ARITH_RULE `c < 256 ==> c < 2 EXP 8`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `257 = 2 * k + (256 - 2 * k) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `2 * k + 256 - 2 * k = 256` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC; GSYM EXP_ADD] THEN
  SUBGOAL_THEN `(8 * 2) * k + 8 * (256 - 2 * k) = 8 * 256 /\
                (8 * 2) * k = 16 * k` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_FINAL = prove
 (`!(list:int64) lv ss s.
     LENGTH ss <= 128 /\
     read (memory :> bytes(list,2 * LENGTH ss)) s = num_of_wordlist ss /\
     read (memory :> bytes(word_add list (word(2 * LENGTH ss)),
                           256 - 2 * LENGTH ss)) s =
     (lv DIV 2 EXP (16 * LENGTH ss)) MOD 2 EXP (8 * (256 - 2 * LENGTH ss)) /\
     read (memory :> bytes8(word_add list (word 256))) s = word(LENGTH ss)
     ==> read (memory :> bytes(list,257)) s =
         s2n_sig_scheme_list_bytes_gcc13_O2 lv (ss:int16 list)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sig_scheme_list_bytes_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTES257 THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The postcondition: the decoder's result unwound, and the read cursor.     *)
(* A fact from the precondition as an assumption (as in                      *)
(* s2n_extension_list_parse_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND = prove
 (`!P (a:A) (b:B). (!x r. SOME(a,b) = SOME(x,r) ==> P x r) <=> P a b`,
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND1 = prove
 (`!P (a:A). (!x. SOME a = SOME x ==> P x) <=> P a`,
  REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_CURSOR = prove
 (`!(l:byte list) k (rc:int32) (wc:int32).
     LENGTH l = val wc - val rc /\ val rc <= val wc /\ k <= val wc - val rc
     ==> word(val wc - LENGTH(SUB_LIST(k,val wc - val rc - k) l)):int32 =
         word(val rc + k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop at its head (pc + 0x8b234) and at its test      *)
(* (pc + 0x8b22c), after i of the k schemes: the frame of the function at    *)
(* stackpointer + 112 (the stack pointer is rebased by 192) with the saved   *)
(* registers, the read cursor after the length and i schemes, the number i   *)
(* in the list and its first i entries.                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_recv_supported_sig_scheme_list_inv = `\i s.
  read SP s = word_add stackpointer (word 112) /\
  read X19 s = list /\ read X20 s = word i /\ read X21 s = stuffer /\
  read X22 s = word_add stackpointer (word 190) /\ read X23 s = word k /\
  read (memory :> bytes64(word_add stackpointer (word 112))) s = x29_init /\
  read (memory :> bytes64(word_add stackpointer (word 120))) s =
  returnaddress /\
  read (memory :> bytes64(word_add stackpointer (word 128))) s = x19_init /\
  read (memory :> bytes64(word_add stackpointer (word 136))) s = x20_init /\
  read (memory :> bytes64(word_add stackpointer (word 144))) s = x21_init /\
  read (memory :> bytes64(word_add stackpointer (word 152))) s = x22_init /\
  read (memory :> bytes64(word_add stackpointer (word 160))) s = x23_init /\
  read (memory :> bytes64 stuffer) s = bdata /\
  read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
  read (memory :> bytes32(word_add stuffer (word 24))) s =
  word(val(rc:int32) + 2 + 2 * i) /\
  read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
  read (memory :> bytelist(word_add bdata (word(val rc)),val wc - val rc)) s =
  l /\
  read (memory :> bytes8(word_add list (word 256))) s = word i /\
  read (memory :> bytes(list,2 * i)) s =
  num_of_wordlist(list_of_seq (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) l))) i:
                  int16 list) /\
  read (memory :> bytes(word_add list (word(2 * i)),256 - 2 * i)) s =
  (lv DIV 2 EXP (16 * i)) MOD 2 EXP (8 * (256 - 2 * i)) /\
  read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
  read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
  read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
  word 0 /\
  read (memory :> bytes(ea,el)) s = ev`;;

(* ------------------------------------------------------------------------- *)
(* The proof. The NULL stuffer and fewer than 2 bytes (the first             *)
(* s2n_stuffer_read_uint16 fails); otherwise, with n the length read, the    *)
(* cases of the code, split before the simulation with the conditions of     *)
(* its branches as assumptions in the forms that the simulation produces     *)
(* (equations such as val(word n) = n would be used by the simulation and    *)
(* change those forms): a vector longer than the bytes left (A), an odd n    *)
(* (B, s2n_stuffer_skip_read), more than 128 schemes (C, the error report),  *)
(* no scheme (D) and the loop (E). In each case the postcondition is first   *)
(* reduced to the values of the decoder for that case.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and ru = sim S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sk = sim S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ru_args =
   [`stuffer:int64`; `read X1 s`; `read (memory :> bytes64 stuffer) s`;
    `read (memory :> bytes32(word_add stuffer (word 8))) s`;
    `read (memory :> bytes32(word_add stuffer (word 24))) s`;
    `read (memory :> bytes32(word_add stuffer (word 28))) s`;
    `read (memory :> bytes16(word_add (read (memory :> bytes64 stuffer) s)
       (word(val(read (memory :> bytes32(word_add stuffer (word 24)))
                      s))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and ru_loop_args =
   [`stuffer:int64`; `read X1 s`; `bdata:int64`; `bsize:int32`;
    `word(val(rc:int32) + 2 + 2 * i):int32`; `wc:int32`;
    `read (memory :> bytes16(word_add bdata
       (word(val(word(val(rc:int32) + 2 + 2 * i):int32))))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and sk_args =
   [`stuffer:int64`; `word n:int32`; `word_add rc (word 2):int32`;
    `wc:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let avail_hi =
    `val(word_sub wc (word_add rc (word 2)):int32) < val(word n:int32)` in
  (* Facts about n and the bytes left, proved from the arithmetic        *)
  let val_tac =
    MP_TAC(SPEC `n:num` S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX16) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`rc:int32`; `wc:int32`; `2`]
      S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_AVAIL) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; DISCH_TAC]
    THEN
    MP_TAC(SPECL [`rc:int32`; `2`]
      S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_VAL_ADD) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[BIT_LSB] THEN ASM_ARITH_TAC
  and zx64_fact =
    SUBGOAL_THEN `word_zx(word n:int64):int32 = word n` ASSUME_TAC THENL
     [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
      UNDISCH_TAC `n < 65536` THEN ARITH_TAC;
      ALL_TAC]
  and cursor_tac k rhs =
    SUBGOAL_THEN (subst [k,`k:num`; rhs,`r:int32`]
     `word(val(wc:int32) - LENGTH(SUB_LIST(k,val wc - val(rc:int32) - k)
         (l:byte list))):int32 = r`) ASSUME_TAC THENL
     [MP_TAC(SPECL [`l:byte list`; k; `rc:int32`; `wc:int32`]
        S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_CURSOR) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[WORD_ADD; WORD_VAL; WORD_ADD_ASSOC] THEN
      TRY(SUBGOAL_THEN `n = 0` SUBST1_TAC THENL
           [ASM_ARITH_TAC; CONV_TAC WORD_RULE]);
      ALL_TAC]
  and unwind =
    ASM_REWRITE_TAC[option_DISTINCT; S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND;
                    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND1] in
  (* The common start: the call of s2n_stuffer_read_uint16 for n, the    *)
  (* value n at the buffer, and the comparison of n with the bytes left   *)
  let prefix =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--9) THEN ru ru_args 10 THEN
    SUBGOAL_THEN `word_bytereverse(read (memory :> bytes16
       (word_add bdata (word(val(rc:int32))))) s10):int16 = word n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      EXPAND_TAC "n" THEN
      MP_TAC(SPECL [`bdata:int64`; `val(rc:int32)`;
        `val(wc:int32) - val(rc:int32)`; `l:byte list`; `0`; `s10:armstate`]
        S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ16) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`~(val(wc:int32) < val(rc:int32) + 2)`;
        `val(rc:int32) <= val(wc:int32)`]
      THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (11--15) THEN
    SUBGOAL_THEN
     `word_zx(word_zx(word_zx(word n:int16):int32):int64):int32 = word n /\
      word_zx(word_zx(word n:int16):int32):int64 = word n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64])) THENL
     [MP_TAC(SPEC `n:num` S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX16) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex [16] THEN S2N_PC_TAC[S2N_WORD_HI_LEMMA]
  (* The tests of bit 0 of n and of 257 < n after the first branch       *)
  and middle =
    ARM_STEPS_TAC ex [17] THEN S2N_PC_TAC[] THEN
    ARM_STEPS_TAC ex (18--20) THEN
    S2N_PC_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_HI257] in
  (* The loop: facts for the iteration i, the zero extensions of i       *)
  let body_facts =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)` ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(word(val(rc:int32) + 2 + 2 * i):int32) =
                  val rc + 2 + 2 * i` ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(rc:int32) + 2 + 2 * i <= val(wc:int32) /\
                  ~(val wc < (val rc + 2 + 2 * i) + 2) /\ i < 256 /\
                  i + 1 < 256 /\ i < 128`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
  and zx8_tac =
    MP_TAC(SPEC `i:num` S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX8) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64]))]
  and entry_tac =
    SUBGOAL_THEN `word_bytereverse(read (memory :> bytes16
       (word_add bdata (word(val(rc:int32) + 2 + 2 * i)))) s6):int16 =
       word(tls_num(SUB_LIST(2 + 2 * i,2) l))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_READ16 THEN
      EXISTS_TAC `val(wc:int32) - val(rc:int32)` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC `val(rc:int32) + 2 + 2 * i + 2 <= val(wc:int32)` THEN
      ARITH_TAC;
      ALL_TAC]
  and next_tac =
    MP_TAC(SPEC `i:num` S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NEXT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))]
  (* The first 256 bytes of lv before the store of the number at 256      *)
  and lv256_tac =
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_LV256)
  (* The bytes after the entry i, before its store                        *)
  and tail_tac =
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rhs c =
         `(lv DIV 2 EXP (16 * i)) MOD 2 EXP (8 * (256 - 2 * i))`
      then ASSUME_TAC(MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_TAIL_STEP
                       (CONJ (ASSUME `i < 128`) th))
      else NO_TAC) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `list:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`; `lv:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 192 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer: the error of s2n_stuffer_read_uint16 *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--9) THEN ru ru_args 10 THEN
    ARM_STEPS_TAC ex (11--17) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_PURE_TAC
   `LENGTH(l:byte list) = val(wc:int32) - val(rc:int32)`
   (FIRST_X_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BYTELIST_LENGTH)) THEN
  MP_TAC(SPEC `stackpointer:int64`
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(l:byte list) < 2` THEN ASM_REWRITE_TAC[] THENL
   [(* Fewer than 2 bytes: the error of s2n_stuffer_read_uint16 *)
    SUBGOAL_THEN `val(wc:int32) < val(rc:int32) + 2 /\
                  val(wc:int32) - val(rc:int32) < 2` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--9) THEN ru ru_args 10 THEN
    ARM_STEPS_TAC ex (11--17) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* The length n of the vector and the decoder for it *)
  ABBREV_TAC `n = tls_num(SUB_LIST(0,2) (l:byte list))` THEN
  SUBGOAL_THEN `n < 65536` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    MP_TAC(ISPEC `SUB_LIST(0,2) (l:byte list)` TLS_NUM_BOUND) THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_SIMP_TAC[ARITH_RULE
     `~(l < 2) ==> MIN 2 (l - 0) = 2`] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:byte list`; `n:num`]
    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_DECODE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(val(wc:int32) < val(rc:int32) + 2) /\
                ~(val(wc:int32) - val(rc:int32) < 2)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) - val(rc:int32) < 2 + n` THENL
   [(* A: the vector is longer than the bytes left, and ignored *)
    SUBGOAL_THEN avail_hi ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
    cursor_tac `2` `word_add rc (word 2):int32` THEN unwind THEN
    prefix THEN ARM_STEPS_TAC ex (17--21) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg avail_hi) ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
  ASM_CASES_TAC `ODD n` THENL
   [(* B: an odd length, skipped by s2n_stuffer_skip_read *)
    SUBGOAL_THEN `bit 0 (word n:int32)` ASSUME_TAC THENL
     [val_tac; ALL_TAC] THEN
    SUBGOAL_THEN `val(word_add rc (word 2):int32) <= val(wc:int32)`
     ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(val(wc:int32) < val(word_add rc (word 2):int32) + val(word n:int32))`
     ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
    cursor_tac `2 + n` `word_add (word_add rc (word 2)) (word n):int32` THEN
    unwind THEN zx64_fact THEN
    prefix THEN ARM_STEPS_TAC ex [17] THEN S2N_PC_TAC[] THEN
    ARM_STEPS_TAC ex (18--19) THEN
    SUBGOAL_THEN `read W1 s19 = word n` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    sk sk_args 20 THEN ARM_STEPS_TAC ex (21--25) THEN S2N_FINAL_TAC THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~bit 0 (word n:int32)` ASSUME_TAC THENL [val_tac; ALL_TAC] THEN
  ASM_CASES_TAC `128 < n DIV 2` THENL
   [(* C: more than 128 schemes, the error report *)
    SUBGOAL_THEN `257 < val(word n:int32)` ASSUME_TAC THENL
     [val_tac; ALL_TAC] THEN
    zx64_fact THEN ASM_REWRITE_TAC[] THEN
    prefix THEN middle THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 21 THEN ARM_STEPS_TAC ex (49--54) THEN
    S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(257 < val(word n:int32))` ASSUME_TAC THENL
   [val_tac; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [(* D: no scheme, the number 0 stored *)
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE `n = 0 ==> n < 1`)) THEN
    SUBGOAL_THEN `word_ushr (word n:int32) 1 = word 0` ASSUME_TAC THENL
     [SUBGOAL_THEN `n = 0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; CONV_TAC WORD_REDUCE_CONV];
      ALL_TAC] THEN
    SUBGOAL_THEN `n DIV 2 = 0` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    cursor_tac `2 + n` `word_add rc (word 2):int32` THEN zx64_fact THEN
    ASM_REWRITE_TAC[option_DISTINCT; S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND;
                    S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_UNWIND1;
                    list_of_seq; s2n_sig_scheme_list_gcc13_O2; LENGTH;
                    CONJUNCT1 LT] THEN
    prefix THEN middle THEN lv256_tac THEN ARM_STEPS_TAC ex (21--30) THEN
    S2N_FINAL_TAC THEN
    MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_FINAL THEN
    ASM_REWRITE_TAC[LENGTH; MULT_CLAUSES; num_of_wordlist; SUB_0; EXP;
                    DIV_1; WORD_ADD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* E: the loop over the k = n DIV 2 schemes *)
  cursor_tac `2 + n` `word(val(rc:int32) + 2 + n):int32` THEN
  SUBGOAL_THEN `?k. n = 2 * k` (X_CHOOSE_TAC `k:num`) THENL
   [ASM_REWRITE_TAC[GSYM EVEN_EXISTS; GSYM NOT_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN `n DIV 2 = k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[DIV_MULT; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `1 <= k /\ ~(k = 0) /\ k <= 128 /\
    2 + 2 * k <= val(wc:int32) - val(rc:int32)`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `n = 2 * k` then
    ASSUME_TAC(SYM th) else NO_TAC) THEN
  zx64_fact THEN unwind THEN
  ENSURES_WHILE_UP_TAC `k:num` `pc + 0x8b234` `pc + 0x8b22c`
    s2n_recv_supported_sig_scheme_list_inv THEN
  REPEAT CONJ_TAC THENL
   [(* k is not 0 *)
    FIRST_ASSUM ACCEPT_TAC;
    (* The entry into the loop *)
    prefix THEN middle THEN lv256_tac THEN ARM_STEPS_TAC ex (21--24) THEN
    MP_TAC(SPECL [`n:num`; `k:num`]
      S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_COUNT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ZX_ZX_32_64]))]
    THEN S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (25--27) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; list_of_seq; num_of_wordlist;
                READ_MEMORY_BYTES_TRIVIAL] THEN
    REWRITE_TAC[WORD_ADD; WORD_VAL] THEN
    REWRITE_TAC[WORD_ADD_0; SUB_0; EXP; DIV_1] THEN ASM_REWRITE_TAC[];
    (* An iteration: the read of the next scheme and its store *)
    body_facts THEN ENSURES_INIT_TAC "s0" THEN tail_tac THEN
    ARM_STEPS_TAC ex (1--5) THEN
    ru ru_loop_args 6 THEN entry_tac THEN ARM_STEPS_TAC ex (7--10) THEN
    zx8_tac THEN ARM_STEPS_TAC ex (11--12) THEN
    zx8_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ZX16_16])
    THEN next_tac THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
      REWRITE_TAC[S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_SEQ_STEP] THEN
      MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ENTRIES_STEP THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* The back edge, while i < k *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(val(word_sub (word i:int64) (word k)) = 0)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_NE THEN
      MAP_EVERY UNDISCH_TAC [`i < k`; `k <= 128`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[] THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* The exit after the k schemes, and the list stored *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_PC_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARM_STEPS_TAC ex (3--8) THEN
    S2N_FINAL_TAC THEN
    MP_TAC(ISPECL [`list:int64`;
      `list_of_seq (\j. word(tls_num(SUB_LIST(2 + 2 * j,2) (l:byte list))))
                   k:int16 list`; `s8:armstate`]
      S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_ENTRIES_EL) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[s2n_sig_scheme_list_gcc13_O2; LENGTH_LIST_OF_SEQ] THEN
    MATCH_MP_TAC S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_FINAL THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ASM_REWRITE_TAC[]]);;
