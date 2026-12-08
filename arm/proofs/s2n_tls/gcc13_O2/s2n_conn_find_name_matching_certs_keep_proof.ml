(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_conn_find_name_matching_certs_keep_spec.ml,   *)
(* the adaptation of that of s2n_conn_find_name_matching_certs_proof.ml to   *)
(* the map given by its pieces and to the window of 66 bytes that the        *)
(* postcondition describes. After the return for an empty name, the common   *)
(* part: strlen (through the PLT, with its contract, for the bytes up to the *)
(* first NUL), the copy of the name to the frame, its lower case, the        *)
(* stuffer on it and the lookup of the key; then the paths by the outcome    *)
(* of the lookup (the name in the map or not, the lookup failing) and by the *)
(* flag of the exact match: the update of the bit server_name_used, or the   *)
(* wildcard name and its lookup. The window is carried as one fact where     *)
(* nothing is written (the lookup of s2n_find_cert_matches writes only if    *)
(* the key is found) and split into the two arrays and the two flags where a *)
(* lookup writes or a flag is loaded, and put together by the lemmas         *)
(* S2N_FNMK_WIN_EXACT and S2N_FNMK_WIN_WILD. The state fact that the pieces  *)
(* of the map have their contents is kept to the two lookups by the frame    *)
(* of the steps before them (S2N_MIF_UPDATE_TAC of s2n_map_in_frame.ml). The *)
(* addresses of the frame are not 0 (the spec states the frame apart from    *)
(* 0), which the callees' tests for NULL need.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_in_frame.ml";;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_conn_find_name_matching_certs"; "plt_tls_get_addr"; "plt_strlen"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the first NUL of the buffer and the bytes before it; lists of     *)
(* bytes in memory; zero extensions; addresses that are not 0.               *)
(* ------------------------------------------------------------------------- *)

let S2N_FNMK_INDEX = prove
 (`!(l:byte list) c.
     (?i. i < LENGTH l /\ EL i l = c)
     ==> s2n_stc_index c l < LENGTH l /\
         EL (s2n_stc_index c l) l = c /\
         (!j. j < s2n_stc_index c l ==> ~(EL j l = c))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN REWRITE_TAC[s2n_stc_index] THEN
  ASM_CASES_TAC `h:byte = c` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[LT_0; EL; HD; CONJUNCT1 LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?j. j < LENGTH(t:byte list) /\ EL j t = c` MP_TAC THENL
   [MP_TAC(ASSUME `EL i (CONS (h:byte) t) = c`) THEN
    MP_TAC(ASSUME `i < SUC(LENGTH(t:byte list))`) THEN
    SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[EL; HD; TL; LT_SUC] THENL [ASM_MESON_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP th o SPEC `c:byte`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LT_SUC; EL; TL] THEN
  X_GEN_TAC `j:num` THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  ASM_REWRITE_TAC[EL; HD; TL; LT_SUC]);;

let S2N_FNMK_BYTE_OF_LIST = prove
 (`!(l:byte list) i.
     i < LENGTH l
     ==> (num_of_bytelist l DIV 2 EXP (8 * i)) MOD 256 = val(EL i l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[num_of_bytelist; EL; HD; TL; LT_SUC] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 + 8 * i`; EXP_ADD; GSYM DIV_DIV] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  DISCH_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(h:byte)` THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_FNMK_BYTE_MOD = prove
 (`!N k i. i < k
           ==> ((N MOD 2 EXP (8 * k)) DIV 2 EXP (8 * i)) MOD 256 =
               (N DIV 2 EXP (8 * i)) MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (8 * k) = 2 EXP (8 * i) * 2 EXP (8 * (k - i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_FNMK_BYTELIST_HEAD = prove
 (`!(a:int64) k l s.
     read (memory :> bytelist(a,SUC k)) s = l
     ==> read (memory :> bytes8 a) s = HD l`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[HD]);;

let S2N_FNMK_BYTELIST_PREFIX = prove
 (`!(a:int64) (l:byte list) d s.
     read (memory :> bytelist(a,LENGTH l)) s = l /\ d <= LENGTH l
     ==> read (memory :> bytelist(a,d)) s = SUB_LIST(0,d) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `LENGTH(SUB_LIST(0,d) (l:byte list)) = d /\
    LENGTH(SUB_LIST(d,LENGTH l - d) l) = LENGTH l - d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(INST [`SUB_LIST(0,d) (l:byte list)`,`l1:byte list`;
               `SUB_LIST(d,LENGTH l - d) (l:byte list)`,`l2:byte list`;
               `a:int64`,`pc:int64`;
               `read memory (s:armstate)`,`s:int64->byte`]
    (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[SUB_LIST_TOPSPLIT; GSYM READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC);;

let S2N_FNMK_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_FNMK_VAL_CONV =
  let conv = SIMP_CONV[S2N_FNMK_ZX_GEN; VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_16;
                       DIMINDEX_32; DIMINDEX_64; ARITH] in
  ONCE_DEPTH_CONV(fun t ->
    if is_comb t && is_const(rator t) && fst(dest_const(rator t)) = "val"
    then conv t else failwith "S2N_FNMK_VAL_CONV");;

let S2N_FNMK_ZX_WORD = prove
 (`!n. word_zx(word n:int64):int32 = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_FNMK_ZX_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 32 = n /\ n MOD 2 EXP 64 = n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN ARITH_TAC);;

let S2N_FNMK_VAL_N = prove
 (`!n. n < 256 ==> val(word_zx(word_zx(word n:int32):int64):int32) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC);;

(* The condition HI of the test of the length against 255                   *)

let S2N_FNMK_HI255 = GEN `a:int32`
  (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 255:int32`] S2N_WORD_HI_LEMMA));;

(* Addresses in a region apart from 0, and in the connection, are not 0      *)

let S2N_FNMK_NONZERO = prove
 (`!(a:int64) n k. nonoverlapping (word 0,1) (a,n) /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `k:num`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ARITH_TAC);;

let S2N_FNMK_CONN_NONZERO = prove
 (`!(conn:int64) k. val conn + 4280 <= 2 EXP 64 /\ 0 < k /\ k < 4280
                    ==> ~(word_add conn (word k) = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 4280` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(val(conn:int64) + k) MOD 2 EXP 64 = val conn + k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_FNMK_FRAME_NONZERO_TAC ks =
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
      `~(word_add (word_sub stackpointer (word 720)) (word k):int64 =
         word 0)`)
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_sub stackpointer (word 4880):int64`; `4880`;
                    mk_small_numeral(4160 + k)] S2N_FNMK_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC WORD_RULE;
      ALL_TAC]) ks;;

(* A region apart from 0 does not wrap around: the values of its addresses   *)

let S2N_FNMK_REGION_VAL = prove
 (`!(b:int64) L k.
     nonoverlapping (word 0,1) (b,L) /\ k < L
     ==> val b + L <= 2 EXP 64 /\ val(word_add b (word k)) = val b + k`,
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(b:int64) + L <= 2 EXP 64` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC `val(b:int64) = 0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`]) THEN
      REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[VAL_EQ_0]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `2 EXP 64 - val(b:int64)`]) THEN
    REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; VAL_WORD_0;
                DIMINDEX_64] THEN
    SUBGOAL_THEN `(2 EXP 64 - val(b:int64)) MOD 2 EXP 64 =
                  2 EXP 64 - val b` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(b:int64) + 2 EXP 64 - val b = 2 EXP 64`
    SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[MOD_REFL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* val(sp - 720 + k) + m <= 2^64 for a buffer of m bytes at k in the frame  *)

let S2N_FNMK_FRAME_BOUND_TAC k m =
  SUBGOAL_THEN
   (subst [mk_small_numeral k,`k:num`; m,`m:num`]
     `val(word_add (word_sub stackpointer (word 720)) (word k):int64) + m <=
      2 EXP 64`)
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word 4880):int64`; `4880`;
                  mk_small_numeral(4160 + k)] S2N_FNMK_REGION_VAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN
     (subst [mk_small_numeral k,`k:num`; mk_small_numeral(4160 + k),`j:num`]
       `word_add (word_sub stackpointer (word 4880)) (word j):int64 =
        word_add (word_sub stackpointer (word 720)) (word k)`)
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `n < 256` THEN
    UNDISCH_TAC `val(word_sub stackpointer (word 4880):int64) + 4880 <=
                 2 EXP 64` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Blobs and stuffers in the frame: the data pointer and the size of a blob  *)
(* from its 24 bytes (s2n_stuffer_init copies them as a number), and the     *)
(* certificate arrays inside the 64 bytes of the hypothesis about the map.   *)
(* ------------------------------------------------------------------------- *)

let S2N_FNMK_BLOB_FIELDS = prove
 (`!(a:int64) s x.
     read (memory :> bytes(a,24)) s = x
     ==> read (memory :> bytes64 a) s = word(x MOD 2 EXP 64) /\
         read (memory :> bytes32(word_add a (word 8))) s =
         word((x DIV 2 EXP 64) MOD 2 EXP 32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`;
              ARITH_RULE `2 EXP 32 = 2 EXP (8 * 4)`;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* From the two fields of S2N_FNMK_BLOB_FIELDS th and the facts about them, *)
(* the equations word(..x..) = value, which do not mention a state          *)

let S2N_FNMK_TRANS_TAC th =
  let th1,th2 = CONJ_PAIR th in
  MAP_EVERY (fun th' ->
    FIRST_ASSUM(fun a -> ASSUME_TAC(TRANS (SYM th') a))) [th1;th2];;

(* The fields th of a copy of the blob x, rewritten with those equations    *)

let S2N_FNMK_BLOB_REWRITE_TAC x th =
  ASSUM_LIST(fun ths ->
    let eqs = filter (fun a -> let c = concl a in
       is_eq c && free_in x (lhs c) &&
       (try fst(dest_const(rator(lhs c))) = "word" with Failure _ -> false))
       ths in
    STRIP_ASSUME_TAC(REWRITE_RULE eqs th));;

let S2N_FNMK_MATCHES_SPLIT = prove
 (`!(mfound:byte list->bool) (mdata:byte list->int64)
    (mval:byte list->byte list) (c:int64).
     (!k. mfound k
          ==> LENGTH(mval k) = 32 /\
              nonoverlapping (mdata k,32) (word_add c (word 1440),64))
     ==> (!k. mfound k
              ==> LENGTH(mval k) = 32 /\
                  nonoverlapping (mdata k,32) (word_add c (word 1440),32)) /\
         (!k. mfound k
              ==> LENGTH(mval k) = 32 /\
                  nonoverlapping (mdata k,32) (word_add c (word 1472),32))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `k:byte list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:byte list`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `d = (mdata:byte list->int64) k` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two flags as the 16-bit value that the update of the bit loads, the   *)
(* test of that value, and the length of the wildcard name.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_FNMK_READ_BYTES16 = prove
 (`!(c:int64) s.
     read (memory :> bytes16 (word_add c (word 1504))) s =
     word(val(read (memory :> bytes8 (word_add c (word 1504))) s) +
          256 * val(read (memory :> bytes8 (word_add c (word 1505))) s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`word_add c (word 1504):int64`; `1`; `1`;
                 `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(ISPECL [`word_add c (word 1504):int64`; `1`;
                 `read memory (s:armstate)`] READ_BYTES_BOUND) THEN
  MP_TAC(ISPECL [`word_add c (word 1505):int64`; `1`;
                 `read memory (s:armstate)`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT]);;

let S2N_FNMK_H16 = prove
 (`!a b. a < 256 /\ b < 256
         ==> (val(word(a + 256 * b):int16) = 0 <=> a = 0 /\ b = 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
  SUBGOAL_THEN `(a + 256 * b) MOD 2 EXP 16 = a + 256 * b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_FNMK_VAL_BYTE = prove
 (`!x:byte. val x < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_FNMK_VAL_256 = prove
 (`val(word 256:int32) = 256`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_FNMK_INDEX_LE = prove
 (`!(c:byte) l. s2n_stc_index c l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_stc_index; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_FNMK_WILDCARD_LENGTH = prove
 (`!l. LENGTH(s2n_cwh_wildcard_gcc13_O2 l) =
       1 + (LENGTH l - s2n_stc_index (word 46) l)`,
  REWRITE_TAC[s2n_cwh_wildcard_gcc13_O2; LENGTH; LENGTH_SUB_LIST] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The window of 66 bytes at conn + 1440 (the 4 pointers of the exact        *)
(* matches, those of the wildcard matches, and the two flag bytes): its      *)
(* fields from its contents as one number win0, and its contents after the   *)
(* writes of the paths as S2N_CHV2_FNMC_WIN says.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_FNMK_BYTE8_WORD = prove
 (`!(a:int64) s. read (memory :> bytes8 a) s =
                 word(read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_MEMORY_BYTES_BYTES8; WORD_VAL]);;

let S2N_FNMK_WIN_FIELDS = prove
 (`!(conn:int64) s w.
     read (memory :> bytes(word_add conn (word 1440),66)) s = w
     ==> read (memory :> bytes(word_add conn (word 1440),32)) s =
         s2n_elp_bytes_gcc13_O2 w 0 32 /\
         read (memory :> bytes(word_add conn (word 1472),32)) s =
         s2n_elp_bytes_gcc13_O2 w 32 32 /\
         read (memory :> bytes8(word_add conn (word 1504))) s =
         word(s2n_elp_bytes_gcc13_O2 w 64 1) /\
         read (memory :> bytes8(word_add conn (word 1505))) s =
         word(s2n_elp_bytes_gcc13_O2 w 65 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_FNMK_BYTE8_WORD; s2n_elp_bytes_gcc13_O2;
              READ_COMPONENT_COMPOSE; ARITH_RULE `8 * 0 = 0`; EXP; DIV_1;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[ARITH_RULE `MIN 66 32 = 32`; ARITH_RULE `66 - 32 = 34`;
              ARITH_RULE `MIN 34 32 = 32`; ARITH_RULE `66 - 64 = 2`;
              ARITH_RULE `MIN 2 8 = 2`; ARITH_RULE `66 - 65 = 1`;
              ARITH_RULE `MIN 1 8 = 1`; ARITH_RULE `MIN 2 1 = 1`;
              ARITH_RULE `MIN 1 1 = 1`; ARITH_RULE `8 * 1 = 8`]);;

let S2N_FNMK_WIN_PARTS = prove
 (`!(conn:int64) s.
     read (memory :> bytes(word_add conn (word 1440),66)) s =
     read (memory :> bytes(word_add conn (word 1440),32)) s +
     2 EXP 256 * (read (memory :> bytes(word_add conn (word 1472),32)) s +
     2 EXP 256 * (val(read (memory :> bytes8(word_add conn (word 1504))) s) +
     2 EXP 8 * val(read (memory :> bytes8(word_add conn (word 1505))) s)))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `66 = 32 + 34`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `34 = 32 + 2`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `2 = 1 + 1`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; READ_BYTES_BYTES8; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_FNMK_ELP_LT = prove
 (`!w k. s2n_elp_bytes_gcc13_O2 w k 1 < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`w DIV 2 EXP (8 * k)`; `2 EXP (8 * 1)`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The byte of a word, and zero: the flags of the window as numbers          *)

let S2N_FNMK_ELP_ZERO = prove
 (`!w k. (word(s2n_elp_bytes_gcc13_O2 w k 1):byte = word 0 <=>
          s2n_elp_bytes_gcc13_O2 w k 1 = 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`] S2N_FNMK_ELP_LT) THEN
  SPEC_TAC(`s2n_elp_bytes_gcc13_O2 w k 1`,`e:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  SUBGOAL_THEN `e MOD 2 EXP 8 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 256` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The window after the exact key has been found: the 32 bytes of its value  *)
(* and the flag 1 at the start, the rest of the old window                   *)

let S2N_FNMK_WIN_EXACT = prove
 (`!(conn:int64) s win0 (v:byte list).
     LENGTH v = 32 /\
     read (memory :> bytelist(word_add conn (word 1440),32)) s = v /\
     read (memory :> bytes(word_add conn (word 1472),32)) s =
       s2n_elp_bytes_gcc13_O2 win0 32 32 /\
     read (memory :> bytes8(word_add conn (word 1504))) s = word 1 /\
     read (memory :> bytes8(word_add conn (word 1505))) s =
       word(s2n_elp_bytes_gcc13_O2 win0 65 1)
     ==> read (memory :> bytes(word_add conn (word 1440),66)) s =
         s2n_prch_splice_gcc13_O2 win0 0 66
          [(0,32,num_of_bytelist v); (64,1,1)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 1440),32)) s =
                num_of_bytelist v` ASSUME_TAC THENL
   [ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN `num_of_bytelist v < 2 EXP 256` ASSUME_TAC THENL
   [MP_TAC(SPEC `v:byte list` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`win0:num`; `65`] S2N_FNMK_ELP_LT) THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_FNMK_WIN_PARTS] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(s2n_elp_bytes_gcc13_O2 win0 65 1):byte) =
                s2n_elp_bytes_gcc13_O2 win0 65 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `s2n_elp_bytes_gcc13_O2 win0 65 1 < 256` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_bytelist v MOD 2 EXP 256 = num_of_bytelist v`
  ASSUME_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word 1:byte) = 1 /\ 1 MOD 2 EXP 8 = 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND;
                  s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(NUM_SUB_CONV ORELSEC NUM_ADD_CONV ORELSEC
                      NUM_MULT_CONV)) THEN
  ASM_REWRITE_TAC[EXP; DIV_1; MOD_1; MULT_CLAUSES; ADD_CLAUSES]);;

(* The window after the wildcard name has been found (the exact flag 0): the *)
(* 32 bytes of its value and the flag 1 at the second array                  *)

let S2N_FNMK_WIN_WILD = prove
 (`!(conn:int64) s win0 (v:byte list).
     LENGTH v = 32 /\
     read (memory :> bytes(word_add conn (word 1440),32)) s =
       s2n_elp_bytes_gcc13_O2 win0 0 32 /\
     read (memory :> bytelist(word_add conn (word 1472),32)) s = v /\
     read (memory :> bytes8(word_add conn (word 1504))) s =
       word(s2n_elp_bytes_gcc13_O2 win0 64 1) /\
     read (memory :> bytes8(word_add conn (word 1505))) s = word 1
     ==> read (memory :> bytes(word_add conn (word 1440),66)) s =
         s2n_prch_splice_gcc13_O2 win0 0 66
          [(32,32,num_of_bytelist v); (65,1,1)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add conn (word 1472),32)) s =
                num_of_bytelist v` ASSUME_TAC THENL
   [ASM_MESON_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN `num_of_bytelist v < 2 EXP 256` ASSUME_TAC THENL
   [MP_TAC(SPEC `v:byte list` NUM_OF_BYTELIST_BOUND) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`win0:num`; `64`] S2N_FNMK_ELP_LT) THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_FNMK_WIN_PARTS] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word(s2n_elp_bytes_gcc13_O2 win0 64 1):byte) =
                s2n_elp_bytes_gcc13_O2 win0 64 1` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `s2n_elp_bytes_gcc13_O2 win0 64 1 < 256` THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `num_of_bytelist v MOD 2 EXP 256 = num_of_bytelist v`
  ASSUME_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word 1:byte) = 1 /\ 1 MOD 2 EXP 8 = 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND;
                  s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV(NUM_SUB_CONV ORELSEC NUM_ADD_CONV ORELSEC
                      NUM_MULT_CONV)) THEN
  ASM_REWRITE_TAC[EXP; DIV_1; MOD_1; MULT_CLAUSES; ADD_CLAUSES]);;

(* The result -1 of a failed lookup is not 0: the implication of the         *)
(* postcondition about the window is then vacuous                            *)

let S2N_FNMK_M1_NE = prove
 (`~(word 4294967295:int64 = word 0)`,
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* AWS-LC's region at the end: the frame at NULL from those of the lookups   *)
(* (CHAIN: evp_md_ctx_frame mdr ko m0 (word 0) mn from the frames that end   *)
(* in mn), and the end of a path with it (END, with tac for the result).     *)
(* ------------------------------------------------------------------------- *)

let rec S2N_FNMK_CHAIN_TAC (asl,w as g) =
  let args = snd(strip_comb w) in
  let m0 = el 2 args and p = el 3 args and mn = el 4 args in
  if mn = m0 then MATCH_ACCEPT_TAC EVP_MD_CTX_FRAME_REFL g else
  let fth = snd(find (fun (_,th) -> match strip_comb(concl th) with
      (Const("evp_md_ctx_frame",_),[_;_;_;q;b]) -> b = mn && q = p
    | _ -> false) asl) in
  let mk = el 2 (snd(strip_comb(concl fth))) in
  (MATCH_MP_TAC EVP_MD_CTX_FRAME_TRANS THEN EXISTS_TAC mk THEN
   CONJ_TAC THENL [S2N_FNMK_CHAIN_TAC; ACCEPT_TAC fth]) g;;

let S2N_FNMK_END_TAC tac =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  FIRST [REWRITE_TAC[UNWIND_THM1] THEN S2N_FNMK_CHAIN_TAC THEN NO_TAC;
         tac; CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_FNMK_STATEMENT =
S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_FNMK_STATEMENT,
  let ex = S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  (* The same for the lookup, whose precondition has facts about the pieces *)
  let msim th =
    S2N_MIF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  (* The pieces of the map at the current state, from the frame so far *)
  let keep = W(fun (asl,w) -> S2N_MIF_UPDATE_TAC (rand w)) in
  let run = S2N_RUN_TAC (ex,[]) in
  (* A 32-bit argument register from the 64-bit one *)
  let wreg_tac tm =
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_FNMK_ZX_WORD];
      ALL_TAC] in
  (* Before s2n_stuffer_init copies the blob v: its data and size as words *)
  let blob_tac v =
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_FNMK_BLOB_FIELDS o check (fun th ->
      is_eq(concl th) && rand(concl th) = v)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    DISCH_THEN S2N_FNMK_TRANS_TAC in
  (* After it: the data and size of the stuffer at sp - 720 + a in sK *)
  let stuffer_tac v k a =
    let sk = mk_var("s"^string_of_int k,`:armstate`)
    and at = mk_comb(`word:num->int64`,mk_small_numeral a) in
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_FNMK_BLOB_FIELDS o check (fun th ->
      is_eq(concl th) && rand(concl th) = v && vfree_in sk (concl th) &&
      can (find_term ((=) at)) (concl th))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    DISCH_THEN(S2N_FNMK_BLOB_REWRITE_TAC v) in
  (* A branch on a byte through its zero extensions *)
  let pc_val_tac =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      FIRST_X_ASSUM(MP_TAC o CONV_RULE S2N_FNMK_VAL_CONV o check (fun th ->
        is_eq(concl th) && lhand(concl th) = pct)) THEN
      ASM_REWRITE_TAC[VAL_EQ_0] THEN DISCH_TAC) in
  let wl_tac ths =
    RULE_ASSUM_TAC(fun th ->
      if free_in `wl:num` (concl th) then REWRITE_RULE ths th else th) in
  (* The calls of s2n_find_cert_matches, for the key and the wildcard name *)
  let fcm_rest =
     [`cap:num`; `tbl:int64`; `keys:num->byte list`; `kp:num->int64`;
      `mvr:int64#num->num`; `mfound:byte list->bool`;
      `mdata:byte list->int64`; `mval:byte list->byte list`;
      `read (memory :> bytes(ka,kl)) s`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `mcf:int64`; `nwf:int64`; `dif:int64`;
      `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
      `fcf:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
      `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
      `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let fcm1 =
    keep THEN
    msim S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     ([`map:int64`;
       `word_add (word_sub stackpointer (word 720)) (word 80):int64`;
       `word_add conn (word 1440):int64`; `word_add conn (word 1504):int64`;
       `word_add (word_sub stackpointer (word 720)) (word 208):int64`;
       `word n:int32`; `key:byte list`] @ fcm_rest) 78
  and fcm2 =
    keep THEN
    msim S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     ([`map:int64`;
       `word_add (word_sub stackpointer (word 720)) (word 104):int64`;
       `word_add conn (word 1472):int64`; `word_add conn (word 1505):int64`;
       `word_add (word_sub stackpointer (word 720)) (word 464):int64`;
       `word wl:int32`; `wk:byte list`] @ fcm_rest) 125 in
  (* The callees with their constant arguments *)
  let skip_th = REWRITE_RULE[VAL_WORD_0; LE_0; ADD_CLAUSES; LT_REFL;
      WORD_ADD_0; ARITH_RULE `MAX 0 x = x`; WORD_VAL]
    (SPECL [`word_add (word_sub stackpointer (word 720)) (word 128):int64`;
            `word n:int32`; `word n:int32`; `word 0:int32`; `word 0:int32`]
      S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and cwh_th = REWRITE_RULE[VAL_WORD_0; LE_0; SUB_0; ADD_CLAUSES;
      WORD_ADD_0; S2N_FNMK_VAL_256]
    (SPECL [`word_add (word_sub stackpointer (word 720)) (word 128):int64`;
            `word_add (word_sub stackpointer (word 720)) (word 168):int64`;
            `word_add (word_sub stackpointer (word 720)) (word 208):int64`;
            `word 0:int32`; `word n:int32`; `key:byte list`;
            `word_add (word_sub stackpointer (word 720)) (word 464):int64`;
            `word 256:int32`; `word 0:int32`; `word 0:int32`]
      S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let cwh_sim =
    sim cwh_th
     [`read (memory :> bytes8 (word_add (word_sub stackpointer (word 720))
         (word 204))) s:byte`;
      `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 112 in
  (* The final value of the conn word: bit-blasting, after the test of the *)
  (* two flags is decided                                                  *)
  let word_fin_tac =
    REWRITE_TAC[WORD_SUB_0; WORD_ZX_ZX_32_64] THEN
    CONV_TAC S2N_FNMK_VAL_CONV THEN
    SIMP_TAC[S2N_FNMK_H16; S2N_FNMK_VAL_BYTE; VAL_WORD_0; ARITH] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `wc0:byte = word 0` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> TRY(UNDISCH_TAC t))
     [`bit 5 (w0:int32)`; `~bit 5 (w0:int32)`] THEN
    CONV_TAC(EQT_INTRO o BITBLAST_RULE) in
  (* The two flag bytes at the state s0, from the fact about the window *)
  let bytes_tac =
    ASSUM_LIST(fun ths ->
      let ties = filter (fun th -> is_eq(concl th) &&
        (rand(concl th) = `e0:byte` || rand(concl th) = `wc0:byte`)) ths in
      FIRST_ASSUM(fun wth ->
        let c = concl wth in
        if is_eq c && rand c = `win0:num` && vfree_in `s0:armstate` c
        then
          let cs = CONJUNCTS(MATCH_MP S2N_FNMK_WIN_FIELDS wth) in
          MAP_EVERY (fun th -> ASSUME_TAC(REWRITE_RULE ties th))
                    [el 2 cs; el 3 cs]
        else failwith "bytes_tac")) in
  (* The part number i (0: the exact array, 1: the wildcard array) of the  *)
  (* window at the current state, as a fact of its own: the call of the    *)
  (* lookup writes the other array and the flag of its own and drops the   *)
  (* fact about the whole window                                           *)
  let piece_tac i =
    W(fun (asl,w) ->
      let s = rand w in
      FIRST_ASSUM(fun wth ->
        let c = concl wth in
        if is_eq c && rand c = `win0:num` && rand(lhand c) = s &&
           can (find_term ((=) `66`)) c
        then ASSUME_TAC(el i (CONJUNCTS(MATCH_MP S2N_FNMK_WIN_FIELDS wth)))
        else failwith "piece_tac")) in
  (* The value of the key k found in the map has 32 bytes *)
  let len_tac k =
    FIRST_ASSUM(MP_TAC o SPEC k o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `mval:byte list->byte list`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "ensures"))
              (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] in
  (* The window after the lookup of the key or of the wildcard name that   *)
  (* found its value: the lemmas that put the pieces together              *)
  let win_exact =
    W(fun (asl,w) ->
      let s = rand(lhand w) in
      MP_TAC(SPECL [`conn:int64`; s; `win0:num`;
                    `(mval:byte list->byte list) key`] S2N_FNMK_WIN_EXACT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC])
  and win_wild =
    W(fun (asl,w) ->
      let s = rand(lhand w) in
      MP_TAC(SPECL [`conn:int64`; s; `win0:num`;
                    `(mval:byte list->byte list) wk`] S2N_FNMK_WIN_WILD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]) in
  (* From the label join4 (after a lookup that succeeded) to the return: *)
  (* the bit server_name_used, set if it was set or from the two flags   *)
  let join_tac wtac =
    ASM_CASES_TAC `bit 5 (w0:int32)` THEN run THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THENL
     [ALL_TAC;
      W(fun (asl,w) ->
        MP_TAC(SPECL [`conn:int64`; rand w] S2N_FNMK_READ_BYTES16)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    run THEN S2N_FNMK_END_TAC (FIRST [wtac; word_fin_tac])
  (* A lookup that failed: the result is -1 *)
  and fail_tac =
    run THEN S2N_FNMK_END_TAC (REWRITE_TAC[S2N_FNMK_M1_NE] THEN NO_TAC) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sn:byte list`; `w0:int32`; `e0:byte`;
    `wc0:byte`; `config:int64`; `map:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `slf:int64`;
    `tlf:int64`; `tl:int64`; `tt:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `cap:num`; `tbl:int64`; `keys:num->byte list`;
    `kp:num->int64`; `mvr:int64#num->num`;
    `mfound:byte list->bool`; `mdata:byte list->int64`;
    `mval:byte list->byte list`; `mcf:int64`; `nwf:int64`; `dif:int64`;
    `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
    `fcf:int64`; `mds:num->int64`; `H:num->byte list->byte list`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `m:num`; `win0:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let slc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN
    LABEL_TAC "strlen" (REWRITE_RULE[s2n_alpns_strlen_contract] slc) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `(s2n_elp_bytes_gcc13_O2 win0 64 1 = 0 <=> e0:byte = word 0) /\
    (s2n_elp_bytes_gcc13_O2 win0 65 1 = 0 <=> wc0:byte = word 0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_FNMK_ELP_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_FNMC_WIN; S2N_CHV2_FNMC_W0; S2N_CHV2_NODOT;
              LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `HD sn = word 0:byte` THEN ASM_REWRITE_TAC[] THENL
   [(* An empty name: the result is 0 *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_FNMK_BYTELIST_HEAD o
      REWRITE_RULE[ARITH_RULE `256 = SUC 255`] o check (fun th ->
        is_eq(concl th) && rand(concl th) = `sn:byte list`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex (1--12) THEN S2N_FNMK_END_TAC NO_TAC;
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The two flag bytes from the window (the ghosts e0 and wc0 are tied to  *)
  (* them): the loads of the flags need facts at their own addresses         *)
  bytes_tac THEN
  (* The name: the bytes before the first NUL, and its length n *)
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_FNMK_BYTELIST_HEAD o
    REWRITE_RULE[ARITH_RULE `256 = SUC 255`] o check (fun th ->
      is_eq(concl th) && rand(concl th) = `sn:byte list`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `LENGTH(sn:byte list) = 256 /\
    read (memory :> bytes(word_add conn (word 2128),256)) s0 =
    num_of_bytelist sn`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `sn:byte list` &&
      vfree_in `s0:armstate` (concl th))) THEN
    SIMP_TAC[READ_BYTELIST_EQ_BYTES];
    ALL_TAC] THEN
  ABBREV_TAC `n = s2n_stc_index (word 0) (sn:byte list)` THEN
  MP_TAC(ISPECL [`sn:byte list`; `word 0:byte`] S2N_FNMK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `EL 0 (sn:byte list) = word 0` THEN
    UNDISCH_TAC `~(HD sn = word 0:byte)` THEN REWRITE_TAC[EL];
    ALL_TAC] THEN
  ABBREV_TAC `N = num_of_bytelist(sn:byte list)` THEN
  (* The bytes of the string as strlen needs them *)
  SUBGOAL_THEN
   `(!k. k < n ==> ~(((N MOD 2 EXP (8 * (n + 1))) DIV 2 EXP (8 * k))
                     MOD 256 = 0)) /\
    ((N MOD 2 EXP (8 * (n + 1))) DIV 2 EXP (8 * n)) MOD 256 = 0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k. k < n + 1
          ==> ((N MOD 2 EXP (8 * (n + 1))) DIV 2 EXP (8 * k)) MOD 256 =
              val(EL k (sn:byte list))`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[S2N_FNMK_BYTE_MOD] THEN EXPAND_TAC "N" THEN
      MATCH_MP_TAC S2N_FNMK_BYTE_OF_LIST THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `k < n + 1` THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `k < n` THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n < n + 1`] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[VAL_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word 2128),n + 1)) s0 =
    N MOD 2 EXP (8 * (n + 1))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `N:num` &&
         vfree_in `s0:armstate` (concl th)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* The name itself, as a list in memory *)
  ABBREV_TAC `name = SUB_LIST(0,n) (sn:byte list)` THEN
  SUBGOAL_THEN
   `LENGTH(name:byte list) = n /\
    read (memory :> bytelist(word_add conn (word 2128),n)) s0 = name /\
    read (memory :> bytes(word_add conn (word 2128),n)) s0 =
    num_of_bytelist name`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "name" THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      EXPAND_TAC "name" THEN MATCH_MP_TAC S2N_FNMK_BYTELIST_PREFIX THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      MESON_TAC[READ_BYTELIST_EQ_BYTES]];
    ALL_TAC] THEN
  ABBREV_TAC `key = MAP s2n_bctl_tolower (name:byte list)` THEN
  SUBGOAL_THEN `s2n_fnmc_key_gcc13_O2 sn = key` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fnmc_key_gcc13_O2; s2n_fnmc_name_gcc13_O2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* Arithmetic facts and addresses that are not 0 *)
  SUBGOAL_THEN `~(255 < n) /\ n < 2 EXP 32 /\ val(word n:int64) = n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(UNDISCH_TAC `n < 256` THEN ARITH_TAC) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n < 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_FNMK_FRAME_NONZERO_TAC [56; 80; 104; 128; 168; 208; 464] THEN
  MP_TAC(SPECL [`conn:int64`; `2128`] S2N_FNMK_CONN_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                  DISCH_TAC] THEN
  (* strlen *)
  ARM_STEPS_TAC ex (1--7) THEN
  RULE_ASSUM_TAC(CONV_RULE S2N_FNMK_VAL_CONV) THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (8--12) THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "strlen" ex
   [`word_add conn (word 2128):int64`; `n:num`;
    `N MOD 2 EXP (8 * (n + 1))`; `read X30 s`] 17 THEN
  (* The blob on the name *)
  ARM_STEPS_TAC ex (18--21) THEN
  wreg_tac `read W2 s21 = word n:int32` THEN
  sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 56):int64`;
    `word_add conn (word 2128):int64`; `word n:int32`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] 22 THEN
  ARM_STEPS_TAC ex (23--26) THEN
  S2N_PC_TAC[S2N_FNMK_HI255; MATCH_MP S2N_FNMK_VAL_N
    (ASSUME `n < 256`)] THEN
  ARM_STEPS_TAC ex (27--37) THEN
  S2N_PC_TAC[MATCH_MP S2N_FNMK_VAL_N (ASSUME `n < 256`)] THEN
  (* The copy of the name to the frame *)
  ARM_STEPS_TAC ex (38--41) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
    MATCH_MP S2N_FNMK_ZX_WORD32 (ASSUME `n < 2 EXP 32`)]) THEN
  sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 208):int64`;
    `word_add conn (word 2128):int64`; `word n:int64`;
    `num_of_bytelist(name:byte list)`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] 42 THEN
  ARM_STEPS_TAC ex [43] THEN S2N_PC_TAC[VAL_EQ_0] THEN
  (* The blob on the copy, and its lower case: the key *)
  ARM_STEPS_TAC ex (44--51) THEN
  wreg_tac `read W2 s51 = word n:int32` THEN
  sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 80):int64`;
    `word_add (word_sub stackpointer (word 720)) (word 208):int64`;
    `word n:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 52 THEN
  ARM_STEPS_TAC ex (53--55) THEN
  S2N_FNMK_FRAME_BOUND_TAC 208 `n:num` THEN
  SUBGOAL_THEN `val(word n:int32) = n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add (word_sub stackpointer (word 720))
      (word 208),n)) s55 = name`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  sim S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 80):int64`;
    `word_add (word_sub stackpointer (word 720)) (word 208):int64`;
    `word n:int32`; `name:byte list`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlf:int64`; `tl:int64`; `tt:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] 56 THEN
  (* The stuffer on the key, written up to its end *)
  ARM_STEPS_TAC ex (57--64) THEN
  ABBREV_TAC `blob80 = read (memory :> bytes(word_add
    (word_sub stackpointer (word 720)) (word 80),24)) s64` THEN
  blob_tac `blob80:num` THEN
  sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 128):int64`;
    `word_add (word_sub stackpointer (word 720)) (word 80):int64`;
    `blob80:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 65 THEN
  stuffer_tac `blob80:num` 65 128 THEN
  ARM_STEPS_TAC ex (66--69) THEN wreg_tac `read W1 s69 = word n:int32` THEN
  sim skip_th
   [`read (memory :> bytes8 (word_add (word_sub stackpointer (word 720))
       (word 164))) s:byte`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 70 THEN
  (* The lookup of the key *)
  ARM_STEPS_TAC ex (71--77) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_FNMK_MATCHES_SPLIT) THEN
  ASM_CASES_TAC `(mfound:byte list->bool) key` THENL
   [(* The key is in the map: its certificates, and the bit *)
    piece_tac 1 THEN len_tac `key:byte list` THEN
    fcm1 THENL [join_tac win_exact; fail_tac];
    ALL_TAC] THEN
  fcm1 THENL [ALL_TAC; fail_tac] THEN
  ASM_CASES_TAC `e0:byte = word 0` THENL
   [ALL_TAC;
    (* The flag of the exact match was set before: only the bit *)
    run THEN pc_val_tac THEN join_tac NO_TAC] THEN
  (* The wildcard name, in a second buffer of 256 bytes *)
  ARM_STEPS_TAC ex (79--97) THEN wreg_tac `read W2 s97 = word 256:int32` THEN
  sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 104):int64`;
    `word_add (word_sub stackpointer (word 720)) (word 464):int64`;
    `word 256:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 98 THEN
  ARM_STEPS_TAC ex (99--106) THEN
  ABBREV_TAC `blob104 = read (memory :> bytes(word_add
    (word_sub stackpointer (word 720)) (word 104),24)) s106` THEN
  blob_tac `blob104:num` THEN
  sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add (word_sub stackpointer (word 720)) (word 168):int64`;
    `word_add (word_sub stackpointer (word 720)) (word 104):int64`;
    `blob104:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 107 THEN
  stuffer_tac `blob104:num` 107 168 THEN
  ARM_STEPS_TAC ex (108--111) THEN
  S2N_FNMK_FRAME_BOUND_TAC 464 `256` THEN
  SUBGOAL_THEN `1 + n <= 256` ASSUME_TAC THENL
   [UNDISCH_TAC `n < 256` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `wk = s2n_cwh_wildcard_gcc13_O2 key` THEN
  ABBREV_TAC `wl = LENGTH(wk:byte list)` THEN
  SUBGOAL_THEN `~(wl = 0) /\ wl <= 256 /\ val(word wl:int32) = wl`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(wl = 0) /\ wl <= 256` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `LENGTH(key:byte list) = n` ASSUME_TAC THENL
       [UNDISCH_TAC `MAP s2n_bctl_tolower name = key` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[LENGTH_MAP];
        ALL_TAC] THEN
      MP_TAC(SPECL [`word 46:byte`; `key:byte list`] S2N_FNMK_INDEX_LE) THEN
      MP_TAC(SPEC `key:byte list` S2N_FNMK_WILDCARD_LENGTH) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `n < 256` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `wl <= 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `s2n_stc_index (word 46) key = LENGTH(key:byte list)` THENL
   [(* No dot in the key: the result is 0 *)
    cwh_sim THEN run THEN S2N_FNMK_END_TAC NO_TAC;
    ALL_TAC] THEN
  (* The lookup of the wildcard name, of wl bytes *)
  cwh_sim THEN ARM_STEPS_TAC ex (113--116) THEN
  wl_tac[WORD_SUB_0; WORD_ZX_ZX_32_64] THEN
  ARM_STEPS_TAC ex [117] THEN S2N_PC_TAC[] THEN
  ARM_STEPS_TAC ex (118--124) THEN wl_tac[WORD_ZX_ZX_32_64] THEN
  ASM_CASES_TAC `(mfound:byte list->bool) wk` THENL
   [piece_tac 0 THEN len_tac `wk:byte list` THEN
    (fcm2 THENL [join_tac win_wild; fail_tac]);
    fcm2 THENL [join_tac NO_TAC; fail_tac]]);;
