(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_full_record_codes_spec.ml: the theorem   *)
(* of s2n_read_full_record_keep_spec.ml with the error code of every way in  *)
(* which the function fails (see that file).                                 *)
(*                                                                           *)
(* The proof is that of s2n_read_full_record_proof.ml, in four parts by the  *)
(* points of the code where they start (S2N_RFC_TAIL: the tail from the test *)
(* of isSSLv2, with s2n_record_parse by the theorem of                       *)
(* s2n_record_parse_spec.ml (S2N_RFC_PARSE) and s2n_tls13_parse_record_type; *)
(* S2N_RFC_BODY: the fragment, with s2n_stuffer_rewind_read,                 *)
(* s2n_recv_buffer_in and s2n_recv_in_init; S2N_RFC_HDR: the header, with    *)
(* s2n_record_header_parse; and the entry), each a theorem about the rest of *)
(* the function with its stack frame set up, with the names of the lemmas    *)
(* and tactics prefixed S2N_RFC_ (those of the committed proof, copied; the  *)
(* tactics that call a callee by its theorem were changed as follows).       *)
(*                                                                           *)
(* The changes: the parts stop before the error blinding after a failed      *)
(* parse of the header (at 514280) or of the record (at 514296) and say what *)
(* the error code is there (S2N_ERR_BAD_MESSAGE: the failure of the header   *)
(* parse; not of the blocked type: the failures of the record parse, which   *)
(* S2N_RFC_PARSE merges as S2N_RFR_PARSE did, but keeping that they are not  *)
(* of the blocked type). The entry applies the contract of the error         *)
(* blinding s2n_blinding_contract_ek_gcc13_O2 there, whose postcondition is  *)
(* weakened to what it says about the return and the code (the code after    *)
(* is the one before or is not ignored by the blinding, hence not of the     *)
(* blocked type if the one before is not). The receive of the missing bytes  *)
(* of the header and of the fragment is called by the theorem of the fair    *)
(* variant of s2n_recv_buffer_in (S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_    *)
(* SUBROUTINE_CORRECT, with the flag fair), and s2n_stuffer_copy and         *)
(* s2n_recv_in_init by those of their EK variants (the error code of the     *)
(* receive is kept when they succeed: their last variable e0 is the code at  *)
(* the call, abbreviated first so that the fact is carried through the       *)
(* steps).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The codes of the failing outcomes of the callees are not of the blocked   *)
(* type, and a code that the error blinding does not ignore is not either.   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_NB_CODES = prove
 (`~s2n_rfc_blocked_type (word S2N_ERR_ENCRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_DECRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_BAD_MESSAGE) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_RECORD_LIMIT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_STUFFER_OUT_OF_DATA) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_SAFETY) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_INTEGER_OVERFLOW) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_CLOSED) /\
   ~s2n_rfc_blocked_type (word S2N_ERR_IO)`,
  REWRITE_TAC[s2n_rfc_blocked_type; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_RFC_USHR_ISHR = prove
 (`!e:int32. word_ushr e 26 = word 3 ==> word_ishr e 26 = word 3`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_RFC_NOT_IGNORED_NB = prove
 (`!e. ~s2n_blinding_ignored_gcc13_O2 e ==> ~s2n_rfc_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_blinding_ignored_gcc13_O2;
                           s2n_rfc_blocked_type] THEN
  MATCH_MP_TAC(TAUT `(a ==> b) ==> ~b ==> ~a`) THEN
  DISCH_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_RFC_USHR_ISHR THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_32] THEN
  FIRST_X_ASSUM(MP_TAC) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words: the carry flag of a 32-bit subtraction, values of     *)
(* small words, zero and sign extensions, the CSEL of the smaller of two     *)
(* lengths, and subregions.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_RFC_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFC_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The test of a byte (loaded with ldrb) against a constant *)

let S2N_RFC_BYTE_EQ = prove
 (`!x:byte n.
     n < 256
     ==> (val(word_sub (word_zx(word_zx(word_zx x:int32):int64):int32)
                       (word n):int32) = 0 <=> x = word n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8;
              DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 32 = val x /\
                val(x:byte) MOD 2 EXP 64 = val x /\
                n MOD 2 EXP 32 = n /\ n MOD 2 EXP 8 = n`
  (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFC_BYTE_EQ_34 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `34`] S2N_RFC_BYTE_EQ)
                   (ARITH_RULE `34 < 256`))
and S2N_RFC_BYTE_EQ_23 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `23`] S2N_RFC_BYTE_EQ)
                   (ARITH_RULE `23 < 256`));;

(* Chains of zero extensions *)

let S2N_RFC_WORD_ZX_ZX = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> word_zx(word_zx x:N word):P word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:M word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let S2N_RFC_ZX_CONV =
  SIMP_CONV[WORD_ZX_ZX; S2N_RFC_WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_RFC_ZX16_64 = WORD_BLAST
 `word_zx(word_zx(x:int16):int32):int64 = word_zx x`;;

(* The sign bit of the first header byte (loaded with ldrsb) *)

let S2N_RFC_SX_BIT = WORD_BLAST
 `bit 31 (word_zx (word_zx (word_sx (t:byte):int32):int64):int32) <=>
  bit 7 t`;;

(* The csel of the smaller of a and the zero-extended length l *)

let S2N_RFC_CSEL_LE = prove
 (`!a:int32 l:int16.
     val(word_zx l:int32) = val l /\ val l <= val a
     ==> (if ~(&(val a) - &(val l):int = &(val(word_sub a (word_zx l))) /\
              ~(val(word_sub a (word_zx l)) = 0))
          then a else word_zx l) = word_zx l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub a (word_zx l:int32)) = val a - val(l:int16)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC);;

let S2N_RFC_CSEL_LT = prove
 (`!a:int32 l:int16.
     val(word_zx l:int32) = val l /\ val a < val l
     ==> (if ~(&(val a) - &(val l):int = &(val(word_sub a (word_zx l))) /\
              ~(val(word_sub a (word_zx l)) = 0))
          then a else word_zx l) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&(val(a:int32)) - &(val(l:int16)):int =
                  &(val(word_sub a (word_zx l))))`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_POS]);;

(* The csel of the smaller of two 32-bit values a and b *)

let S2N_RFC_CSEL32_LE = prove
 (`!a b:int32.
     val b <= val a
     ==> (if ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
              ~(val(word_sub a b) = 0))
          then a else b) = b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_sub a b:int32) = val a - val b` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC);;

let S2N_RFC_CSEL32_LT = prove
 (`!a b:int32.
     val a < val b
     ==> (if ~(&(val a) - &(val b):int = &(val(word_sub a b)) /\
              ~(val(word_sub a b) = 0))
          then a else b) = a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&(val(a:int32)) - &(val(b:int32)):int =
                  &(val(word_sub a b)))`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_POS]);;

(* Subregions of a region and a pointer into a blob *)

let S2N_RFC_NONOVERLAPPING_SUB = prove
 (`!(a:int64) m i n (x:int64) k.
     nonoverlapping (a,m) (x,k) /\ i + n <= m
     ==> nonoverlapping (word_add a (word i),n) (x,k) /\
         nonoverlapping (x,k) (word_add a (word i),n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[NONOVERLAPPING_SYM]
   `nonoverlapping (p:int64,n) (q,k) ==>
    nonoverlapping (p,n) (q,k) /\ nonoverlapping (q,k) (p,n)`) THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `x:int64`; `k:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  REWRITE_TAC[contained] THEN CONTAINED_TAC);;

let S2N_RFC_NONNULL = prove
 (`!(bdata:int64) (brc:int32) (bsize:int32).
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bsize
     ==> ~(word_add bdata (word(val brc)) = word 0) /\
         val(word_add bdata (word(val brc))) = val bdata + val brc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add bdata (word(val(brc:int32)))) =
                val(bdata:int64) + val brc` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(brc:int32) MOD 2 EXP 64 = val brc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about lists and byte lists in memory, and the stream of the        *)
(* record: the header bytes hb in header_in, then the unread bytes ub of     *)
(* buffer_in, then the input of the receive callback.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n m p.
     m + p <= n ==> SUB_LIST(m,p) (SUB_LIST(j,n) l) = SUB_LIST(j + m,p) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
  INDUCT_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `0`; `p:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN GEN_TAC THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `m:num`; `p:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_RFC_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFC_SUB_LIST_APPEND_LEFT = prove
 (`!(l:A list) m p q.
     p + q <= LENGTH l ==> SUB_LIST(p,q) (APPEND l m) = SUB_LIST(p,q) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND] THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; LE_SUC] THEN
    ASM_SIMP_TAC[]]);;

let S2N_RFC_SUB_LIST_APPEND_0 = prove
 (`!(l1:A list) l2 n.
     SUB_LIST(0,LENGTH l1 + n) (APPEND l1 l2) = APPEND l1 (SUB_LIST(0,n) l2)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFC_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFC_BYTELIST_APPEND = prove
 (`!(a:int64) m n l1 l2 s.
     read (memory :> bytelist(a,m)) s = l1 /\
     read (memory :> bytelist(word_add a (word m),n)) s = l2
     ==> read (memory :> bytelist(a,m + n)) s = APPEND l1 l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = m /\ LENGTH(l2:byte list) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_RFC_LENGTH_BYTELIST]; ALL_TAC] THEN
  MP_TAC(INST [`a:int64`,`pc:int64`; `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; GSYM READ_COMPONENT_COMPOSE]);;

let S2N_RFC_BYTELIST_SPLIT = prove
 (`!(a:int64) m n l s.
     read (memory :> bytelist(a,m + n)) s = l
     ==> read (memory :> bytelist(a,m)) s = SUB_LIST(0,m) l /\
         read (memory :> bytelist(word_add a (word m),n)) s =
         SUB_LIST(m,n) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`;
                 `read (memory :> bytelist(a:int64,m)) s`;
                 `read (memory :> bytelist(word_add (a:int64) (word m),n)) s`;
                 `s:armstate`] S2N_RFC_BYTELIST_APPEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `s:armstate`]
                S2N_RFC_LENGTH_BYTELIST) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word m)`; `n:num`; `s:armstate`]
                S2N_RFC_LENGTH_BYTELIST) THEN
  SPEC_TAC(`read (memory :> bytelist(word_add (a:int64) (word m),n)) s`,
           `l2:byte list`) THEN
  SPEC_TAC(`read (memory :> bytelist(a:int64,m)) s`,`l1:byte list`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH];
    MP_TAC(ISPECL [`l1:byte list`; `l2:byte list`; `0`;
                   `LENGTH(l2:byte list)`]
                  S2N_RFC_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN SIMP_TAC[]]);;

let S2N_RFC_BYTES_OF_LIST = prove
 (`!(a:int64) n k l s.
     read (memory :> bytelist(a,n)) s = l /\ k <= n
     ==> read (memory :> bytes(a,k)) s = num_of_bytelist(SUB_LIST(0,k) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_RFC_BYTELIST_SPLIT) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

let S2N_RFC_LIST_OF_BYTES = prove
 (`!(a:int64) l s.
     read (memory :> bytes(a,LENGTH l)) s = num_of_bytelist l
     ==> read (memory :> bytelist(a,LENGTH l)) s = l`,
  SIMP_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFC_BYTELIST_HD = prove
 (`!(a:int64) n h l s.
     read (memory :> bytelist(a,SUC n)) s = CONS h l
     ==> read (memory :> bytes8 a) s = h`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT; CONS_11] THEN
  MESON_TAC[]);;

let S2N_RFC_BYTELIST5_HD =
  CONV_RULE(ONCE_DEPTH_CONV NUM_SUC_CONV)
   (SPEC `4` (SPEC `a:int64` S2N_RFC_BYTELIST_HD));;

(* The 5 header bytes: hb, then the first k bytes of the stream after it *)

let S2N_RFC_HEADER_LEMMA = prove
 (`!(hb:byte list) ub l m h k t v len.
     LENGTH hb = h /\ h <= 5 /\ k = 5 - h /\ k <= LENGTH ub + m /\
     m <= LENGTH l /\
     (5 <= LENGTH(APPEND hb (APPEND ub l))
      ==> SUB_LIST(0,5) (APPEND hb (APPEND ub l)) =
          CONS t (APPEND (tls_u16 v) (tls_u16 len)))
     ==> APPEND hb (SUB_LIST(0,k) (APPEND ub (SUB_LIST(0,m) l))) =
         CONS t (APPEND (tls_u16 v) (tls_u16 len))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SUB_LIST(0,k) (APPEND ub (SUB_LIST(0,m) l)) =
                SUB_LIST(0,k) (APPEND (ub:byte list) l)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`APPEND (ub:byte list) (SUB_LIST(0,m) l)`;
                   `SUB_LIST(m,LENGTH l - m) (l:byte list)`; `0`; `k:num`]
                  S2N_RFC_SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; SUB_LIST_TOPSPLIT; ADD_CLAUSES;
                LENGTH_APPEND; LENGTH_SUB_LIST] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUB_0; ARITH_RULE `m <= n ==> MIN m n = m`] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hb:byte list`; `APPEND (ub:byte list) l`; `k:num`]
                S2N_RFC_SUB_LIST_APPEND_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `h + 5 - h = 5` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC);;

let S2N_RFC_CONS5_SUB_LIST = prove
 (`!(t:byte) v len x (y:byte list).
     SUB_LIST(5,x) (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) y) =
     SUB_LIST(0,x) y`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))`;
                 `y:byte list`; `0`; `x:num`]
         S2N_RFC_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the weakening of a postcondition, the fields of the peer in the   *)
(* crypto parameters p (regions inside p), and the keyed MAC state, which    *)
(* depends only on its 432 bytes (as in s2n_record_parse_proof.ml): it is    *)
(* carried through the code frozen, as a fact about any state with those     *)
(* bytes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_POST_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) (C:A->A->bool) (Q:A->bool) (Q':A->bool).
     (!x. Q x ==> Q' x) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_RFC_PEER_SUB = prove
 (`!mode (p:int64) a b n (x:int64) k.
     a + n <= s2n_crypto_parameters_size /\
     b + n <= s2n_crypto_parameters_size /\
     nonoverlapping (p,s2n_crypto_parameters_size) (x,k)
     ==> nonoverlapping (s2n_record_parse_peer_gcc13_O2 mode p a b,n) (x,k) /\
         nonoverlapping (x,k) (s2n_record_parse_peer_gcc13_O2 mode p a b,n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  MATCH_MP_TAC S2N_RFC_NONOVERLAPPING_SUB THEN
  EXISTS_TAC `s2n_crypto_parameters_size:num` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RFC_PEER_ADD = prove
 (`!mode (p:int64) a b c.
     word_add (s2n_record_parse_peer_gcc13_O2 mode p a b) (word c) =
     s2n_record_parse_peer_gcc13_O2 mode p (a + c) (b + c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_record_parse_peer_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let S2N_RFC_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_RFC_SUBREADS = prove
 (`!(a:int64) n k s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s'
     ==> (k + 8 <= n
          ==> read (memory :> bytes64(word_add a (word k))) s =
              read (memory :> bytes64(word_add a (word k))) s') /\
         (k + 4 <= n
          ==> read (memory :> bytes32(word_add a (word k))) s =
              read (memory :> bytes32(word_add a (word k))) s') /\
         (k + 2 <= n
          ==> read (memory :> bytes16(word_add a (word k))) s =
              read (memory :> bytes16(word_add a (word k))) s') /\
         (k + 1 <= n
          ==> read (memory :> bytes8(word_add a (word k))) s =
              read (memory :> bytes8(word_add a (word k))) s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  MATCH_MP_TAC S2N_RFC_SUBREAD THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[]);;

let S2N_RFC_KEYED_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m st ictx ikctx octx okctx alg key s s'.
     read (memory :> bytes(st,432)) s = read (memory :> bytes(st,432)) s'
     ==> (s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s <=>
          s2n_hmac_keyed_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
              s2n_hash_state_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  W(fun (asl,w) ->
    let sv = `s:armstate` in
    let reads = setify(find_terms (fun t ->
      match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const(c,_),_))),s) ->
          s = sv && mem c ["bytes8";"bytes16";"bytes32";"bytes64"]
      | _ -> false) w) in
    let eqth = hd(map snd asl) in
    let one t =
      let comp = rand(rand(rator t)) in
      let c = fst(dest_const(rator comp)) and a = rand comp in
      let st,k = match a with
          Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),n)) ->
            b, dest_small_numeral n
        | _ -> a, 0 in
      let th = SPECL [st; `432`; mk_small_numeral k; sv; `s':armstate`]
                 S2N_RFC_SUBREADS in
      let th1 = MP th eqth in
      let idx = assoc c ["bytes64",0; "bytes32",1; "bytes16",2; "bytes8",3] in
      let th2 = el idx (CONJUNCTS th1) in
      let th3 = MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2)))) in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3 in
    REWRITE_TAC(map one reads)));;

(* The keyed state of the null cipher's MAC under a condition P (that c is  *)
(* s2n_null_cipher), frozen on the 432 bytes at mac                         *)

let S2N_RFC_KEYED_FROZEN = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool)
    (H:num->byte list->byte list) m mac ictx ikctx octx okctx key P s0.
     (P ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx octx okctx
              0 key s0)
     ==> (P ==> !s. read (memory :> bytes(mac,432)) s =
                    read (memory :> bytes(mac,432)) s0
                    ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H m mac ictx ikctx
                          octx okctx 0 key s)`,
  MESON_TAC[S2N_RFC_KEYED_FRAME]);;

(* ------------------------------------------------------------------------- *)
(* s2n_record_parse with its failures merged and its success stated with the *)
(* plaintext pt (s2n_read_full_record_open_gcc13_O2): the result is -1, or 0 *)
(* with in holding pt from its start, the sequence number incremented,       *)
(* in_status 1 and the tainted flag of in set.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_PARSE_POST =
 `\s. read PC s = (returnaddress:int64) /\
      read (memory :> bytes64(word_add (conn:int64)
             (word s2n_connection__client))) s = (cp:int64) /\
      read (memory :> bytes64(word_add conn
             (word s2n_connection__server))) s = (spp:int64) /\
      read (memory :> bytes32(word_add conn
             (word s2n_connection__header_in__read_cursor))) s = word 0 /\
      ((read X0 s = word 0xffffffff /\
        ~s2n_rfc_blocked_type
          (read (memory :> bytes32(word_add (tlsb:int64)
                                    (word tls_s2n_errno))) s)) \/
       ?pt m'.
         read X0 s = word 0 /\
         s2n_read_full_record_open_gcc13_O2 pc (c:int64) (t:byte) (v:int16)
          (len:int16) (ct:byte list) (ivb:byte list) (seq:byte list) (a:num)
          (k:byte list) (actx:int64) (ictx:int64) (octx:int64)
          (aeadv:num->int64->(num#byte list)option)
          (blkv:num->int64->num option) (cipv:num->int64->C option)
          (ko:num->K)
          (OPEN:num->byte list->byte list->byte list->byte list->
                (byte list)option)
          (mdr:num->int64->num->byte list->bool) (m:num) m' pt /\
         read (memory :> bytes(ka:int64,kl:num)) s = m' /\
         (c = word(pc + data_s2n_null_cipher)
          ==> s2n_hmac_keyed_gcc13_O2 pc (mds:num->int64) mdr
                (H:num->byte list->byte list) m' (mac:int64) ictx
                (ikctx:int64) octx (okctx:int64) 0 (mkey:byte list) s) /\
         tls_num seq + 1 < 2 EXP 64 /\
         read (memory :> bytelist(seqp:int64,8)) s =
         tls_uint 8 (tls_num seq + 1) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in__read_cursor))) s = word 0 /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in__write_cursor))) s =
         word(LENGTH pt) /\
         read (memory :> bytelist(idata:int64,LENGTH pt)) s = pt /\
         LENGTH pt <= val len /\
         read (memory :> bytes8(word_add conn
                (word s2n_connection__in__tainted))) s =
         word_or (ifl:byte) (word 4) /\
         read (memory :> bytes32(word_add conn
                (word s2n_connection__in_status))) s = word 1)`;;

let S2N_RFC_PARSE_STMT =
  let vs,bod =
    strip_forall S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let hyp,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let ens' = list_mk_comb(f,[el 0 args; el 1 args; S2N_RFC_PARSE_POST;
                             el 3 args]) in
  list_mk_forall(vs,mk_imp(hyp,ens'));;

let () = if frees S2N_RFC_PARSE_STMT <> [] then failwith "S2N_RFC_PARSE_STMT";;

let S2N_RFC_LENGTH_READ_BYTELIST = prove
 (`!(a:int64) n (M:int64->byte). LENGTH(read (bytelist(a,n)) M) = n`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; through; read;
              LENGTH_BYTELIST_OF_NUM]);;

(* The failing outcomes of s2n_record_parse give their code (S2N_ERR_        *)
(* DECRYPT, RECORD_LIMIT, ...: none of the blocked type)                     *)

let S2N_RFC_PARSE_FAIL_TAC =
  FIRST [STRIP_TAC THEN ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN NO_TAC;
         MESON_TAC[S2N_RFC_NB_CODES]];;

let S2N_RFC_PARSE = prove
 (S2N_RFC_PARSE_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (SPEC_ALL S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
  MATCH_MP_TAC S2N_RFC_POST_MONO THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "s2n_record_parse_result_gcc13_O2")) (concl th)))
  THEN
  REWRITE_TAC[s2n_record_parse_result_gcc13_O2;
              s2n_record_parse_stream_result_gcc13_O2;
              s2n_record_parse_aead_result_gcc13_O2;
              s2n_read_full_record_open_gcc13_O2] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_CASES_TAC `c = word(pc + data_s2n_null_cipher):int64` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `t:byte = word 23` THEN ASM_REWRITE_TAC[] THENL
     [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `tls_num(seq:byte list) + 1 < 2 EXP 64` THEN
    ASM_REWRITE_TAC[] THENL [ALL_TAC; S2N_RFC_PARSE_FAIL_TAC] THEN
    ASM_CASES_TAC `17535 < val(len:int16)` THEN ASM_REWRITE_TAC[] THENL
     [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
    STRIP_TAC THEN DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`ct:byte list`; `m':num`] THEN
    SUBGOAL_THEN `LENGTH(ct:byte list) = val(len:int16)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && rand(concl th) = `ct:byte list` &&
           can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "bytelist")) (lhand(concl th))
        then SUBST1_TAC(SYM th) else failwith "") THEN
      REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) (concl th))) THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `apv:byte = word 34 /\ ~(t:byte = word 23)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `val(len:int16) < 16` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `~(t:byte = word 23) \/ ~(v:int16 = word 0x303)` THEN
  ASM_REWRITE_TAC[] THENL [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `0x4100 < val(len:int16)` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFC_PARSE_FAIL_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_CASES_TAC `tls_num(seq:byte list) + 1 < 2 EXP 64` THEN
  ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN
  DISJ2_TAC THEN
  EXISTS_TAC `read (memory :> bytelist(idata:int64,val(len:int16) - 16)) s`
  THEN EXISTS_TAC `m':num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM; NOT_LT]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_RFC_LENGTH_READ_BYTELIST] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_rewind_read(stuffer, n) for a stuffer that is not NULL (as in *)
(* s2n_tls13_parse_record_type_proof.ml): after s2n_blob_validate, if the    *)
(* read cursor rc is below n it reports S2N_ERR_STUFFER_OUT_OF_DATA, and     *)
(* otherwise the read cursor becomes rc - n.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_REWIND = prove
 (`!stuffer n rc pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word_sub stackpointer (word 48),48;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_rewind_read) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val rc < val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_sub rc n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`,
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `rc:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(rc:int32) < val(n:int32)` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RFC_CS; NOT_LE] THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_apply_error_blinding(guard) for a guard that holds NULL    *)
(* (the guard of s2n_read_full_record after a success): it returns 0. It     *)
(* uses 80 bytes of stack.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_BLIND0 = prove
 (`!guard pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; guard,8] /\
     ~(guard = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_apply_error_blinding) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes64 guard) s = word 0)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)])`,
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`guard:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN X_GEN_TAC `stackpointer:int64` THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(guard:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Instances of the callees' theorems as they are called here:               *)
(* s2n_stuffer_rewind_read by 0, s2n_tls13_parse_record_type with the read   *)
(* cursor 0, s2n_recv_in_init with all the bytes written,                    *)
(* s2n_record_header_parse on header_in (the 5 bytes at header_in_data, read *)
(* cursor 0), s2n_stuffer_copy into header_in (with the frame of its copy of *)
(* the bytes in both of its cases) and s2n_record_parse (S2N_RFC_PARSE) on   *)
(* header_in and on in as the view of the len bytes of the record, with no   *)
(* flags.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_REWIND0 =
  let th = SPECL [`stuffer:int64`; `word 0:int32`] S2N_RFC_REWIND in
  GENL [`stuffer:int64`]
   (REWRITE_RULE[VAL_WORD_0; LT; WORD_SUB_0] th);;

let S2N_RFC_PRT =
  let th = SPEC_ALL
    S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`word 0:int32`,`rc:int32`] th in
  GENL [`stuffer:int64`; `rt:int64`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `l:byte list`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; SUB_0; LE_0] th');;

let S2N_RFC_RII_ALL =
  let th = SPEC_ALL S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`total:int32`,`written:int32`] th in
  GENL [`conn:int64`; `total:int32`; `bdata:int64`; `bsize:int32`;
        `brc:int32`; `bwc:int32`; `bfl:byte`; `ifl:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`]
   (REWRITE_RULE[LT_REFL; SUB_REFL; CONJUNCT1 LT] th');;

let S2N_RFC_RHP =
  let th = SPEC_ALL
    S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`word_add conn (word 1624):int64`,`bdata:int64`;
                  `word 5:int32`,`bsize:int32`; `word 0:int32`,`rc:int32`;
                  `word 5:int32`,`wc:int32`] th in
  GENL [`conn:int64`; `h:int64`; `t:byte`; `v:int16`; `len:int16`;
        `est:byte`; `apv:byte`; `fl:byte`; `lrv:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; S2N_RFC_VAL5;
                 LT_REFL; LE_REFL; LE_0] th');;

let S2N_RFC_COPY =
  let th0 = SPEC_ALL S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`word_add conn (word 1632):int64`,`to:int64`;
                  `word_add conn (word 1624):int64`,`tdata:int64`;
                  `word 5:int32`,`tsize:int32`] th0 in
  let th2 = REWRITE_RULE[S2N_RFC_VAL5] th1 in
  let th = GENL [`conn:int64`; `from:int64`; `len:int32`; `fdata:int64`;
                 `frc:int32`; `fwc:int32`; `x:num`; `twc:int32`;
                 `thwm:int32`; `tfl:byte`; `pc:num`; `returnaddress:int64`;
                 `stackpointer:int64`; `tga:int64`; `mmf:int64`;
                 `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
                 `e0:int32`] th2 in
  let vs,body = strip_forall(concl th) in
  let p,ens = dest_imp body in
  let c' = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
            ,,
            MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                       memory :> bytes(word_add (word_add conn (word 1632))
                                                (word 28),8);
                       memory :> bytes(word_add (word_add conn (word 1624))
                                                (word(val(twc:int32))),
                                       val(len:int32));
                       memory :> bytes(tlsb,libs2n_tls_size)]` in
  let ens' = mk_comb(rator ens,c') in
  prove(list_mk_forall(vs,mk_imp(p,ens')),
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC (rand ens) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
      TRY COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC;
      FIRST_X_ASSUM(fun pth -> ACCEPT_TAC(MP (SPECL vs th) pth))]);;

let S2N_RFC_VAL_ZX16 = prove
 (`!len:int16. val(word_zx len:int32) = val len`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC);;

let S2N_RFC_PARSE0 =
  let th = SPEC_ALL S2N_RFC_PARSE in
  let th' = INST [`word_add conn (word 1624):int64`,`hdata:int64`;
                  `word 5:int32`,`hsize:int32`; `word 0:int32`,`hrc:int32`;
                  `word 5:int32`,`hwc:int32`;
                  `word_zx(len:int16):int32`,`isize:int32`;
                  `word_zx(len:int16):int32`,`iwc:int32`;
                  `word 0:byte`,`ifl:byte`] th in
  let th'' = REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; S2N_RFC_VAL5;
                          S2N_RFC_VAL_ZX16; LT_REFL; LE_REFL; LE_0;
                          WORD_OR_0] th' in
  let vs = frees(concl th'') in
  let order = fst(strip_forall S2N_RFC_PARSE_STMT) in
  let vs' = filter (fun v -> mem v vs) order in
  GENL vs' th'';;

(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFC_AT t k is t at the state sk; S2N_RFC_SIM   *)
(* calls an image function by its theorem, S2N_RFC_NSIM by its theorem with  *)
(* the arguments named by the theorem's variables; S2N_RFC_CONTRACT_TAC lab  *)
(* args k calls by the contract labelled lab (args at the state of the call, *)
(* before the step k); S2N_RFC_COND_TAC splits on the condition of a         *)
(* conditional assumption left by a callee; S2N_RFC_WREG_TAC proves a fact   *)
(* about a W register from those about the X registers.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RFC_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC, th);;

let S2N_RFC_NSIM th alist k =
  let vs = fst(strip_forall(concl th)) in
  let args = map (fun v ->
    try assoc (fst(dest_var v)) alist
    with Failure _ -> v) vs in
  S2N_RFC_SIM th args k;;

let S2N_RFC_CONTRACT_TAC lab args k =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL (map (fun t -> S2N_RFC_AT t (k - 1)) args) th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
     ("s"^string_of_int k) THEN
    LABEL_TAC lab th);;

(* The postcondition of an EK variant (success ==> the code is as before,    *)
(* with the code abbreviated before the call) is resolved at the call, as    *)
(* its antecedent holds there and the next step would lose it                *)

let S2N_RFC_EK_RESOLVE_TAC k =
  let errk = S2N_RFC_AT `read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s` k in
  TRY(FIRST_X_ASSUM(fun th ->
        let c = concl th in
        if is_imp c && is_eq(rand c) && lhand(rand c) = errk then
          SUBGOAL_THEN (rand c) ASSUME_TAC THENL
           [MP_TAC th THEN ASM_REWRITE_TAC[]; ALL_TAC]
        else failwith "S2N_RFC_EK_RESOLVE_TAC"));;

let S2N_RFC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then
      let p,_ = dest_cond(concl th) in
      ASM_CASES_TAC p THENL
       [MP_TAC(REWRITE_RULE[ASSUME p] th);
        MP_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)] THEN
      STRIP_TAC
    else failwith "S2N_RFC_COND_TAC");;

let S2N_RFC_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFC_ZX_CONV THEN
    REWRITE_TAC[WORD_ZX_0] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY(CONV_TAC WORD_RULE); ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* S2N_RFC_RUN_TAC stops: S2N_RUN_TAC of common.ml, stopping also at the     *)
(* offsets in stops (the calls of the error blinding, which the entry does). *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RFC_RUN_TAC: no current state" in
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
    with Failure _ -> failwith "S2N_RFC_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RFC_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs) stops ->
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
                           failwith "S2N_RFC_RUN_TAC: TLS variable")
              | None -> failwith "S2N_RFC_RUN_TAC: TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The regions of the fields of the peer in p (the IV at ivp, the MAC state  *)
(* at mac, the sequence number at seqp and the AEAD context at key + 8) are  *)
(* disjoint from each region that p is disjoint from: S2N_RFC_PEER_FACTS_TAC *)
(* adds those facts for the nonoverlapping assumptions about p.              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_PEER_FACTS_TAC =
  let pp = `p:int64,952` in
  let fields =
   [`ivp:int64`,(`904`,`920`,`12`);
    `mac:int64`,(`40`,`472`,`432`);
    `seqp:int64`,(`936`,`944`,`8`);
    `word_add (key:int64) (word 8)`,(`16`,`32`,`8`)] in
  let peq (asl:(string*thm)list) x =
    snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && rand c = x &&
      (match strip_comb(lhand c) with
         (Const("s2n_record_parse_peer_gcc13_O2",_),_) -> true
       | _ -> false)) asl) in
  let le a n =
    EQT_ELIM(NUM_REDUCE_CONV
      (mk_binop `(<=):num->num->bool` (mk_binop `(+):num->num->num` a n)
                `952`)) in
  W(fun (asl,w) ->
    let regths = mapfilter (fun (_,th) ->
      let c = concl th in
      match strip_comb c with
        (Const("nonoverlapping",_),[l;r]) ->
          if l = pp then th
          else if r = pp then ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
          else failwith ""
      | _ -> failwith "") asl in
    let one (x,(a,b,n)) =
      let eqth =
        match x with
          Comb(Comb(Const("word_add",_),key),_) ->
            let th = peq asl key in
            let th1 = AP_THM (AP_TERM `word_add:int64->int64->int64` th)
                        `word 8:int64` in
            CONV_RULE(LAND_CONV(REWRITE_CONV[S2N_RFC_PEER_ADD] THENC
                                DEPTH_CONV NUM_ADD_CONV)) th1
        | _ -> peq asl x in
      let mode = el 0 (snd(strip_comb(lhand(concl eqth)))) in
      MAP_EVERY (fun rth ->
        let r = rand(concl rth) in
        let th = SPECL [mode; `p:int64`; a; b; n; fst(dest_pair r);
                        snd(dest_pair r)] S2N_RFC_PEER_SUB in
        let th1 = REWRITE_RULE[eqth] th in
        let th2 = MP th1 (CONJ (le a n) (CONJ (le b n) rth)) in
        STRIP_ASSUME_TAC th2) regths in
    MAP_EVERY one fields);;

(* ------------------------------------------------------------------------- *)
(* The tail, from the test of isSSLv2 (at 513888, with the record type t     *)
(* stored at rt, isSSLv2 0, header_in holding the header with read cursor 0  *)
(* and in the view (pd, len) of the fragment ct, with no flags):             *)
(* s2n_early_data_is_trial_decryption_allowed, s2n_record_parse, and on its  *)
(* failure the error report (S2N_ERR_EARLY_DATA_TRIAL_DECRYPT if trial       *)
(* decryption is allowed), or the stop before the error blinding at 514296;  *)
(* on its success, the error blinding with the guard cleared and, for TLS    *)
(* 1.3 application data, s2n_tls13_parse_record_type. The registers saved by *)
(* the code are in the frame at stackpointer - 96, and X22 holds the address *)
(* of the guard of the error blinding (at stackpointer - 8). The MAC state   *)
(* of the null cipher is given frozen on the 432 bytes fz at mac.            *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_TRIAL_TM =
 `(eds:int32) = word 4 /\ (t:byte) = word TLS_APPLICATION_DATA /\
  (mode:int32) = word S2N_SERVER /\
  ~(s2n_conn_message_type_gcc13_O2 (sm:int32) (hs12:num)
     (val(htype:int32)) (val(mn:int32)) = APPLICATION_DATA)`;;

let S2N_RFC_TAIL_STMT =
 `!conn rt ssl2 cfl t v len est apv eds mode sm htype mn hs12 sm12 hc ip
   cp spp p cs ra c flg ivp mac seqp key ivb seq actx decf ictx ikctx octx
   okctx mkey mds (H:num->byte list->byte list) HL a k pd ct isv fz pc
   stackpointer tga mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx octx
                    okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\ ~(pd = word 0) /\ val pd + val(len:int16) <= 2 EXP 64 /\
     (~(est = word 0)
      ==> 20 <= val t /\ val t <= 23 /\
          s2n_record_version_gcc13_O2 v =
          (if val apv <= 33 then apv else word 33)) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val len; p,s2n_crypto_parameters_size;
       ka,kl; rt,1]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513888) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read X22 s =
               word_add (word_sub stackpointer (word 96)) (word 88) /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes8 rt) s = t /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = pd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s =
               word_zx len /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s =
               word_zx len /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__tainted))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytelist(pd,val len)) s = ct /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. (read PC s = x30v /\ read SP s = stackpointer /\
                read X29 s = x29v /\ read X30 s = x30v /\
                read X19 s = x19v /\ read X20 s = x20v /\
                read X21 s = x21v /\ read X22 s = x22v /\
                (read X0 s = word 0xffffffff /\
                 (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                  mode = word S2N_SERVER /\
                  ~(s2n_conn_message_type_gcc13_O2 sm hs12
                     (val htype) (val mn) = APPLICATION_DATA)) /\
                 read (memory :> bytes32
                        (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT \/
                 ?pt am'.
                  s2n_read_full_record_open_gcc13_O2 pc c t v len ct ivb seq
                   a k actx ictx octx aeadv blkv cipv ko OPEN mdr am am' pt /\
                  read (memory :> bytes(ka,kl)) s = am' /\
                  (c = word(pc + data_s2n_null_cipher)
                   ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am' mac ictx
                         ikctx octx okctx 0 mkey s) /\
                  tls_num seq + 1 < 2 EXP 64 /\
                  read (memory :> bytelist(seqp,8)) s =
                  tls_uint 8 (tls_num seq + 1) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in_status))) s = word 1 /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__header_in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__in__tainted))) s = word 4 /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__client))) s = cp /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__server))) s = spp /\
                  (if apv = word S2N_TLS13 /\
                      t = word TLS_APPLICATION_DATA then
                     (if 16401 < LENGTH pt then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                      else if tls_unpad 0 (REVERSE pt) = NONE then
                        read X0 s = word 0xffffffff /\
                        read (memory :> bytes32
                          (word_add tlsb (word tls_s2n_errno))) s =
                        word S2N_ERR_STUFFER_OUT_OF_DATA
                      else
                        ?cn ty np.
                          tls_unpad 0 (REVERSE pt) = SOME(cn,ty,np) /\
                          (if 2 EXP 14 < LENGTH cn then
                             read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                               (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                           else
                             read X0 s = word 0 /\
                             read (memory :> bytes8 rt) s = ty /\
                             read (memory :> bytes32(word_add conn
                               (word s2n_connection__in__read_cursor))) s =
                             word 0 /\
                             read (memory :> bytes32(word_add conn
                               (word s2n_connection__in__write_cursor))) s =
                             word(LENGTH cn) /\
                             read (memory :> bytelist(pd,LENGTH cn)) s = cn))
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes8 rt) s = t /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__in__read_cursor))) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__in__write_cursor))) s =
                     word(LENGTH pt) /\
                     read (memory :> bytelist(pd,LENGTH pt)) s = pt))) \/
               (read PC s = word(pc + 514296) /\
                ~(eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                  mode = word S2N_SERVER /\
                  ~(s2n_conn_message_type_gcc13_O2 sm hs12
                     (val htype) (val mn) = APPLICATION_DATA)) /\
                read SP s = word_sub stackpointer (word 96) /\
                read X22 s =
                word_add (word_sub stackpointer (word 96)) (word 88) /\
                read (memory :> bytes64(word_sub stackpointer (word 96))) s =
                x29v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 8))) s =
                x30v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 16))) s =
                x19v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 24))) s =
                x20v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 32))) s =
                x21v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 40))) s =
                x22v /\
                read (memory :> bytes64(word_add
                       (word_sub stackpointer (word 96)) (word 88))) s =
                conn /\
                ~s2n_rfc_blocked_type
                  (read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__read_cursor),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in__tainted),1);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(pd,val len);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(rt,1)])`;;

let S2N_RFC_EDTA =
 S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* Addresses in a region disjoint from (word 0,1) are not NULL *)

let S2N_RFC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_RFC_NOWRAP = prove
 (`!(a:int64) n.
     nonoverlapping (a,n) (word 0,1) /\ 0 < n /\ n <= 2 EXP 64
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2 EXP 64 - val(a:int64)`; `0`]) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              VAL_WORD_0] THEN
  SUBGOAL_THEN `(2 EXP 64 - val(a:int64)) MOD 2 EXP 64 = 2 EXP 64 - val a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + (2 EXP 64 - val a) = 2 EXP 64`
  SUBST1_TAC THENL [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_RFC_VAL_OFFSET = prove
 (`!(a:int64) n i k.
     val a + n <= 2 EXP 64 /\ i + k <= n /\ 0 < k
     ==> val(word_add a (word i)) + k <= 2 EXP 64 /\
         val(word_add a (word i)) = val a + i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (a:int64) (word i)) = val a + i`
   (fun th -> REWRITE_TAC[th] THEN ASM_ARITH_TAC) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The guard of the error blinding, at stackpointer - 8, is not NULL *)

let S2N_RFC_GUARD_NONZERO_TAC =
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 96)) (word 88):int64 = word 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word 4624):int64`; `4624`;
                  `4616`] S2N_RFC_NONZERO) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_sub x (word 4624)) (word 4616):int64 =
      word_add (word_sub x (word 96)) (word 88)`];
    ALL_TAC];;

(* The keyed MAC state: thawed from its frozen form at the current state,  *)
(* and frozen after s2n_record_parse (the old frozen form removed)          *)

let s2n_rfc_is_frozen tm =
  is_imp tm && is_forall(rand tm) &&
  can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) tm;;

let S2N_RFC_THAW_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    match filter (fun (_,th) -> s2n_rfc_is_frozen(concl th)) asl with
      [] -> ALL_TAC
    | (_,fzth)::_ ->
        let bv,bod = dest_forall(rand(concl fzth)) in
        let req' = vsubst [s,bv] (lhand bod) in
        match filter (fun (_,th) -> concl th = req') asl with
          [] -> ALL_TAC
        | (_,rth)::_ ->
            let th = DISCH (lhand(concl fzth))
                       (MP (SPEC s (UNDISCH fzth)) rth) in
            ASSUME_TAC th);;

let S2N_RFC_FREEZE_TAC name =
  W(fun (asl,w) ->
    let s = rand w in
    let kth = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && not(is_forall(rand c)) &&
      (match strip_comb(rand c) with
         (Const("s2n_hmac_keyed_gcc13_O2",_),args) -> last args = s
       | _ -> false)) asl) in
    let fth = MATCH_MP S2N_RFC_KEYED_FROZEN kth in
    let v = mk_var(name,`:num`) in
    let reg = vsubst [s,`s:armstate`]
                `read (memory :> bytes(mac:int64,432)) (s:armstate)` in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let c = concl th in
      is_imp c && can (find_term ((=) `s2n_hmac_keyed_gcc13_O2`)) c))) THEN
    ASSUME_TAC fth THEN ABBREV_TAC(mk_eq(v,reg)));;

(* The run of the tail: the calls, and the stop at 514296 (the error        *)
(* blinding after a failed s2n_record_parse)                                 *)

let S2N_RFC_TAIL_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RFC_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_early_data_is_trial_decryption_allowed",
    (fun k ->
       SUBGOAL_THEN
        (S2N_RFC_AT `read (W1 :> bottom_16 :> bottom_8) s = (t:byte)` (k-1))
       ASSUME_TAC THENL
        [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                     READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
       S2N_RFC_SIM S2N_RFC_EDTA
        [`conn:int64`; `t:byte`; `eds:int32`; `mode:int32`; `sm:int32`;
         `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`; `read X30 s`;
         `read SP s`] k);
    layout "s2n_record_parse",
    (fun k ->
       S2N_RFC_THAW_TAC THEN
       S2N_RFC_NSIM S2N_RFC_PARSE0
        ["rvr",`read (memory :> bytes8(word_add conn (word 3586))) s`;
         "lrv",`read (memory :> bytes8(word_add conn (word 3585))) s`;
         "hfl",`cfl:int32`; "idata",`pd:int64`; "m",`am:num`;
         "returnaddress",`read X30 s`; "stackpointer",`read SP s`] k THEN
       TRY(S2N_RFC_FREEZE_TAC "fz'"));
    layout "s2n_connection_apply_error_blinding",
    (fun k ->
       S2N_RFC_SIM S2N_RFC_BLIND0
        [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
         `pc:num`; `read X30 s`; `read SP s`] k);
    layout "s2n_tls13_parse_record_type",
    (fun k ->
       SUBGOAL_THEN `val(word(LENGTH(pt:byte list)):int32) = LENGTH pt`
       ASSUME_TAC THENL
        [MATCH_MP_TAC S2N_RFC_VAL_WORD32 THEN
         MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
         REWRITE_TAC[DIMINDEX_16] THEN
         UNDISCH_TAC `LENGTH(pt:byte list) <= val(len:int16)` THEN ARITH_TAC;
         ALL_TAC] THEN
       ASSUME_TAC(SPEC `len:int16` S2N_RFC_VAL_ZX16) THEN
       ASM_CASES_TAC `16401 < LENGTH(pt:byte list)` THEN
       S2N_RFC_SIM S2N_RFC_PRT
        [`word_add (conn:int64) (word 1712)`; `rt:int64`; `pd:int64`;
         `word_zx(len:int16):int32`; `word(LENGTH(pt:byte list)):int32`;
         `pt:byte list`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`] k THEN
       REPEAT S2N_RFC_COND_TAC)])
   [514296];;

(* The test of the content type after s2n_record_parse, if the run stopped *)

let S2N_RFC_TTEST_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = pct) asl) in
    if is_cond(rand(concl pcth)) &&
       can (find_term ((=) `word 23:int32`)) (rand(concl pcth))
    then ASM_CASES_TAC `t:byte = word 23` THEN
         S2N_PC_TAC[S2N_RFC_BYTE_EQ_23] THEN S2N_RFC_TAIL_RUN_TAC
    else ALL_TAC);;

(* The witnesses of tls_unpad 0 (REVERSE pt) and of the plaintext and the  *)
(* crypto state from the assumptions                                       *)

let S2N_RFC_UNPAD_EXISTS_TAC =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    match l with
      Comb(Comb(Const("tls_unpad",_),_),_) when is_comb r &&
        fst(dest_const(rator r)) = "SOME" ->
        let c,tn = dest_pair(rand r) in
        let ty,np = dest_pair tn in
        MAP_EVERY EXISTS_TAC [c; ty; np]
    | _ -> failwith "S2N_RFC_UNPAD_EXISTS_TAC");;

let S2N_RFC_OPEN_EXISTS_TAC =
  FIRST_ASSUM(fun th ->
    match strip_comb(concl th) with
      (Const("s2n_read_full_record_open_gcc13_O2",_),args) ->
        let n = length args in
        EXISTS_TAC (el (n - 1) args) THEN EXISTS_TAC (el (n - 2) args)
    | _ -> failwith "S2N_RFC_OPEN_EXISTS_TAC");;

(* At the end: the disjunct of the return or of the stop at 514296, by the  *)
(* PC of the final state                                                    *)

let S2N_RFC_EXIT_TAC =
  let stops = [`word(pc + 514296):int64`; `word(pc + 514280):int64`;
               `word_add (word pc) (word 514296):int64`;
               `word_add (word pc) (word 514280):int64`] in
  W(fun (asl,w) ->
    if not(is_disj w) ||
       not(exists (fun t -> can (find_term ((=) t)) (rand w)) stops)
    then ALL_TAC else
    if exists (fun (_,th) ->
         let c = concl th in
         is_eq c && mem (rand c) stops &&
         (match lhand c with
            Comb(Comb(Const("read",_),Const("PC",_)),_) -> true
          | _ -> false)) asl
    then DISJ2_TAC else DISJ1_TAC);;

let S2N_RFC_TAIL_FINAL_TAC =
  S2N_RFC_THAW_TAC THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `t:byte = word 23`))) THEN
  ABBREV_TAC `lenn = val(len:int16)` THEN S2N_FINAL_TAC THEN
  S2N_RFC_EXIT_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY((S2N_RFC_OPEN_EXISTS_TAC ORELSE
       (DISJ2_TAC THEN S2N_RFC_OPEN_EXISTS_TAC)) THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(S2N_RFC_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_RFC_TAIL = prove
 (S2N_RFC_TAIL_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `~(word_add conn (word 1712):int64 = word 0) /\
    ~(word_add conn (word 1624):int64 = word 0) /\
    val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64 /\
    ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(conn:int64) + 4280 <= 2 EXP 64` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(conn:int64) + 1712 < 18446744073709551616 /\
                  val(conn:int64) + 1624 < 18446744073709551616`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    UNDISCH_TAC `~(conn:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  S2N_RFC_GUARD_NONZERO_TAC THEN S2N_RFC_PEER_FACTS_TAC THEN
  ABBREV_TAC(mk_eq(`trial:bool`,S2N_RFC_TRIAL_TM)) THEN
  ASM_CASES_TAC `trial:bool` THEN ASM_CASES_TAC `apv:byte = word 34` THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFC_TAIL_RUN_TAC THEN
  TRY(S2N_PC_TAC[S2N_RFC_BYTE_EQ_34] THEN S2N_RFC_TAIL_RUN_TAC) THEN
  S2N_RFC_TTEST_TAC THEN
  S2N_RFC_TAIL_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The fragment (at 513788, after the store of the record type, with the     *)
(* length len of the fragment in X2 and at stackpointer - 18): as in has no  *)
(* bytes left to read, s2n_stuffer_rewind_read(buffer_in, 0),                *)
(* s2n_recv_buffer_in(conn, len) (with m bytes received) and                 *)
(* s2n_recv_in_init(conn, min(bytes in buffer_in, len), len) make in the     *)
(* view of the fragment at the read cursor brc of buffer_in; then the tail   *)
(* if they are all there. ubb is the list of the unread bytes of buffer_in.  *)
(* The postcondition of the tail is that of S2N_RFC_TAIL for the view and    *)
(* its bytes (tailq below).                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_TAIL_POST =
  let _,bod = strip_forall S2N_RFC_TAIL_STMT in
  let _,ens = dest_imp bod in
  el 2 (snd(strip_comb ens));;

let s2n_rfc_instpost post subs q stmt =
  let vs,bod = strip_forall stmt in
  let post' = vsubst subs post in
  let bod' = vsubst [post',q] bod in
  list_mk_forall(vs,rand(concl(DEPTH_CONV BETA_CONV bod')));;

let S2N_RFC_BODY_STMT0 =
 `!conn rt ssl2 cfl t v len bdata bsize brc bwc bhwm bfl ubb ic ifl recvf
   ctx wb rcl est apv eds mode sm htype mn hs12 sm12 hc ip cp spp p cs ra c
   flg ivp mac seqp key ivb seq actx decf ictx ikctx octx okctx mkey mds
   (H:num->byte list->byte list) HL a k isv fz st pc stackpointer tga errf
   eloc mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev io iol inp intr x29v x30v x19v x20v x21v x22v outp fair.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf 256 pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx octx
                    okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     val brc + val(len:int16) <= val bsize /\ ~bit 0 ifl /\
     (~(est = word 0)
      ==> 20 <= val t /\ val t <= 23 /\
          s2n_record_version_gcc13_O2 v =
          (if val apv <= 33 then apv else word 33)) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1;
       ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513788) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read X22 s =
               word_add (word_sub stackpointer (word 96)) (word 88) /\
               read X2 s = word_zx len /\
               read (memory :> bytes16(word_add
                      (word_sub stackpointer (word 96)) (word 78))) s =
               len /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes8 rt) s = t /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ubb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ic /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = ic /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. ?m. m <= LENGTH(inp st) /\
                   inp(read (memory :> bytes(io,iol)) s) =
                   SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                   outp(read (memory :> bytes(io,iol)) s) = outp st /\
                   (if (val bwc - val brc) + m < val len then
                      read PC s = x30v /\ read SP s = stackpointer /\
                      read X29 s = x29v /\ read X30 s = x30v /\
                      read X19 s = x19v /\ read X20 s = x20v /\
                      read X21 s = x21v /\ read X22 s = x22v /\
                      read X0 s = word 0xffffffff /\
                      read (memory :> bytes8 rt) s = t /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__in))) s =
                      word_add bdata (word(val brc)) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__blob__size))) s =
                      word_zx len /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__read_cursor))) s =
                      word 0 /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__write_cursor))) s =
                      word((val bwc - val brc) + m) /\
                      read (memory :> bytelist(word_add bdata (word(val brc)),
                                               (val bwc - val brc) + m)) s =
                      APPEND ubb (SUB_LIST(0,m) (inp st)) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__read_cursor))) s =
                      word(val bwc + m) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__write_cursor))) s =
                      word(val bwc + m) /\
                      ((read (memory :> bytes32(word_add conn
                          (word s2n_connection__read_closed))) s = word 1 /\
                        read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_CLOSED \/
                        read (memory :> bytes32(word_add conn
                          (word s2n_connection__read_closed))) s = rcl /\
                        (read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s =
                         word S2N_ERR_IO_BLOCKED \/
                         read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s = word S2N_ERR_IO)) /\
                       (fair /\
                        read (memory :> bytes32(word_add tlsb
                          (word tls_s2n_errno))) s = word S2N_ERR_IO_BLOCKED
                        ==> inp(read (memory :> bytes(io,iol)) s) = []))
                    else
                      (~bit 21 cfl /\ ~(m = 0)
                       ==> (val bwc - val brc) + m = val len) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__read_cursor))) s =
                      word(val brc + val len) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__write_cursor))) s =
                      word(val bwc + m) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__buffer_in__high_water_mark))) s =
                      word(MAX (val bhwm) (val bwc + m)) /\
                      read (memory :> bytes8(word_add conn
                        (word s2n_connection__buffer_in__alloced))) s =
                      word_or bfl (word 4) /\
                      read (memory :> bytelist(word_add bdata
                             (word(val brc + val len)),
                             ((val bwc - val brc) + m) - val len)) s =
                      SUB_LIST(val len,((val bwc - val brc) + m) - val len)
                       (APPEND ubb (inp st)) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__wire_bytes_in))) s =
                      word_add wb (word m) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__read_closed))) s = rcl /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__in))) s =
                      word_add bdata (word(val brc)) /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__blob__size))) s =
                      word_zx len /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__blob__allocated))) s =
                      word 0 /\
                      ~bit 0 (read (memory :> bytes8(word_add conn
                        (word s2n_connection__in__blob__growable))) s) /\
                      read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__high_water_mark))) s =
                      word_zx len /\
                      tailq s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__buffer_in__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__wire_bytes_in),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)])`;;

let S2N_RFC_BODY_STMT =
  s2n_rfc_instpost S2N_RFC_TAIL_POST
   [`word_add bdata (word(val(brc:int32))):int64`,`pd:int64`;
    `SUB_LIST(0,val(len:int16)) (APPEND (ubb:byte list)
       ((inp:num->byte list) st))`,`ct:byte list`]
   `tailq:armstate->bool` S2N_RFC_BODY_STMT0;;

let () = if frees S2N_RFC_BODY_STMT <> [] then failwith "S2N_RFC_BODY_STMT";;

(* The bytes of the view and after it in buffer_in, from those from its read *)
(* cursor brc (u, then the first m bytes received from l)                    *)

let S2N_RFC_SUB_LIST_PREFIX = prove
 (`!(u:A list) l m p q.
     p + q <= LENGTH u + m /\ m <= LENGTH l
     ==> SUB_LIST(p,q) (APPEND u (SUB_LIST(0,m) l)) =
         SUB_LIST(p,q) (APPEND u l)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM(ISPECL [`l:A list`; `m:num`] SUB_LIST_TOPSPLIT)] THEN
  REWRITE_TAC[APPEND_ASSOC] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC S2N_RFC_SUB_LIST_APPEND_LEFT THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`]);;

let S2N_RFC_VIEW_BYTES = prove
 (`!(bdata:int64) brc len n u (l:byte list) m s.
     read (memory :> bytelist(word_add bdata (word brc),n)) s =
     APPEND u (SUB_LIST(0,m) l) /\
     len <= n /\ m <= LENGTH l
     ==> read (memory :> bytelist(word_add bdata (word brc),len)) s =
         SUB_LIST(0,len) (APPEND u l) /\
         read (memory :> bytelist(word_add bdata (word(brc + len)),n - len))
              s =
         SUB_LIST(len,n - len) (APPEND u l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n = LENGTH(u:byte list) + m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
                  check (is_eq o concl)) THEN
    REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST; LENGTH_APPEND; LENGTH_SUB_LIST;
                SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`word_add (bdata:int64) (word brc)`; `len:num`;
                 `n - len:num`; `APPEND (u:byte list) (SUB_LIST(0,m) l)`;
                 `s:armstate`] S2N_RFC_BYTELIST_SPLIT) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `len + n - len:num = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC S2N_RFC_SUB_LIST_PREFIX THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_RFC_VIEW_BYTES0 =
  let th = SPECL [`bdata:int64`; `brc:num`; `len:num`; `n:num`;
                  `u:byte list`; `l:byte list`; `0`; `s:armstate`]
                 S2N_RFC_VIEW_BYTES in
  GENL [`bdata:int64`; `brc:num`; `len:num`; `n:num`; `u:byte list`;
        `l:byte list`; `s:armstate`]
   (REWRITE_RULE[SUB_LIST_CLAUSES; APPEND_NIL; LE_0] th);;

let S2N_RFC_ADD_ZX = prove
 (`!(a:int32) (l:int16). word_add a (word_zx l) = word(val a + val l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; S2N_RFC_VAL_ZX16;
              DIMINDEX_32]);;

let S2N_RFC_MAX_LE = prove
 (`!(x:int32) n. n <= val x ==> word(MAX (val x) n):int32 = x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE `n <= x ==> MAX x n = x`] THEN
  REWRITE_TAC[WORD_VAL]);;

(* The view of the fragment: not NULL, and its region inside that of        *)
(* buffer_in, with the bytes of the fragment and those after it (the       *)
(* variable XL of the combined fact of the bytes from brc)                  *)

let S2N_RFC_VIEW_FACTS_TAC =
  SUBGOAL_THEN
   `~(word_add bdata (word(val(brc:int32))):int64 = word 0) /\
    val(word_add bdata (word(val(brc:int32))):int64) + val(len:int16) <=
    2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `brc:int32`; `bsize:int32`]
                 S2N_RFC_NONNULL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (x,k) ->
    MP_TAC(SPECL [`bdata:int64`; `val(bsize:int32)`; `val(brc:int32)`;
                  `val(len:int16)`; x; k] S2N_RFC_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word 4624):int64`,`4624`;
    `tlsb:int64`,`libs2n_tls_size:num`;
    `conn:int64`,`s2n_connection_size:num`;
    `p:int64`,`s2n_crypto_parameters_size:num`; `ka:int64`,`kl:num`;
    `rt:int64`,`1`; `word pc:int64`,`libs2n_size:num`;
    `word(pc + libs2n_data):int64`,`libs2n_data_size:num`;
    `ea:int64`,`el:num`; `cs:int64`,`s2n_cipher_suite_size:num`;
    `ra:int64`,`s2n_record_algorithm_size:num`;
    `c:int64`,`s2n_cipher_size:num`];;

let S2N_RFC_CT_FACTS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  W(fun (asl,w) ->
    let rcv = exists (fun (_,th) -> concl th = at
      `read (memory :> bytelist(word_add bdata (word(val(bwc:int32))),m)) s =
       SUB_LIST(0,m) ((inp:num->byte list) st)`) asl in
    if rcv then
      SUBGOAL_THEN
       (at `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                     (val(bwc:int32) - val brc) + m)) s =
            APPEND ubb (SUB_LIST(0,m) ((inp:num->byte list) st))`)
      ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_RFC_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        SUBGOAL_THEN `val(brc:int32) + val(bwc:int32) - val brc = val bwc`
        SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(SPECL [`bdata:int64`; `val(brc:int32)`; `val(len:int16)`;
                    `(val(bwc:int32) - val(brc:int32)) + m`; `ubb:byte list`;
                    `(inp:num->byte list) st`; `m:num`; s]
                   S2N_RFC_VIEW_BYTES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; STRIP_TAC]
    else
      MP_TAC(SPECL [`bdata:int64`; `val(brc:int32)`; `val(len:int16)`;
                    `val(bwc:int32) - val(brc:int32)`; `ubb:byte list`;
                    `(inp:num->byte list) st`; s]
                   S2N_RFC_VIEW_BYTES0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; STRIP_TAC]);;

let s2n_rfc_specl th alist =
  let vs = fst(strip_forall(concl th)) in
  SPECL (map (fun v -> try assoc (fst(dest_var v)) alist with Failure _ -> v)
             vs) th;;

let S2N_RFC_TAIL_TAC k =
  S2N_RFC_VIEW_FACTS_TAC THEN S2N_RFC_CT_FACTS_TAC k THEN
  MP_TAC(s2n_rfc_specl S2N_RFC_TAIL
   ["pd",`word_add bdata (word(val(brc:int32))):int64`;
    "ct",`SUB_LIST(0,val(len:int16)) (APPEND (ubb:byte list)
            ((inp:num->byte list) st))`]) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
   ("s"^string_of_int k);;

(* The argument w (W1) of s2n_recv_in_init: the bytes written into in *)

let S2N_RFC_W1_TAC w k =
  SUBGOAL_THEN (S2N_RFC_AT (mk_eq(`read W1 s:int32`,w)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFC_ZX_CONV THEN
    REWRITE_TAC[ASSUME `val(word_zx(len:int16):int32) = val len`] THEN
    FIRST [MATCH_MP_TAC S2N_RFC_CSEL_LE; MATCH_MP_TAC S2N_RFC_CSEL_LT] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC];;

(* After a receive of m bytes: the value of the new write cursor *)

let S2N_RFC_RECV_FACTS_TAC =
  SUBGOAL_THEN `val(word(val(bwc:int32) + m):int32) = val bwc + m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFC_VAL_WORD32 THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `val(bwc:int32) + m <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(brc:int32) <= val(bwc:int32) + m /\
    val(word_sub (word(val(bwc:int32) + m)) brc:int32) =
    (val bwc + m) - val(brc:int32)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `val(brc:int32) <= val(bwc:int32) + m` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]];
    ALL_TAC];;

(* The conditions of s2n_recv_in_init when not all the bytes are there *)

let S2N_RFC_PART_FACTS_TAC =
  SUBGOAL_THEN
   `~(val(len:int16) < (val(bwc:int32) + m) - val(brc:int32)) /\
    ~(val(bsize:int32) - (val bwc + m) <
      val len - ((val bwc + m) - val brc)) /\
    ~(val bwc + m < val brc + ((val bwc + m) - val brc))`
  STRIP_ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC];;

let S2N_RFC_BODY_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let has tm (asl,_) = exists (fun (_,th) -> concl th = tm) asl in
  S2N_RFC_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_rewind_read",
    (fun k ->
       S2N_RFC_WREG_TAC (S2N_RFC_AT `read W1 s = word 0:int32` (k-1)) THEN
       S2N_RFC_SIM S2N_RFC_REWIND0
        [`word_add conn (word 1672):int64`; `brc:int32`; `pc:num`;
         `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] k);
    layout "s2n_recv_buffer_in",
    (fun k ->
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
         lhand(concl th) = S2N_RFC_AT `read X1 s` (k-1))) THEN
       REWRITE_TAC[S2N_RFC_ZX16_64] THEN DISCH_TAC THEN
       S2N_RFC_SIM S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`conn:int64`; `word_zx(len:int16):int64`; `bdata:int64`;
         `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`;
         `read (memory :> bytes8(word_add conn (word 1708))) s`;
         `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
         `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
         `intr:num->num`; `outp:num->byte list`; `fair:bool`] k THEN
       TRY(S2N_RFC_RECV_FACTS_TAC THEN S2N_RFC_COND_TAC));
    layout "s2n_recv_in_init",
    (fun k -> W(fun g ->
       let ok = not(has `~(val(brc:int32) + val(len:int16) <=
                           val(bwc:int32) + m)` g) in
       let w = if ok then `word_zx(len:int16):int32`
               else `word_sub (word(val(bwc:int32) + m)) brc:int32` in
       S2N_RFC_W1_TAC w k THEN
       S2N_RFC_WREG_TAC
        (S2N_RFC_AT `read W2 s = word_zx(len:int16):int32` (k-1)) THEN
       ABBREV_TAC
        (mk_eq(`erii:int32`,
               S2N_RFC_AT `read (memory :> bytes32(word_add tlsb
                             (word tls_s2n_errno))) s` (k-1))) THEN
       (if ok then
          TRY(SUBGOAL_THEN
               `~(val(bwc:int32) + m < val(brc:int32) + val(len:int16))`
              ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC]) THEN
          S2N_RFC_SIM S2N_RFC_RII_ALL
           [`conn:int64`; `word_zx(len:int16):int32`; `bdata:int64`;
            `bsize:int32`; `brc:int32`;
            `read (memory :> bytes32(word_add conn (word 1700))) s`;
            `bfl:byte`; `ifl:byte`; `pc:num`; `read X30 s`; `read SP s`;
            `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
            `erii:int32`] k
        else
          S2N_RFC_PART_FACTS_TAC THEN
          S2N_RFC_SIM S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`conn:int64`; w; `word_zx(len:int16):int32`; `bdata:int64`;
            `bsize:int32`; `brc:int32`;
            `read (memory :> bytes32(word_add conn (word 1700))) s`;
            `bfl:byte`; `ifl:byte`; `pc:num`; `read X30 s`; `read SP s`;
            `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
            `erii:int32`] k) THEN S2N_RFC_EK_RESOLVE_TAC k));
    513888, S2N_RFC_TAIL_TAC])
   [514296];;

let S2N_RFC_BODY_ABBREV_TAC =
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bwcn = val(bwc:int32)`;;

let S2N_RFC_BODY_START_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFC_BODY_RUN_TAC THEN
  S2N_PC_TAC[WORD_SUB_0; INT_SUB_RZERO; COND_ID;
             TAUT `(if ~p then p else F) <=> F`] THEN
  S2N_RFC_BODY_RUN_TAC;;

(* The end of the paths of the fragment: the outcome of the tail *)

let S2N_RFC_TAILPOST_TAC =
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  S2N_RFC_EXIT_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY((S2N_RFC_OPEN_EXISTS_TAC ORELSE
       (DISJ2_TAC THEN S2N_RFC_OPEN_EXISTS_TAC)) THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(S2N_RFC_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The implication about recv_buffering, from that of s2n_recv_buffer_in *)

let S2N_RFC_RB21_TAC =
  W(fun (_,w) ->
    if is_imp w && can (find_term ((=) `bit 21 (cfl:int32)`)) (lhand w) then
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~bit 21 (cfl:int32)`)) THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC
    else NO_TAC);;

(* The goals about the code of a receive that failed *)

let S2N_RFC_CODES_TAC =
  FIRST
   [ASM_REWRITE_TAC[] THEN TRY(CONV_TAC WORD_REDUCE_CONV) THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY(CONV_TAC WORD_REDUCE_CONV) THEN REWRITE_TAC[]) THEN
    REWRITE_TAC[] THEN NO_TAC;
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) &&
      can (find_term ((=) `fair:bool`)) (lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_RFC_BODY_RECV_END_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `~(brcn + lenn <= bwcn + m)`) asl
    then
      SUBGOAL_THEN `bwcn - brcn + m < lenn` (fun th -> REWRITE_TAC[th])
      THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY(S2N_RFC_CODES_TAC THEN NO_TAC) THENL
       [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        ASM_REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(bwcn - brcn + m) MOD 2 EXP 32 = bwcn - brcn + m`
        SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN S2N_VAL_ARITH_TAC; S2N_VAL_ARITH_TAC];
        MATCH_MP_TAC S2N_RFC_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        SUBGOAL_THEN `brcn + bwcn - brcn = bwcn` SUBST1_TAC THENL
         [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]]]
    else
      SUBGOAL_THEN `~(bwcn - brcn + m < lenn)` (fun th -> REWRITE_TAC[th])
      THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[S2N_RFC_ADD_ZX] THEN
      REPEAT CONJ_TAC THEN
      FIRST [S2N_RFC_RB21_TAC; S2N_RFC_TAILPOST_TAC]);;

(* The end of the path with the fragment in buffer_in (nothing received) *)

let S2N_RFC_BODY_BUF_END_TAC =
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  SUBGOAL_THEN `word(MAX (val(bhwm:int32)) (val(bwc:int32))):int32 = bhwm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFC_MAX_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bwc:int32) - brcn < lenn)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_FINAL_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[ADD_CLAUSES; LE_0; SUB_0; SUB_LIST_LENGTH] THEN
  ASM_REWRITE_TAC[S2N_RFC_ADD_ZX; WORD_ADD_0; WORD_VAL] THEN
  REPEAT CONJ_TAC THEN FIRST [S2N_RFC_RB21_TAC; S2N_RFC_TAILPOST_TAC];;

let S2N_RFC_BODY = prove
 (S2N_RFC_BODY_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `val(word_zx(len:int16):int64) = val len /\
    val(word_zx(len:int16):int32) = val len /\
    val(len:int16) < 2 EXP 32 /\
    val(bdata:int64) + val(bsize:int32) <= 2 EXP 64 /\
    val(bwc:int32) <= val bsize /\
    ~(val(bsize:int32) < val(brc:int32) + val len) /\
    ~(word_add conn (word 1672):int64 = word 0) /\
    ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
    DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616`
      ASSUME_TAC THENL
       [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
        ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
      ASM_REWRITE_TAC[VAL_EQ_0]];
    ALL_TAC] THEN
  S2N_RFC_GUARD_NONZERO_TAC THEN S2N_RFC_PEER_FACTS_TAC THEN
  ASM_CASES_TAC `val(len:int16) <= val(bwc:int32) - val(brc:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The fragment is in buffer_in *)
    SUBGOAL_THEN `val(word_sub bwc brc:int32) = val bwc - val brc /\
                  ~(val(bwc:int32) < val(brc:int32) + val(len:int16))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    S2N_RFC_BODY_START_TAC THEN S2N_RFC_BODY_BUF_END_TAC;
    (* A receive *)
    S2N_RFC_BODY_START_TAC THEN S2N_RFC_BODY_ABBREV_TAC THEN
    S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    EXISTS_TAC `m:num` THEN S2N_RFC_BODY_RECV_END_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The header (at 513704, with the 5 bytes CONS t (APPEND (tls_u16 v)        *)
(* (tls_u16 len)) of the header in header_in): the test of bit 7 of the      *)
(* first byte (SSL 2.0, excluded), s2n_record_header_parse(conn, h) with the *)
(* guard of the error blinding (at stackpointer - 8) holding conn; if it     *)
(* fails, the stop before the error blinding at 514280 (with the data       *)
(* pointer, the size and the high water mark of in as they were: the error   *)
(* blinding wipes the data of in up to its high water mark); otherwise the   *)
(* guard is cleared, the error blinding does nothing (S2N_RFC_BLIND0), t is  *)
(* stored at rt, and then the fragment (whose postcondition is bodyq         *)
(* below).                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_BODY_POST =
  let _,bod = strip_forall S2N_RFC_BODY_STMT in
  let _,ens = dest_imp bod in
  el 2 (snd(strip_comb ens));;

let S2N_RFC_HDR_STMT0 =
 `!conn rt ssl2 cfl t v len est apv idata isize ihwm bdata bsize brc bwc bhwm
   bfl
   ubb ic ifl recvf ctx wb rcl eds mode sm htype mn hs12 sm12 hc ip cp spp
   p cs ra c flg ivp mac seqp key ivb seq actx decf ictx ikctx octx okctx
   mkey mds (H:num->byte list->byte list) HL a k isv fz st pc stackpointer
   tga errf eloc mmf msf mdf szf fnf xff cpf duf opf sk ka kl
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev io iol inp intr x29v x30v x19v x20v x21v x22v outp fair.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf 256 pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     (c = word(pc + data_s2n_null_cipher)
      ==> !s. read (memory :> bytes(mac,432)) s = fz
              ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx
                    octx okctx 0 mkey s) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     val brc + val(len:int16) <= val bsize /\ ~bit 0 ifl /\ ~bit 7 t /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1;
       ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 513704) /\
               read SP s = word_sub stackpointer (word 96) /\
               read X19 s = conn /\ read X20 s = ssl2 /\ read X21 s = rt /\
               read (memory :> bytes64(word_sub stackpointer (word 96))) s =
               x29v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 8))) s =
               x30v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 96)) (word 40))) s =
               x22v /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               word 5 /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__high_water_mark))) s =
               ihwm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ubb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ic /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = ic /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               read (memory :> bytes(mac,432)) s = fz /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. if ~(est = word 0) /\ ~(20 <= val t /\ val t <= 23) \/
                  ~(est = word 0) /\
                  ~(s2n_record_version_gcc13_O2 v =
                    (if val apv <= 33 then apv else word 33))
               then
                 read PC s = word(pc + 514280) /\
                 read SP s = word_sub stackpointer (word 96) /\
                 read (memory :> bytes64(word_sub stackpointer (word 96))) s =
                 x29v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 8))) s =
                 x30v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 16))) s =
                 x19v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 24))) s =
                 x20v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 32))) s =
                 x21v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 40))) s =
                 x22v /\
                 read (memory :> bytes64(word_add
                        (word_sub stackpointer (word 96)) (word 88))) s =
                 conn /\
                 read (memory :> bytes64(word_add conn
                        (word s2n_connection__in))) s = idata /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__blob__size))) s = isize /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__in__high_water_mark))) s =
                 ihwm /\
                 read (memory :> bytes(io,iol)) s = st /\
                 read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE
               else bodyq s)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4624),4624);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__buffer_in__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in),40);
                      memory :> bytes(word_add conn
                        (word s2n_connection__in_status),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__wire_bytes_in),8);
                      memory :> bytes(word_add conn
                        (word s2n_connection__read_closed),4);
                      memory :> bytes(word_add conn
                  (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(seqp,8);
                      memory :> bytes(mac,432);
                      memory :> bytes(ka,kl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)])`;;

let S2N_RFC_HDR_STMT =
  s2n_rfc_instpost S2N_RFC_BODY_POST [] `bodyq:armstate->bool`
   S2N_RFC_HDR_STMT0;;

let () = if frees S2N_RFC_HDR_STMT <> [] then failwith "S2N_RFC_HDR_STMT";;

(* The fragment at 513788, after normalising the zero extensions *)

let S2N_RFC_BODY_APPLY_TAC k =
  let lhs = map (fun t -> S2N_RFC_AT t (k-1))
   [`read X2 s`; `read (memory :> bytes8 rt) s`;
    `read (memory :> bytes16(word_add (word_sub (stackpointer:int64)
       (word 96)) (word 78))) s`] in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && mem (lhand(concl th)) lhs
    then CONV_RULE(RAND_CONV S2N_RFC_ZX_CONV) th else th) THEN
  MP_TAC(SPEC_ALL S2N_RFC_BODY) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
   ("s"^string_of_int k);;

let S2N_RFC_HDR_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RFC_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_record_header_parse",
    (fun k ->
       S2N_RFC_SIM S2N_RFC_RHP
        [`conn:int64`;
         `word_add (word_sub (stackpointer:int64) (word 96)) (word 80)`;
         `t:byte`; `v:int16`; `len:int16`; `est:byte`; `apv:byte`;
         `read (memory :> bytes8(word_add conn (word 3586))) s`;
         `read (memory :> bytes8(word_add conn (word 3585))) s`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_apply_error_blinding",
    (fun k ->
       S2N_RFC_SIM S2N_RFC_BLIND0
        [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
         `pc:num`; `read X30 s`; `read SP s`] k);
    513788, S2N_RFC_BODY_APPLY_TAC])
   [514280];;

let S2N_RFC_HDR = prove
 (S2N_RFC_HDR_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word_add conn (word 1624):int64) = val conn + 1624`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1624 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1624):int64 = word 0) /\
                val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `val(word_add conn (word 1624):int64) = val conn + 1624`)) THEN
  S2N_RFC_GUARD_NONZERO_TAC THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 96)) (word 80):int64 = word 0) /\
    val(word_add (word_sub stackpointer (word 96)) (word 80):int64) + 6 <=
    2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_add (word_sub x (word 96)) (word 80):int64 =
      word_add (word_sub x (word 4624)) (word 4608)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFC_NONZERO THEN EXISTS_TAC `4624` THEN
      ASM_REWRITE_TAC[ARITH];
      MP_TAC(SPECL [`word_sub stackpointer (word 4624):int64`; `4624`;
                    `4608`; `6`] S2N_RFC_VAL_OFFSET) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC NUM_REDUCE_CONV] THEN
      MATCH_MP_TAC S2N_RFC_NOWRAP THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_RFC_PEER_FACTS_TAC THEN
  ASM_CASES_TAC
   `~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <= 23)` THEN
  ASM_CASES_TAC `~(est:byte = word 0) /\
                 ~(s2n_record_version_gcc13_O2 v =
                   (if val(apv:byte) <= 33 then apv else word 33))` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(SUBGOAL_THEN
       `~(est:byte = word 0)
        ==> 20 <= val(t:byte) /\ val t <= 23 /\
            s2n_record_version_gcc13_O2 v =
            (if val(apv:byte) <= 33 then apv else word 33)`
       ASSUME_TAC THENL
        [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC TAUT;
         ALL_TAC]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RFC_BYTELIST5_HD o check (fun th ->
    is_eq(concl th) && lhand(concl th) =
    `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
  S2N_RFC_HDR_RUN_TAC THEN S2N_PC_TAC[S2N_RFC_SX_BIT] THEN
  S2N_RFC_HDR_RUN_TAC THEN
  S2N_FINAL_TAC THEN
  EXISTS_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
     can (find_term ((=) `read PC:armstate->int64`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The stream after the header: the bytes of the fragment and those after   *)
(* it, from the stream of the record (hb, the h bytes in header_in, then ub, *)
(* the unread bytes of buffer_in, then the input l of which m1 bytes were    *)
(* received for the header), as the unread bytes of buffer_in after the      *)
(* header (from its new read cursor) followed by the rest of the input.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_STREAM5 = prove
 (`!(hb:byte list) ub l m1 h p x.
     LENGTH hb = h /\ h <= 5 /\ 5 - h <= LENGTH ub + m1 /\ m1 <= LENGTH l
     ==> SUB_LIST(5 + p,x) (APPEND hb (APPEND ub l)) =
         SUB_LIST(p,x)
          (APPEND (SUB_LIST(5 - h,(LENGTH ub + m1) - (5 - h))
                    (APPEND ub (SUB_LIST(0,m1) l)))
                  (SUB_LIST(m1,LENGTH l - m1) l))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = APPEND (ub:byte list) (SUB_LIST(0,m1) l)` THEN
  SUBGOAL_THEN `LENGTH(u:byte list) = LENGTH(ub:byte list) + m1`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `APPEND (hb:byte list) (APPEND ub l) =
    APPEND (APPEND hb (SUB_LIST(0,5 - h) u))
           (APPEND (SUB_LIST(5 - h,(LENGTH ub + m1) - (5 - h)) u)
                   (SUB_LIST(m1,LENGTH l - m1) l))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC] THEN AP_TERM_TAC THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    MP_TAC(ISPECL [`u:byte list`; `5 - h`] SUB_LIST_TOPSPLIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[GSYM APPEND_ASSOC; SUB_LIST_TOPSPLIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `5 + p = LENGTH(APPEND (hb:byte list) (SUB_LIST(0,5 - h) u)) + p`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`] THEN ASM_ARITH_TAC;
    REWRITE_TAC[S2N_RFC_SUB_LIST_APPEND_RIGHT]]);;

(* The instance for the header completed from buffer_in *)

let S2N_RFC_STREAM5_BUF = prove
 (`!(hb:byte list) ub l h p x.
     LENGTH hb = h /\ h <= 5 /\ 5 - h <= LENGTH ub
     ==> SUB_LIST(5 + p,x) (APPEND hb (APPEND ub l)) =
         SUB_LIST(p,x)
          (APPEND (SUB_LIST(5 - h,LENGTH ub - (5 - h)) ub) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `l:byte list`; `0`;
                 `h:num`; `p:num`; `x:num`] S2N_RFC_STREAM5) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0;
                  SUB_LIST_LENGTH]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the ends of the paths: the header in front of the stream, the *)
(* high water mark after two receives.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_CONS5_SUB_LIST_GEN = prove
 (`!(t:byte) v len p x (y:byte list).
     SUB_LIST(5 + p,x) (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) y) =
     SUB_LIST(p,x) y`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `LENGTH(CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))) = 5`
   (fun th -> REWRITE_TAC[GSYM th; S2N_RFC_SUB_LIST_APPEND_RIGHT]) THEN
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16] THEN ARITH_TAC);;

let S2N_RFC_MAX_MAX = prove
 (`!a b c. MAX (MAX a b) (b + c) = MAX a (b + c)`,
  REWRITE_TAC[MAX] THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

(* The witness of the bytes received: those of the header and of the       *)
(* fragment if both were received (m and m'), else those of the fragment   *)
(* (m), else none                                                          *)

let S2N_RFC_EXISTS_M_TAC =
  W(fun (asl,w) ->
    let has v = exists (fun (_,th) -> mem v (frees(concl th))) asl in
    if has `m':num` then EXISTS_TAC `m + m':num`
    else if has `m:num` then EXISTS_TAC `m:num`
    else EXISTS_TAC `0`);;

(* The disjunct of the outcome of s2n_record_parse: the error (X0 = -1) or *)
(* the plaintext, from the assumptions                                     *)

(* The code after the error blinding is that before or is not ignored: not  *)
(* of the blocked type if the code before is not                             *)

let S2N_RFC_BLIND_NB_TAC =
  FIRST
   [ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN NO_TAC;
    MATCH_MP_TAC S2N_RFC_NOT_IGNORED_NB THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      let c = concl th in
      is_disj c &&
      can (find_term (fun u -> is_const u &&
            fst(dest_const u) = "s2n_blinding_ignored_gcc13_O2")) c)) THENL
     [ASM_REWRITE_TAC[S2N_RFC_NB_CODES];
      MATCH_MP_TAC S2N_RFC_NOT_IGNORED_NB THEN ASM_REWRITE_TAC[]]];;

let S2N_RFC_OUTCOME_TAC =
  W(fun (asl,w) ->
    if not(is_disj w) then ALL_TAC else
    let x0 = exists (fun (_,th) -> is_eq(concl th) &&
               rand(concl th) = `word 4294967295:int64` &&
               (match lhand(concl th) with
                  Comb(Comb(Const("read",_),Const("X0",_)),_) -> true
                | _ -> false)) asl in
    if x0 then DISJ1_TAC THEN ASM_REWRITE_TAC[S2N_RFC_NB_CODES] THEN
               TRY S2N_RFC_BLIND_NB_TAC
    else DISJ2_TAC THEN S2N_RFC_OPEN_EXISTS_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RFC_DROP_DROP = prove
 (`!(l:A list) m m'.
     m <= LENGTH l /\ m' <= LENGTH l - m
     ==> SUB_LIST(m',LENGTH(SUB_LIST(m,LENGTH l - m) l) - m')
                 (SUB_LIST(m,LENGTH l - m) l) =
         SUB_LIST(m + m',LENGTH l - (m + m')) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(m,LENGTH l - m) (l:A list)) = LENGTH l - m`
  SUBST1_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A list`; `m:num`; `LENGTH(l:A list) - m`; `m':num`;
                 `(LENGTH(l:A list) - m) - m'`] S2N_RFC_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_RFC_LENGTH_DROP = prove
 (`!(l:A list) m.
     m <= LENGTH l ==> LENGTH(SUB_LIST(m,LENGTH l - m) l) = LENGTH l - m`,
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the entry: the callee-saved registers, the run with           *)
(* s2n_stuffer_reread and the error blinding by its contract (after the      *)
(* stops of S2N_RFC_HDR at 514280 and 514296), the header (S2N_RFC_HDR at    *)
(* 513704, split on the failure of the parse of the header, then on the     *)
(* outcome of the fragment) for the arguments of the state of buffer_in and *)
(* the input after the header bytes are in header_in, and the paths with    *)
(* hwc = 5 (the header in header_in).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_MAIN_PRESERVE_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23`;;

let S2N_RFC_REREAD_TAC k =
  S2N_RFC_SIM S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The call of the contract of the error blinding: as S2N_RFC_CONTRACT_TAC,  *)
(* with the implications of its precondition (the facts about the data of in *)
(* and the configuration hold when these are not NULL) introduced.           *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_CONTRACT2_TAC lab args k =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL (map (fun t -> S2N_RFC_AT t (k - 1)) args) th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT(CONJ_TAC ORELSE DISCH_TAC) THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
     ("s"^string_of_int k) THEN
    LABEL_TAC lab th);;

let S2N_RFC_MAIN_BLIND_TAC k =
  ABBREV_TAC
   (mk_eq(`ebl:int32`,
          S2N_RFC_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFC_CONTRACT2_TAC "bl"
   [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
    `read X30 s`; `read SP s`; `ebl:int32`;
    `read (memory :> bytes64(word_add (conn:int64) (word 1712))) s`;
    `read (memory :> bytes32(word_add (conn:int64) (word 1744))) s`;
    `read (memory :> bytes8(word_add (conn:int64) (word 1748))) s`;
    `read (memory :> bytes32(cfg:int64)) s`;
    `read (memory :> bytes32(word_add (cfg:int64)
                              (word s2n_config__max_blinding))) s`;
    `read (memory :> bytes32(word_add (conn:int64)
                              (word s2n_connection__blinding))) s`;
    `read (memory :> bytes(ka:int64,kl:num)) s`] k;;

let s2n_rfc_main_subs =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_reread", S2N_RFC_REREAD_TAC;
   layout "s2n_connection_apply_error_blinding", S2N_RFC_MAIN_BLIND_TAC];;

let S2N_RFC_MAIN_RUN_TAC =
  S2N_RFC_RUN_TAC
   (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,s2n_rfc_main_subs) [];;

(* Split a conditional assumption about the final state (the outcome of the *)
(* fragment, with the PC in its branches)                                   *)

let S2N_RFC_PC_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_cond c &&
       can (find_term (fun t -> t = `read PC:armstate->int64`)) c then
      let p,_ = dest_cond c in
      ASM_CASES_TAC p THENL
       [STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME p] th);
        STRIP_ASSUME_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)]
    else failwith "S2N_RFC_PC_COND_TAC");;

let S2N_RFC_HDR_APPLY_TAC alist k =
  let pfail = `~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <= 23) \/
               ~(est:byte = word 0) /\
               ~(s2n_record_version_gcc13_O2 (v:int16) =
                 (if val(apv:byte) <= 33 then apv else word 33))` in
  ASM_CASES_TAC pfail THEN
  MP_TAC(s2n_rfc_specl S2N_RFC_HDR
   (alist @ ["x29v",`x29_init:int64`; "x30v",`returnaddress:int64`;
             "x19v",`x19_init:int64`; "x20v",`x20_init:int64`;
             "x21v",`x21_init:int64`; "x22v",`x22_init:int64`])) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC
   ("s"^string_of_int k) THEN TRY S2N_RFC_PC_COND_TAC;;

let S2N_RFC_MAIN_RUN_HDR_TAC alist =
  S2N_RFC_RUN_TAC (S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC,
   s2n_rfc_main_subs @ [513704, S2N_RFC_HDR_APPLY_TAC alist]) [];;

(* The start at s0: the keyed MAC state frozen, the stack and the values of *)
(* the zero extension of len                                                *)

let S2N_RFC_MAIN_INIT_TAC =
  S2N_RFC_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_RFC_FREEZE_TAC "fz";;

let S2N_RFC_HHWM5_TAC =
  SUBGOAL_THEN `hhwm:int32 = word 5` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN S2N_VAL_ARITH_TAC;
    ALL_TAC];;

let S2N_RFC_HWC5_TAC =
  SUBGOAL_THEN `hwc:int32 = word 5` SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RFC_VAL5]) THEN
  REWRITE_TAC[S2N_RFC_VAL5] THEN
  S2N_RFC_HHWM5_TAC THEN
  SUBGOAL_THEN `val(brc:int32) + val(len:int16) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(val(brc:int32) + 5) - 5 + val(len:int16) <= val(bsize:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_RFC_MAIN_INIT_TAC THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = 5` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
    REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `hb = CONS t (APPEND (tls_u16 v) (tls_u16 len))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (find_term ((=) `tls_u16 len`)) (concl th))) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  S2N_RFC_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFC_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFC_MAIN_RUN_HDR_TAC ["ubb",`ub:byte list`];;

(* ------------------------------------------------------------------------- *)
(* Tactics for the paths with hwc < 5: the facts about the number 5 - hwc of *)
(* header bytes to get, the run up to the call of s2n_recv_buffer_in(conn, 5 *)
(* - hwc) (S2N_RFC_HRECV_TAC, split on its outcome), s2n_stuffer_copy of kk  *)
(* bytes from buffer_in to header_in (S2N_RFC_HCOPY_TAC) and the facts for   *)
(* S2N_RFC_HDR after the copy (S2N_RFC_PREHDR_TAC).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_HWCLT5_FACTS_TAC =
  SUBGOAL_THEN
   `val(hwc:int32) < 5 /\ val(hwc:int32) <= 5 /\
    val(word_sub (word 5) hwc:int32) = 5 - val hwc /\
    val(word(5 - val(hwc:int32)):int64) = 5 - val hwc /\
    5 - val(hwc:int32) < 2 EXP 32 /\
    ~(val(bsize:int32) < val(brc:int32) + (5 - val(hwc:int32))) /\
    val(brc:int32) + (5 - val(hwc:int32)) <= val(bsize:int32) /\
    val(bdata:int64) + val(bsize:int32) <= 2 EXP 64 /\
    val(bwc:int32) <= val(bsize:int32) /\
    val(word_sub bwc brc:int32) = val bwc - val brc /\
    val(bdata:int64) + val(bwc:int32) <= 2 EXP 64 /\
    ~(5 < val(hwc:int32) + (5 - val hwc)) /\
    val(hwc:int32) + (5 - val hwc) <= 5`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
                S2N_RFC_VAL5] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN REPEAT COND_CASES_TAC THEN
    TRY(MATCH_MP_TAC MOD_LT) THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add conn (word 1624):int64) = val conn + 1624`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1624 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add conn (word 1624):int64 = word 0) /\
                val(word_add conn (word 1624):int64) + 5 <= 2 EXP 64 /\
                ~(word_add conn (word 1672):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT]] THEN
    UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
    `val(word_add conn (word 1624):int64) = val conn + 1624`)) THEN
  SUBGOAL_THEN
   `~(&(val(hwc:int32)) - &4:int = &(val(word_sub hwc (word 4))) /\
      ~(val(word_sub hwc (word 4):int32) = 0))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `4 <= val(hwc:int32)` THENL
     [SUBGOAL_THEN `val(word_sub hwc (word 4):int32) = 0`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
      MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
      REWRITE_TAC[INT_OF_NUM_LT; INT_POS] THEN S2N_VAL_ARITH_TAC];
    ALL_TAC];;

let S2N_RFC_HWCLT5_START_TAC =
  S2N_RFC_MAIN_INIT_TAC THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                 val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = val(hwc:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add conn (word 1624),
                                 val(hwc:int32))) s0`)) THEN
    REWRITE_TAC[S2N_RFC_LENGTH_BYTELIST]; ALL_TAC] THEN
  S2N_RFC_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFC_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFC_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0];;

let S2N_RFC_HRECV_TAC k =
  SUBGOAL_THEN (S2N_RFC_AT `read X1 s = word(5 - val(hwc:int32)):int64`
                 (k-1)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV S2N_RFC_ZX_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; WORD_SUB_0] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 - val(hwc:int32) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = S2N_RFC_AT `read X1 s` (k-1) &&
    not(rand(concl th) = `word(5 - val(hwc:int32)):int64`))) THEN
  S2N_RFC_SIM S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word(5 - val(hwc:int32)):int64`; `bdata:int64`;
    `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`;
    `read (memory :> bytes8(word_add conn (word 1708))) s`;
    `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
    `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `intr:num->num`; `outp:num->byte list`; `fair:bool`] k THEN
  TRY(S2N_RFC_RECV_FACTS_TAC THEN S2N_RFC_COND_TAC);;

(* The copy of kk header bytes (kv = val kk) from buffer_in, whose write    *)
(* cursor has the value fwcv: bf is the fact of the bytes at the read      *)
(* cursor (with x its right side), from a bytelist fact of nwit bytes there *)

let S2N_RFC_HCOPY_TAC (kk,kv,fwcv,bf,nwit,x) k =
  SUBGOAL_THEN (S2N_RFC_AT (mk_eq(`read W2 s:int32`,kk)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFC_ZX_CONV THEN
    FIRST [MATCH_MP_TAC S2N_RFC_CSEL32_LE; MATCH_MP_TAC S2N_RFC_CSEL32_LT]
    THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (S2N_RFC_AT bf (k-1)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFC_BYTES_OF_LIST THEN EXISTS_TAC nwit THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (vsubst [kv,`kv:num`; fwcv,`fwcv:num`]
     `val(brc:int32) + kv <= fwcv /\ ~(fwcv < val brc + kv) /\
      val(bdata:int64) + fwcv <= 2 EXP 64 /\
      ~(5 < val(hwc:int32) + kv) /\ val hwc + kv <= 5`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (x,k) ->
    MP_TAC(SPECL [`bdata:int64`; `val(bsize:int32)`; `val(brc:int32)`;
                  kv; x; k] S2N_RFC_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word 4624):int64`,`4624`;
    `tlsb:int64`,`36`; `conn:int64`,`4280`] THEN
  SUBGOAL_THEN
   (vsubst [kk,`kk:int32`]
     `nonoverlapping (word_add (word_add conn (word 1624):int64)
                        (word(val(hwc:int32))),val(kk:int32))
                     (tlsb:int64,36)`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = vsubst [kk,`kk:int32`] `val(kk:int32)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    MP_TAC(SPECL [`conn:int64`; `4280`; `1624 + val(hwc:int32)`; kv;
                  `tlsb:int64`; `36`] S2N_RFC_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [(ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
         FIRST_ASSUM ACCEPT_TAC) ORELSE FIRST_ASSUM ACCEPT_TAC;
        S2N_VAL_ARITH_TAC];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  ABBREV_TAC
   (mk_eq(`ecopy:int32`,
          S2N_RFC_AT `read (memory :> bytes32(word_add tlsb
                        (word tls_s2n_errno))) s` (k-1))) THEN
  S2N_RFC_SIM S2N_RFC_COPY
   [`conn:int64`; `word_add conn (word 1672):int64`; kk; `bdata:int64`;
    `brc:int32`; `read (memory :> bytes32(word_add conn (word 1700))) s`;
    x; `hwc:int32`;
    `read (memory :> bytes32(word_add conn (word 1664))) s`;
    `read (memory :> bytes8(word_add conn (word 1668))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `ecopy:int32`] k THEN
  S2N_RFC_EK_RESOLVE_TAC k;;

(* Before S2N_RFC_HDR after the copy (state k): the 5 header bytes, the     *)
(* cursors of header_in and buffer_in, and the bytes of buffer_in after its *)
(* new read cursor, for the stream x of buffer_in from brc (nx bytes: ub or *)
(* APPEND ub (SUB_LIST(0,m) (inp st)), m received) and its write cursor wcv *)

let S2N_RFC_PREHDR_TAC (m,x,nx,wcv) k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  let l = vsubst [x,`x:byte list`]
           `SUB_LIST(0,5 - val(hwc:int32)) (x:byte list)` in
  SUBGOAL_THEN (vsubst [l,`l:byte list`]
                 `LENGTH(l:byte list) = 5 - val(hwc:int32)`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND; SUB_0] THEN
    TRY(REWRITE_TAC[LENGTH_SUB_LIST; SUB_0]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN TRY REFL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[MIN] THEN
    TRY COND_CASES_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   (at (vsubst [l,`l:byte list`]
     `read (memory :> bytelist(word_add conn (word(1624 + val(hwc:int32))),
                               5 - val hwc)) s = (l:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word(1624 + val(hwc:int32))):int64`;
                   l; s] S2N_RFC_LIST_OF_BYTES) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add conn (word 1624),5)) s =
                    CONS t (APPEND (tls_u16 v) (tls_u16 len))`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word 1624):int64`; `val(hwc:int32)`;
                   `5 - val(hwc:int32)`; `hb:byte list`; l; s]
                  S2N_RFC_BYTELIST_APPEND) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(hwc:int32) + 5 - val hwc = 5` SUBST1_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   m; `val(hwc:int32)`; `5 - val(hwc:int32)`; `t:byte`;
                   `v:int16`; `len:int16`] S2N_RFC_HEADER_LEMMA) THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1660))) s`)) THEN
  REWRITE_TAC[WORD_RULE `word_add x (word_sub y x):int32 = y`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `word_add brc (word_sub (word 5) hwc):int32 =
                word((val brc + 5) - val hwc) /\
                val(word((val(brc:int32) + 5) - val(hwc:int32)):int32) =
                (val brc + 5) - val hwc`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RFC_VAL_WORD32 THEN
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC;
      DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
      SUBGOAL_THEN
       `val(brc:int32) + 5 - val(hwc:int32) = (val brc + 5) - val hwc`
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    at `read (memory :> bytes32(word_add conn (word 1696))) s`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (at (vsubst [wcv,`wcv:num`; nx,`nx:num`; x,`x:byte list`]
     `read (memory :> bytelist(word_add bdata
         (word((val(brc:int32) + 5) - val(hwc:int32))),
         wcv - ((val brc + 5) - val hwc))) s =
      SUB_LIST(5 - val hwc,nx - (5 - val hwc)) (x:byte list)`))
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add bdata (word(val(brc:int32))):int64`;
                   `5 - val(hwc:int32)`;
                   vsubst [nx,`nx:num`] `nx - (5 - val(hwc:int32))`;
                   x; s] S2N_RFC_BYTELIST_SPLIT) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       (vsubst [nx,`nx:num`]
         `(5 - val(hwc:int32)) + (nx - (5 - val hwc)) = nx`)
      SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN
     `val(brc:int32) + 5 - val(hwc:int32) = (val brc + 5) - val hwc`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     (vsubst [wcv,`wcv:num`; nx,`nx:num`]
       `wcv - ((val(brc:int32) + 5) - val(hwc:int32)) =
        nx - (5 - val hwc)`)
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC];;

(* The bytes of buffer_in from its read cursor after a receive of m bytes *)

let S2N_RFC_RECVBYTES_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  SUBGOAL_THEN
   (at `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                 (val(bwc:int32) - val brc) + m)) s =
        APPEND ub (SUB_LIST(0,m) (inp(st:num)))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFC_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `val(brc:int32) + val(bwc:int32) - val brc = val bwc`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths with hwc < 5. With enough bytes in buffer_in for the header     *)
(* (S2N_RFC_ENOUGH_TAC) nothing is received for it; otherwise                *)
(* s2n_recv_buffer_in receives m bytes (S2N_RFC_RECV_OK_TAC if they complete *)
(* the header, S2N_RFC_RECV_FAIL_TAC otherwise, for its two outcomes of      *)
(* read_closed). The ends abbreviate the values of hwc, len and the cursors  *)
(* of buffer_in (for the frame), and give the m of the statement: the bytes  *)
(* received for the header, plus those m' received for the fragment.         *)
(* ------------------------------------------------------------------------- *)

(* The high water mark of header_in after the copy of the missing header   *)
(* bytes: 5                                                                *)

let S2N_RFC_HWM5 = prove
 (`!h:int32. val h <= 5 ==> (if 5 <= val h then h else word 5) = word 5`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let S2N_RFC_HWM5_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE `word_add x (word_sub y x):int32 = y`;
                              S2N_RFC_VAL5]) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val(hhwm:int32) <= 5`
    then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RFC_HWM5 th])
    else NO_TAC);;

let S2N_RFC_MAIN_ABBREV_TAC =
  ABBREV_TAC `hwcn = val(hwc:int32)` THEN
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bwcn = val(bwc:int32)` THEN
  ABBREV_TAC `ihn = val(ihwm:int32)` THEN
  ABBREV_TAC `isn = val(isize:int32)`;;

let S2N_RFC_ENOUGH_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  ARM_STEPS_TAC ex (24--29) THEN S2N_RFC_HRECV_TAC 30 THEN
  ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFC_HCOPY_TAC
   (`word_sub (word 5) hwc:int32`, `5 - val(hwc:int32)`, `val(bwc:int32)`,
    `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                           5 - val(hwc:int32))) s =
     num_of_bytelist(SUB_LIST(0,5 - val hwc) ub)`,
    `val(bwc:int32) - val(brc:int32)`,
    `num_of_bytelist(SUB_LIST(0,5 - val(hwc:int32)) ub)`) 40 THEN
  ARM_STEPS_TAC ex (41--43) THEN
  S2N_RFC_PREHDR_TAC
   (`0`, `ub:byte list`, `val(bwc:int32) - val(brc:int32)`,
    `val(bwc:int32)`) 43 THEN
  S2N_RFC_HWM5_TAC THEN
  SUBGOAL_THEN `(val(brc:int32) + 5) - val(hwc:int32) <= val(bwc:int32)`
  ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_RFC_HDR_APPLY_TAC
   ["brc",`word((val(brc:int32) + 5) - val(hwc:int32)):int32`;
    "ubb",`SUB_LIST(5 - val(hwc:int32),
                    val(bwc:int32) - val(brc:int32) - (5 - val hwc))
                   (ub:byte list)`] 44 THEN
  S2N_RFC_MAIN_RUN_TAC;;

let S2N_RFC_RECV_OK_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFC_RECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFC_HCOPY_TAC
   (`word_sub (word 5) hwc:int32`, `5 - val(hwc:int32)`,
    `val(bwc:int32) + m`,
    vsubst [x,`x:byte list`]
     `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                            5 - val(hwc:int32))) s =
      num_of_bytelist(SUB_LIST(0,5 - val hwc) x)`,
    `(val(bwc:int32) - val(brc:int32)) + m`,
    vsubst [x,`x:byte list`]
     `num_of_bytelist(SUB_LIST(0,5 - val(hwc:int32)) x)`) 40 THEN
  ARM_STEPS_TAC ex (41--43) THEN
  S2N_RFC_PREHDR_TAC
   (`m:num`, x, `(val(bwc:int32) - val(brc:int32)) + m`,
    `val(bwc:int32) + m`) 43 THEN
  S2N_RFC_HWM5_TAC THEN
  ABBREV_TAC `st2 = read (memory :> bytes(io,iol)) s43` THEN
  SUBGOAL_THEN
   `(val(brc:int32) + 5) - val(hwc:int32) <= val(bwc:int32) + m /\
    val(word(MAX (val(bhwm:int32)) (val(bwc:int32) + m)):int32) =
    MAX (val bhwm) (val bwc + m) /\
    val(bwc:int32) + m <= MAX (val(bhwm:int32)) (val bwc + m) /\
    MAX (val(bhwm:int32)) (val(bwc:int32) + m) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC S2N_RFC_VAL_WORD32 THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32]) THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_RFC_HDR_APPLY_TAC
   ["brc",`word((val(brc:int32) + 5) - val(hwc:int32)):int32`;
    "bwc",`word(val(bwc:int32) + m):int32`;
    "bhwm",`word(MAX (val(bhwm:int32)) (val(bwc:int32) + m)):int32`;
    "ubb",vsubst [x,`x:byte list`]
     `SUB_LIST(5 - val(hwc:int32),
               (val(bwc:int32) - val(brc:int32) + m) - (5 - val hwc))
              (x:byte list)`;
    "st",`st2:num`; "wb",`word_add wb (word m):int64`] 44 THEN
  S2N_RFC_MAIN_RUN_TAC;;

let S2N_RFC_HFAIL_END_TAC =
  SUBGOAL_THEN
   `LENGTH(APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))) =
    (val(bwc:int32) + m) - val(brc:int32)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m <= n ==> MIN m n = m`] THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let s = rand w in
    let at t = vsubst [s,`s:armstate`] t in
    SUBGOAL_THEN (at
     `read (memory :> bytelist(word_add conn (word 1624),
        val(hwc:int32) + (val(bwc:int32) + m) - val(brc:int32))) s =
      APPEND hb (APPEND ub (SUB_LIST(0,m) ((inp:num->byte list) st)))`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RFC_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = at
         `read (memory :> bytes(word_add conn
            (word(1624 + val(hwc:int32))),
            (val(bwc:int32) + m) - val(brc:int32))) s`)) THEN
      FIRST_ASSUM(fun th ->
        if concl th =
           `LENGTH(APPEND (ub:byte list) (SUB_LIST(0,m)
              ((inp:num->byte list) st))) =
            (val(bwc:int32) + m) - val(brc:int32)`
        then REWRITE_TAC[GSYM th] else failwith "") THEN
      REWRITE_TAC[SUB_LIST_LENGTH] THEN
      DISCH_THEN(MP_TAC o MATCH_MP S2N_RFC_LIST_OF_BYTES) THEN SIMP_TAC[];
      ALL_TAC]) THEN
  S2N_RFC_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN EXISTS_TAC `m:num` THEN
  SUBGOAL_THEN `hwcn + bwcn - brcn + m < 5` (fun th -> REWRITE_TAC[th])
  THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hwcn + (bwcn + m) - brcn = hwcn + bwcn - brcn + m`
  ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(S2N_RFC_CODES_TAC THEN NO_TAC) THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         can (find_term ((=) `word 1624:int64`)) (lhand(concl th)) &&
         can (find_term ((=) `hb:byte list`)) (rand(concl th))
      then MP_TAC th else failwith "") THEN
    ASM_REWRITE_TAC[];
    CONV_TAC WORD_RULE];;

let S2N_RFC_RECV_FAIL_TAC =
  let ex = S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFC_RECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFC_HCOPY_TAC
   (`word_sub (word(val(bwc:int32) + m)) brc:int32`,
    `(val(bwc:int32) + m) - val(brc:int32)`, `val(bwc:int32) + m`,
    vsubst [x,`x:byte list`]
     `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                            (val(bwc:int32) + m) - val brc)) s =
      num_of_bytelist(SUB_LIST(0,(val bwc + m) - val brc) x)`,
    `(val(bwc:int32) - val(brc:int32)) + m`,
    vsubst [x,`x:byte list`]
     `num_of_bytelist(SUB_LIST(0,(val(bwc:int32) + m) - val(brc:int32))
                       x)`) 40 THEN
  S2N_RFC_MAIN_RUN_TAC THEN
  S2N_RFC_HFAIL_END_TAC;;

let S2N_RFC_B_ABBREV_TAC =
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bwcn = val(bwc:int32)` THEN
  ABBREV_TAC `ihn = val(ihwm:int32)` THEN
  ABBREV_TAC `isn = val(isize:int32)`;;

let S2N_RFC_B_REST_TAC =
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  S2N_RFC_EXISTS_M_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(ub:byte list) = bwcn - brcn` then
      REWRITE_TAC[REWRITE_RULE[th]
        (ISPEC `ub:byte list` S2N_RFC_SUB_LIST_APPEND_0);
                  S2N_RFC_CONS5_SUB_LIST; S2N_RFC_CONS5_SUB_LIST_GEN;
                  ADD_SUB; ADD_SUB2; SUB_ADD_LCANCEL; LT_ADD_LCANCEL;
                  EQ_ADD_LCANCEL; ARITH_RULE `~(5 + x < 5)`; LE_0; SUB_0;
                  SUB_LIST_LENGTH; ADD_CLAUSES]
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  S2N_RFC_OUTCOME_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(S2N_RFC_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY(S2N_RFC_BLIND_NB_TAC THEN NO_TAC);;

let S2N_RFC_B_END_TAC =
  S2N_RFC_B_ABBREV_TAC THEN S2N_FINAL_TAC THEN S2N_RFC_B_REST_TAC;;

(* Linear arithmetic with the assumptions about numbers whose variables    *)
(* all occur in the goal (fast with many assumptions)                       *)

let S2N_RFC_ARITH_TAC =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<=";">";">="] in
  let ok tm = is_num_relop tm || (is_neg tm && is_num_relop (dest_neg tm)) in
  W(fun (asl,w) ->
    let vs = frees w in
    let sel = filter (fun (_,th) -> let c = concl th in
                ok c && subset (frees c) vs) asl in
    MAP_EVERY (MP_TAC o snd) sel THEN CONV_TAC ARITH_RULE);;

(* The end of the paths with the header completed from buffer_in (hwcn < 5, *)
(* 5 - hwcn <= bwcn - brcn): the arithmetic of the counts for the witness   *)
(* m (or 0), the stream after the header as the bytes of buffer_in after its *)
(* new read cursor, and the bytes of the fragment received                   *)

let S2N_RFC_C_REST_TAC =
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  W(fun (asl,w) ->
    let has v = exists (fun (_,th) -> mem v (frees(concl th))) asl in
    let mw = if has `m:num` then `m:num` else `0` in
    let arith = vsubst [mw,`mm:num`]
     `~(hwcn + bwcn - brcn + mm < 5) /\
      (hwcn + bwcn - brcn + mm < 5 + lenn <=>
       bwcn - ((brcn + 5) - hwcn) + mm < lenn) /\
      (hwcn + bwcn - brcn + mm) - 5 = bwcn - ((brcn + 5) - hwcn) + mm /\
      (hwcn + bwcn - brcn + mm = 5 + lenn <=>
       bwcn - ((brcn + 5) - hwcn) + mm = lenn) /\
      (hwcn + bwcn - brcn + mm) - (5 + lenn) =
      (bwcn - ((brcn + 5) - hwcn) + mm) - lenn` in
    EXISTS_TAC mw THEN
    SUBGOAL_THEN arith (fun th -> REWRITE_TAC[th]) THENL
     [S2N_RFC_ARITH_TAC; ALL_TAC]) THEN
  SUBGOAL_THEN
   `!p x. SUB_LIST(5 + p,x) (APPEND hb (APPEND ub (inp(st:num)))) =
          SUB_LIST(p,x)
           (APPEND (SUB_LIST(5 - hwcn,bwcn - brcn - (5 - hwcn)) ub)
                   ((inp:num->byte list) st))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH(ub:byte list) = bwcn - brcn`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_RFC_STREAM5_BUF THEN ASM_REWRITE_TAC[] THEN
    S2N_RFC_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH(SUB_LIST(5 - hwcn,bwcn - brcn - (5 - hwcn)) (ub:byte list)) =
    bwcn - ((brcn + 5) - hwcn)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN
    POP_ASSUM MP_TAC THEN S2N_RFC_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun sth ->
    if is_forall(concl sth) &&
       can (find_term ((=) `5 - hwcn`)) (concl sth) then
    FIRST_ASSUM(fun lth ->
      if is_eq(concl lth) && is_comb(lhand(concl lth)) &&
         rator(lhand(concl lth)) = `LENGTH:byte list->num` &&
         can (find_term ((=) `5 - hwcn`)) (lhand(concl lth)) then
        REWRITE_TAC[sth;
          REWRITE_RULE[ADD_CLAUSES] (SPEC `0` sth);
          REWRITE_RULE[lth] (ISPEC (rand(lhand(concl lth)))
                                   S2N_RFC_SUB_LIST_APPEND_0);
          LE_0; SUB_0; SUB_LIST_LENGTH]
      else NO_TAC)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  S2N_RFC_OUTCOME_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(S2N_RFC_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY(S2N_RFC_BLIND_NB_TAC THEN NO_TAC);;

let S2N_RFC_C_END_TAC =
  S2N_RFC_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN S2N_RFC_C_REST_TAC;;

(* The exactness of the receives when recv_buffering is off: the header     *)
(* receive got exactly the missing header bytes, and the fragment receive   *)
(* exactly the fragment (or nothing, for an empty fragment)                 *)

let S2N_RFC_EXACT_TAC =
  ASM_CASES_TAC `bit 21 (cfl:int32)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~bit 21 (cfl:int32)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `m' = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if is_neg(concl th) && is_binary "<" (dest_neg(concl th)) &&
         can (find_term ((=) `m':num`)) (concl th) &&
         can (find_term ((=) `lenn:num`)) (concl th)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_RFC_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      is_conj(lhand(concl th)) &&
      lhand(lhand(concl th)) = `~bit 21 (cfl:int32)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_RFC_ARITH_TAC];;

(* The end of the paths with the header completed by a receive of m bytes  *)
(* (hwcn < 5, bwcn - brcn < 5 - hwcn): the witness m + m' (m' the bytes    *)
(* received for the fragment; m alone after a failed parse of the header), *)
(* the arithmetic of the counts, the input left after both receives, the   *)
(* stream after the header and the bytes of the fragment received          *)

let S2N_RFC_D_UBB =
  `SUB_LIST(5 - hwcn,(bwcn - brcn + m) - (5 - hwcn))
    (APPEND ub (SUB_LIST(0,m) ((inp:num->byte list) st)))`;;

let S2N_RFC_D_REST_TAC =
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  W(fun (asl,w) ->
    let has v = exists (fun (_,th) -> mem v (frees(concl th))) asl in
    if not(has `m':num`) then
      EXISTS_TAC `m:num` THEN
      SUBGOAL_THEN `~(hwcn + bwcn - brcn + m < 5)`
       (fun th -> REWRITE_TAC[th]) THENL [S2N_RFC_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN TRY(S2N_RFC_BLIND_NB_TAC THEN NO_TAC)
    else
      SUBGOAL_THEN `m' <= LENGTH((inp:num->byte list) st) - m` ASSUME_TAC
      THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
          `m' <= LENGTH(SUB_LIST(m,LENGTH((inp:num->byte list) st) - m)
                                (inp st))`)) THEN
        MP_TAC(ISPECL [`(inp:num->byte list) st`; `m:num`]
                      S2N_RFC_LENGTH_DROP) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `m + m':num` THEN
      SUBGOAL_THEN
       `~(hwcn + bwcn - brcn + m + m' < 5) /\
        (hwcn + bwcn - brcn + m + m' < 5 + lenn <=>
         (bwcn + m) - ((brcn + 5) - hwcn) + m' < lenn) /\
        (hwcn + bwcn - brcn + m + m') - 5 =
        (bwcn + m) - ((brcn + 5) - hwcn) + m' /\
        (hwcn + bwcn - brcn + m + m') - (5 + lenn) =
        ((bwcn + m) - ((brcn + 5) - hwcn) + m') - lenn /\
        bwcn + m + m' = (bwcn + m) + m' /\
        m + m' <= LENGTH((inp:num->byte list) st)`
       (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN S2N_RFC_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`(inp:num->byte list) st`; `m:num`; `m':num`]
                    S2N_RFC_DROP_DROP) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      SUBGOAL_THEN
       (vsubst [S2N_RFC_D_UBB,`u:byte list`]
         `!p x. SUB_LIST(5 + p,x) (APPEND hb (APPEND ub (inp(st:num)))) =
                SUB_LIST(p,x)
                 (APPEND (u:byte list)
                   (SUB_LIST(m,LENGTH((inp:num->byte list) st) - m)
                            (inp st)))`)
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        FIRST_ASSUM(fun th ->
          if concl th = `LENGTH(ub:byte list) = bwcn - brcn`
          then REWRITE_TAC[GSYM th] else NO_TAC) THEN
        MATCH_MP_TAC S2N_RFC_STREAM5 THEN ASM_REWRITE_TAC[] THEN
        S2N_RFC_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       (vsubst [S2N_RFC_D_UBB,`u:byte list`]
         `LENGTH(u:byte list) = (bwcn + m) - ((brcn + 5) - hwcn)`)
      ASSUME_TAC THENL
       [REWRITE_TAC[LENGTH_SUB_LIST; LENGTH_APPEND; SUB_0] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `MIN m (LENGTH((inp:num->byte list) st)) = m`
        SUBST1_TAC THENL
         [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN
          POP_ASSUM MP_TAC THEN S2N_RFC_ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[MIN; LE_REFL] THEN S2N_RFC_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `word_add (wb:int64) (word(m + m')) =
        word_add (word_add wb (word m)) (word m')`
      ASSUME_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
      SUBGOAL_THEN
       `MAX (val(bhwm:int32)) ((bwcn + m) + m') =
        MAX (MAX (val bhwm) (bwcn + m)) ((bwcn + m) + m')`
      ASSUME_TAC THENL [REWRITE_TAC[S2N_RFC_MAX_MAX]; ALL_TAC] THEN
      FIRST_ASSUM(fun sth ->
        if is_forall(concl sth) &&
           can (find_term ((=) `5 - hwcn`)) (concl sth) then
        FIRST_ASSUM(fun lth ->
          if is_eq(concl lth) && is_comb(lhand(concl lth)) &&
             rator(lhand(concl lth)) = `LENGTH:byte list->num` &&
             can (find_term ((=) `5 - hwcn`)) (lhand(concl lth)) then
            REWRITE_TAC[sth;
              REWRITE_RULE[ADD_CLAUSES] (SPEC `0` sth);
              REWRITE_RULE[lth] (ISPEC (rand(lhand(concl lth)))
                                       S2N_RFC_SUB_LIST_APPEND_0);
              LE_0; SUB_0; SUB_LIST_LENGTH]
          else NO_TAC)
        else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(S2N_RFC_EXACT_TAC THEN NO_TAC) THEN
      S2N_RFC_OUTCOME_TAC THEN
      REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY(S2N_RFC_UNPAD_EXISTS_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY(S2N_RFC_BLIND_NB_TAC THEN NO_TAC));;

let S2N_RFC_D_END_TAC =
  S2N_RFC_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN S2N_RFC_D_REST_TAC;;

(* ------------------------------------------------------------------------- *)
(* The contract of the error blinding is used for what it gives about the    *)
(* return only (the stack pointer and the registers are in its frame): its   *)
(* postcondition is weakened to read PC s = returnaddress, as the one of the *)
(* earlier contract was (the other facts that it gives, the outcome and the  *)
(* new value of AWS-LC's region among them, are not used here, and the       *)
(* existential variable of the latter would be taken for a variable of the   *)
(* proof by its tactics). The variables of the contract are replaced by      *)
(* variants before they are generalized again, since the statement has       *)
(* variables of the same names.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_ENS_WEAK = prove
 (`!(step:A->A->bool) P (Q:A->bool) (Q':A->bool) C.
     (!s. Q s ==> Q' s) ==> ensures step P Q C ==> ensures step P Q' C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let s2n_rfc_weaken th =
  let vs0,_ = strip_forall (concl th) in
  let rec fresh avoid vl =
    match vl with
      [] -> []
    | v::rest -> let v' = variant avoid v in v' :: fresh (v'::avoid) rest in
  let vs = fresh (thm_frees th) vs0 in
  let th1 = SPECL vs th in
  let ant,ens = dest_imp (concl th1) in
  let args = snd(strip_comb ens) in
  let stp = el 0 args and p = el 1 args and q = el 2 args and c = el 3 args in
  let ra = el (index `returnaddress:int64` vs0) vs in
  let s = mk_var("s",`:armstate`) in
  let e = el (index `e:int32` vs0) vs in
  let errs = ek_errno `tlsb:int64` s in
  let q' = mk_abs(s,mk_conj(mk_eq(mk_comb(`read PC:armstate->int64`,s),ra),
             mk_disj(mk_eq(errs,e),
                     mk_neg(mk_comb(`s2n_blinding_ignored_gcc13_O2`,
                                    errs))))) in
  let imp = ISPECL [stp;p;q;q';c] S2N_RFC_ENS_WEAK in
  let hq = prove(lhand(concl imp),
    GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  GENL vs (DISCH ant (MP (MP imp hq) (UNDISCH th1)));;

(* ------------------------------------------------------------------------- *)
(* The proof: the paths by in_status, by the bytes of the header already in  *)
(* header_in (hwc = 5) or in buffer_in, and by the outcome of the receive of *)
(* the missing header bytes.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RFC_MAIN_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mm,rest = CONJ_PAIR rest in
    let ms,rest = CONJ_PAIR rest in
    let rc,rest = CONJ_PAIR rest in
    let clc,rest = CONJ_PAIR rest in
    let nsc,rest = CONJ_PAIR rest in
    let rbc,rest = CONJ_PAIR rest in
    let prc,rest = CONJ_PAIR rest in
    let bl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC errc THEN ASSUME_TAC mm THEN
    ASSUME_TAC ms THEN ASSUME_TAC rc THEN ASSUME_TAC clc THEN
    ASSUME_TAC nsc THEN ASSUME_TAC rbc THEN ASSUME_TAC prc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "bl"
     (s2n_rfc_weaken (REWRITE_RULE[s2n_blinding_contract_ek_gcc13_O2] bl)) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0) /\
                ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1632 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  S2N_RFC_GUARD_NONZERO_TAC THEN S2N_RFC_PEER_FACTS_TAC THEN
  ASSUME_TAC(SPEC `len:int16` S2N_RFC_VAL_ZX16);;

let S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RFC_MAIN_INTRO_TAC THEN
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFC_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_RFC_MAIN_RUN_TAC THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN S2N_RFC_MAIN_RUN_TAC THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `val(hwc:int32) = 5` THENL
   [S2N_RFC_HWC5_TAC THEN S2N_RFC_B_END_TAC; ALL_TAC] THEN
  S2N_RFC_HWCLT5_FACTS_TAC THEN S2N_RFC_HWCLT5_START_TAC THEN
  ASM_CASES_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)`
  THENL
   [S2N_RFC_ENOUGH_TAC THEN S2N_RFC_C_END_TAC;
    ARM_STEPS_TAC S2N_READ_FULL_RECORD_CODES_GCC13_O2_EXEC (24--29) THEN
    S2N_RFC_HRECV_TAC 30 THENL
     [S2N_RFC_RECV_OK_TAC THEN S2N_RFC_D_END_TAC;
      S2N_RFC_RECV_FAIL_TAC; S2N_RFC_RECV_FAIL_TAC]]);;
