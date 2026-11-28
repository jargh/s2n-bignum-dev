(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_full_record_spec.ml, in four parts by    *)
(* the points of the code where they start, each a theorem about the rest of *)
(* the function with its stack frame set up (stated with the stack pointer   *)
(* at the entry): the tail from the test of isSSLv2 (S2N_RFR_TAIL: the test  *)
(* of trial decryption, s2n_record_parse, the error blinding and             *)
(* s2n_tls13_parse_record_type), the fragment (S2N_RFR_BODY:                 *)
(* s2n_stuffer_rewind_read, s2n_recv_buffer_in and s2n_recv_in_init, then    *)
(* the tail), the header (S2N_RFR_HDR: the test for SSL 2.0 and              *)
(* s2n_record_header_parse, then the fragment) and the entry (the kTLS and   *)
(* in_status tests, s2n_stuffer_reread, and s2n_recv_buffer_in and           *)
(* s2n_stuffer_copy for the missing header bytes, then the header).          *)
(* s2n_stuffer_rewind_read and the error blinding with a guard that holds    *)
(* NULL (it then does nothing) are proved from their code here               *)
(* (S2N_RFR_REWIND, S2N_RFR_BLIND0).                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_READ_FULL_RECORD_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
                         "s2n_connection_apply_error_blinding";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words: the carry flag of a 32-bit subtraction, values of     *)
(* small words, zero and sign extensions, the CSEL of the smaller of two     *)
(* lengths, and subregions.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_RFR_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFR_VAL5 = prove
 (`val(word 5:int32) = 5`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The test of a byte (loaded with ldrb) against a constant *)

let S2N_RFR_BYTE_EQ = prove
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

let S2N_RFR_BYTE_EQ_34 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `34`] S2N_RFR_BYTE_EQ)
                   (ARITH_RULE `34 < 256`))
and S2N_RFR_BYTE_EQ_23 =
  GEN `x:byte` (MP (SPECL [`x:byte`; `23`] S2N_RFR_BYTE_EQ)
                   (ARITH_RULE `23 < 256`));;

(* Chains of zero extensions *)

let S2N_RFR_WORD_ZX_ZX = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> word_zx(word_zx x:N word):P word = word_zx x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:M word` VAL_BOUND) THEN
  MATCH_MP_TAC(ARITH_RULE `a <= b ==> x < a ==> x < b`) THEN
  ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC);;

let S2N_RFR_ZX_CONV =
  SIMP_CONV[WORD_ZX_ZX; S2N_RFR_WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_8;
            DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_RFR_ZX16_64 = WORD_BLAST
 `word_zx(word_zx(x:int16):int32):int64 = word_zx x`;;

(* The sign bit of the first header byte (loaded with ldrsb) *)

let S2N_RFR_SX_BIT = WORD_BLAST
 `bit 31 (word_zx (word_zx (word_sx (t:byte):int32):int64):int32) <=>
  bit 7 t`;;

(* The csel of the smaller of a and the zero-extended length l *)

let S2N_RFR_CSEL_LE = prove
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

let S2N_RFR_CSEL_LT = prove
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

let S2N_RFR_CSEL32_LE = prove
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

let S2N_RFR_CSEL32_LT = prove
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

let S2N_RFR_NONOVERLAPPING_SUB = prove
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

let S2N_RFR_NONNULL = prove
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

let S2N_RFR_SUB_LIST_SUB_LIST = prove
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

let S2N_RFR_SUB_LIST_APPEND_RIGHT = prove
 (`!(l1:A list) l2 i n.
     SUB_LIST(LENGTH l1 + i,n) (APPEND l1 l2) = SUB_LIST(i,n) l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFR_SUB_LIST_APPEND_LEFT = prove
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

let S2N_RFR_SUB_LIST_APPEND_0 = prove
 (`!(l1:A list) l2 n.
     SUB_LIST(0,LENGTH l1 + n) (APPEND l1 l2) = APPEND l1 (SUB_LIST(0,n) l2)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_RFR_LENGTH_BYTELIST = prove
 (`!(a:int64) n s. LENGTH(read (memory :> bytelist(a,n)) s) = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFR_BYTELIST_APPEND = prove
 (`!(a:int64) m n l1 l2 s.
     read (memory :> bytelist(a,m)) s = l1 /\
     read (memory :> bytelist(word_add a (word m),n)) s = l2
     ==> read (memory :> bytelist(a,m + n)) s = APPEND l1 l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:byte list) = m /\ LENGTH(l2:byte list) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[S2N_RFR_LENGTH_BYTELIST]; ALL_TAC] THEN
  MP_TAC(INST [`a:int64`,`pc:int64`; `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; GSYM READ_COMPONENT_COMPOSE]);;

let S2N_RFR_BYTELIST_SPLIT = prove
 (`!(a:int64) m n l s.
     read (memory :> bytelist(a,m + n)) s = l
     ==> read (memory :> bytelist(a,m)) s = SUB_LIST(0,m) l /\
         read (memory :> bytelist(word_add a (word m),n)) s =
         SUB_LIST(m,n) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `n:num`;
                 `read (memory :> bytelist(a:int64,m)) s`;
                 `read (memory :> bytelist(word_add (a:int64) (word m),n)) s`;
                 `s:armstate`] S2N_RFR_BYTELIST_APPEND) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `m:num`; `s:armstate`]
                S2N_RFR_LENGTH_BYTELIST) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word m)`; `n:num`; `s:armstate`]
                S2N_RFR_LENGTH_BYTELIST) THEN
  SPEC_TAC(`read (memory :> bytelist(word_add (a:int64) (word m),n)) s`,
           `l2:byte list`) THEN
  SPEC_TAC(`read (memory :> bytelist(a:int64,m)) s`,`l1:byte list`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH];
    MP_TAC(ISPECL [`l1:byte list`; `l2:byte list`; `0`;
                   `LENGTH(l2:byte list)`]
                  S2N_RFR_SUB_LIST_APPEND_RIGHT) THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN SIMP_TAC[]]);;

let S2N_RFR_BYTES_OF_LIST = prove
 (`!(a:int64) n k l s.
     read (memory :> bytelist(a,n)) s = l /\ k <= n
     ==> read (memory :> bytes(a,k)) s = num_of_bytelist(SUB_LIST(0,k) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_RFR_BYTELIST_SPLIT) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN SIMP_TAC[]);;

let S2N_RFR_LIST_OF_BYTES = prove
 (`!(a:int64) l s.
     read (memory :> bytes(a,LENGTH l)) s = num_of_bytelist l
     ==> read (memory :> bytelist(a,LENGTH l)) s = l`,
  SIMP_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_RFR_BYTELIST_HD = prove
 (`!(a:int64) n h l s.
     read (memory :> bytelist(a,SUC n)) s = CONS h l
     ==> read (memory :> bytes8 a) s = h`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT; CONS_11] THEN
  MESON_TAC[]);;

let S2N_RFR_BYTELIST5_HD =
  CONV_RULE(ONCE_DEPTH_CONV NUM_SUC_CONV)
   (SPEC `4` (SPEC `a:int64` S2N_RFR_BYTELIST_HD));;

(* The 5 header bytes: hb, then the first k bytes of the stream after it *)

let S2N_RFR_HEADER_LEMMA = prove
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
                  S2N_RFR_SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; SUB_LIST_TOPSPLIT; ADD_CLAUSES;
                LENGTH_APPEND; LENGTH_SUB_LIST] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUB_0; ARITH_RULE `m <= n ==> MIN m n = m`] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`hb:byte list`; `APPEND (ub:byte list) l`; `k:num`]
                S2N_RFR_SUB_LIST_APPEND_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `h + 5 - h = 5` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC);;

(* The bytes of the fragment: m1 bytes received for the header, m2 after *)

let S2N_RFR_STREAM_LEMMA = prove
 (`!(hb:byte list) ub l h a m1 m2.
     LENGTH hb = h /\ LENGTH ub = a /\ h <= 5 /\ 5 - h <= a + m1 /\
     m1 + m2 <= LENGTH l
     ==> SUB_LIST(5,(h + a + m1 + m2) - 5) (APPEND hb (APPEND ub l)) =
         APPEND (SUB_LIST(5 - h,(a + m1) - (5 - h))
                  (APPEND ub (SUB_LIST(0,m1) l)))
                (SUB_LIST(0,m2) (SUB_LIST(m1,LENGTH l - m1) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hb:byte list`; `APPEND (ub:byte list) l`; `5 - h`;
                 `(h + a + m1 + m2) - 5`] S2N_RFR_SUB_LIST_APPEND_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `h + 5 - h = 5` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h + a + m1 + m2) - 5 = ((a + m1) - (5 - h)) + m2`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_SPLIT] THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`APPEND (ub:byte list) (SUB_LIST(0,m1) l)`;
                   `SUB_LIST(m1,LENGTH l - m1) (l:byte list)`; `5 - h`;
                   `(a + m1) - (5 - h)`] S2N_RFR_SUB_LIST_APPEND_LEFT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; SUB_LIST_TOPSPLIT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `m1 + m2 <= n ==> MIN m1 n = m1`] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `5 - h + (a + m1) - (5 - h) = a + m1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`ub:byte list`; `l:byte list`; `m1:num`; `m2:num`]
                  S2N_RFR_SUB_LIST_APPEND_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:byte list`; `m1:num`; `LENGTH(l:byte list) - m1`;
                   `0`; `m2:num`] S2N_RFR_SUB_LIST_SUB_LIST) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let S2N_RFR_CONS5_SUB_LIST = prove
 (`!(t:byte) v len x (y:byte list).
     SUB_LIST(5,x) (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) y) =
     SUB_LIST(0,x) y`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`CONS (t:byte) (APPEND (tls_u16 v) (tls_u16 len))`;
                 `y:byte list`; `0`; `x:num`]
         S2N_RFR_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[LENGTH; LENGTH_APPEND; LENGTH_TLS_U16; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_rewind_read(stuffer, n) for a stuffer that is not NULL (as in *)
(* s2n_tls13_parse_record_type_proof.ml): after s2n_blob_validate, if the    *)
(* read cursor rc is below n it reports S2N_ERR_STUFFER_OUT_OF_DATA, and     *)
(* otherwise the read cursor becomes rc - n.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_REWIND = prove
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
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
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
  run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RFR_CS; NOT_LE] THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_apply_error_blinding(guard) for a guard that holds NULL    *)
(* (the guard of s2n_read_full_record after a success): it returns 0. It     *)
(* uses 80 bytes of stack.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_BLIND0 = prove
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
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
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
(* cursor 0) and s2n_stuffer_copy into header_in (with the frame of its copy *)
(* of the bytes in both of its cases).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_REWIND0 =
  let th = SPECL [`stuffer:int64`; `word 0:int32`] S2N_RFR_REWIND in
  GENL [`stuffer:int64`]
   (REWRITE_RULE[VAL_WORD_0; LT; WORD_SUB_0] th);;

let S2N_RFR_PRT =
  let th = SPEC_ALL
    S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`word 0:int32`,`rc:int32`] th in
  GENL [`stuffer:int64`; `rt:int64`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `l:byte list`; `pc:num`; `returnaddress:int64`;
        `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; SUB_0; LE_0] th');;

let S2N_RFR_RII_ALL =
  let th = SPEC_ALL S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`total:int32`,`written:int32`] th in
  GENL [`conn:int64`; `total:int32`; `bdata:int64`; `bsize:int32`;
        `brc:int32`; `bwc:int32`; `bfl:byte`; `ifl:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[LT_REFL; SUB_REFL; CONJUNCT1 LT] th');;

let S2N_RFR_RHP =
  let th = SPEC_ALL
    S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th' = INST [`word_add conn (word 1624):int64`,`bdata:int64`;
                  `word 5:int32`,`bsize:int32`; `word 0:int32`,`rc:int32`;
                  `word 5:int32`,`wc:int32`] th in
  GENL [`conn:int64`; `h:int64`; `t:byte`; `v:int16`; `len:int16`;
        `est:byte`; `apv:byte`; `fl:byte`; `lrv:byte`; `pc:num`;
        `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
        `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[VAL_WORD_0; WORD_ADD_0; ADD_CLAUSES; S2N_RFR_VAL5;
                 LT_REFL; LE_REFL; LE_0] th');;

let S2N_RFR_COPY =
  let th0 = SPEC_ALL S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let th1 = INST [`word_add conn (word 1632):int64`,`to:int64`;
                  `word_add conn (word 1624):int64`,`tdata:int64`;
                  `word 5:int32`,`tsize:int32`] th0 in
  let th2 = REWRITE_RULE[S2N_RFR_VAL5] th1 in
  let th = GENL [`conn:int64`; `from:int64`; `len:int32`; `fdata:int64`;
                 `frc:int32`; `fwc:int32`; `x:num`; `twc:int32`;
                 `thwm:int32`; `tfl:byte`; `pc:num`; `returnaddress:int64`;
                 `stackpointer:int64`; `tga:int64`; `mmf:int64`;
                 `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] th2 in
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

(* ------------------------------------------------------------------------- *)
(* Tactics for the calls: S2N_RFR_AT t k is t at the state sk; S2N_RFR_SIM   *)
(* calls an image function by its theorem; S2N_RFR_CONTRACT_TAC lab args k   *)
(* calls by the contract labelled lab (args at the state of the call, before *)
(* the step k); S2N_RFR_BLIND_TAC k calls the error blinding (by             *)
(* S2N_RFR_BLIND0 if the guard holds NULL, otherwise by its contract);       *)
(* S2N_RFR_COND_TAC splits on the condition of a conditional assumption left *)
(* by a callee; S2N_RFR_WREG_TAC proves a fact about a W register from those *)
(* about the X registers.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RFR_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_FULL_RECORD_GCC13_O2_EXEC, th);;

let S2N_RFR_CONTRACT_TAC lab args k =
  REMOVE_THEN lab (fun th ->
    MP_TAC(SPECL (map (fun t -> S2N_RFR_AT t (k - 1)) args) th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; NONOVERLAPPING_CLAUSES] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC; ALL_TAC] THEN
    ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC
     ("s"^string_of_int k) THEN
    LABEL_TAC lab th);;

let S2N_RFR_BLIND_TAC k =
  let null = S2N_RFR_AT
   `read (memory :> bytes64(word_add (word_sub (stackpointer:int64)
           (word 96)) (word 88))) s = word 0` (k-1) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = null) asl
    then S2N_RFR_SIM S2N_RFR_BLIND0
          [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
           `pc:num`; `read X30 s`; `read SP s`] k
    else S2N_RFR_CONTRACT_TAC "bl"
          [`word_add (word_sub (stackpointer:int64) (word 96)) (word 88)`;
           `read (memory :> bytes64(word_add conn (word 1712))) s`;
           `read (memory :> bytes32(word_add conn (word 1720))) s`;
           `read X30 s`; `read SP s`] k);;

let S2N_RFR_COND_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) then
      let p,_ = dest_cond(concl th) in
      ASM_CASES_TAC p THENL
       [MP_TAC(REWRITE_RULE[ASSUME p] th);
        MP_TAC(REWRITE_RULE[ASSUME(mk_neg p)] th)] THEN
      STRIP_TAC
    else failwith "S2N_RFR_COND_TAC");;

let S2N_RFR_WREG_TAC tm =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFR_ZX_CONV THEN
    REWRITE_TAC[WORD_ZX_0] THEN
    TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY(CONV_TAC WORD_RULE); ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* The tail, from the test of isSSLv2 (at 513888, with the record type t     *)
(* stored at rt, isSSLv2 0 and in the view (pd,psz) of the fragment):        *)
(* s2n_early_data_is_trial_decryption_allowed, s2n_record_parse, and on its  *)
(* failure the error report (S2N_ERR_EARLY_DATA_TRIAL_DECRYPT if trial       *)
(* decryption is allowed) or the error blinding; on its success, for TLS 1.3 *)
(* application data, s2n_tls13_parse_record_type. The registers saved by the *)
(* code are in the frame at stackpointer - 96, and X22 holds the address of  *)
(* the guard of the error blinding (at stackpointer - 8).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_TAIL_STMT =
 `!conn rt ssl2 t apv eds mode sm htype mn hs12 pd psz pt sa sl
   pc stackpointer tga mmf msf tlsb ea el ev x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4192 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_read_full_record_record_parse_contract_gcc13_O2
      (word(pc + s2n_record_parse)) 4096 pc tga mmf msf tlsb ea el ev conn
      sa sl pt /\
     s2n_read_full_record_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) 4096 pc tga mmf msf
      tlsb ea el ev conn sa sl /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\ ~(pd = word 0) /\ val pd + val psz <= 2 EXP 64 /\
     (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
      mode = word S2N_SERVER
      ==> val htype < 256 /\ val mn < 32) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val psz; sa,sl; rt,1] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; pd,val psz; sa,sl; rt,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el]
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
                      (word s2n_connection__in))) s = pd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = psz /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = x30v /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = x30v /\
               read X19 s = x19v /\ read X20 s = x20v /\
               read X21 s = x21v /\ read X22 s = x22v /\
               (read X0 s = word 0xffffffff /\
                (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                 mode = word S2N_SERVER /\
                 ~(s2n_conn_message_type_gcc13_O2 sm hs12
                    (val htype) (val mn) = APPLICATION_DATA)
                 ==> read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) \/
                (if apv = word S2N_TLS13 /\ t = word TLS_APPLICATION_DATA then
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
                      ?c ty np.
                        tls_unpad 0 (REVERSE pt) = SOME(c,ty,np) /\
                        (if 2 EXP 14 < LENGTH c then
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
                           word(LENGTH c) /\
                           read (memory :> bytelist(pd,LENGTH c)) s = c))
                 else
                   read X0 s = word 0 /\
                   read (memory :> bytes8 rt) s = t)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4192),4192);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(pd,val psz);
                      memory :> bytes(sa,sl);
                      memory :> bytes(rt,1)])`;;

let S2N_RFR_EDTA =
 S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_RFR_TAIL_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_early_data_is_trial_decryption_allowed",
    (fun k ->
       SUBGOAL_THEN
        (S2N_RFR_AT `read (W1 :> bottom_16 :> bottom_8) s = (t:byte)` (k-1))
       ASSUME_TAC THENL
        [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                     READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
       S2N_RFR_SIM S2N_RFR_EDTA
        [`conn:int64`; `t:byte`; `eds:int32`; `mode:int32`; `sm:int32`;
         `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`; `read X30 s`;
         `read SP s`] k);
    layout "s2n_record_parse",
    S2N_RFR_CONTRACT_TAC "rp"
     [`read (memory :> bytes64(word_add conn (word 1712))) s`;
      `read (memory :> bytes32(word_add conn (word 1720))) s`;
      `read (memory :> bytes8(word_add conn (word 163))) s`;
      `read X30 s`; `read SP s`];
    layout "s2n_connection_apply_error_blinding", S2N_RFR_BLIND_TAC;
    layout "s2n_tls13_parse_record_type",
    (fun k ->
       SUBGOAL_THEN `val(word(LENGTH(pt:byte list)):int32) = LENGTH pt`
       ASSUME_TAC THENL
        [MATCH_MP_TAC S2N_RFR_VAL_WORD32 THEN
         MP_TAC(ISPEC `psz:int32` VAL_BOUND) THEN
         REWRITE_TAC[DIMINDEX_32] THEN
         UNDISCH_TAC `LENGTH(pt:byte list) <= val(psz:int32)` THEN ARITH_TAC;
         ALL_TAC] THEN
       ASM_CASES_TAC `16401 < LENGTH(pt:byte list)` THEN
       S2N_RFR_SIM S2N_RFR_PRT
        [`word_add (conn:int64) (word 1712)`; `rt:int64`; `pd:int64`;
         `psz:int32`; `word(LENGTH(pt:byte list)):int32`; `pt:byte list`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
         `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
       REPEAT S2N_RFR_COND_TAC)]);;

(* The test of the content type after s2n_record_parse, if the run stopped *)

let S2N_RFR_TTEST_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcth = snd(find (fun (_,th) -> is_eq(concl th) &&
                         lhand(concl th) = pct) asl) in
    if is_cond(rand(concl pcth)) &&
       can (find_term ((=) `word 23:int32`)) (rand(concl pcth))
    then ASM_CASES_TAC `t:byte = word 23` THEN
         S2N_PC_TAC[S2N_RFR_BYTE_EQ_23] THEN S2N_RFR_TAIL_RUN_TAC
    else ALL_TAC);;

(* The witnesses of tls_unpad 0 (REVERSE pt) from the assumption *)

let S2N_RFR_UNPAD_EXISTS_TAC =
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    match l with
      Comb(Comb(Const("tls_unpad",_),_),_) when is_comb r &&
        fst(dest_const(rator r)) = "SOME" ->
        let c,tn = dest_pair(rand r) in
        let ty,np = dest_pair tn in
        MAP_EVERY EXISTS_TAC [c; ty; np]
    | _ -> failwith "S2N_RFR_UNPAD_EXISTS_TAC");;

let S2N_RFR_TAIL_FINAL_TAC =
  ABBREV_TAC `pszn = val(psz:int32)` THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY((S2N_RFR_UNPAD_EXISTS_TAC ORELSE
       (DISJ2_TAC THEN S2N_RFR_UNPAD_EXISTS_TAC)) THEN ASM_REWRITE_TAC[]) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_RFR_TAIL = prove
 (S2N_RFR_TAIL_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rt:int64`; `ssl2:int64`; `t:byte`;
    `apv:byte`; `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`;
    `mn:int32`; `hs12:num`; `pd:int64`; `psz:int32`; `pt:byte list`;
    `sa:int64`; `sl:num`; `pc:num`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `x29v:int64`; `x30v:int64`; `x19v:int64`; `x20v:int64`;
    `x21v:int64`; `x22v:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mm,rest = CONJ_PAIR rest in
    let ms,rest = CONJ_PAIR rest in
    let rp,rest = CONJ_PAIR rest in
    let bl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN
    ASSUME_TAC contract THEN ASSUME_TAC mm THEN ASSUME_TAC ms THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "rp"
     (REWRITE_RULE[s2n_read_full_record_record_parse_contract_gcc13_O2] rp)
    THEN
    LABEL_TAC "bl"
     (REWRITE_RULE[s2n_read_full_record_blinding_contract_gcc13_O2] bl) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(word_add conn (word 1712):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1712 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 96)) (word 88):int64 = word 0) /\
    ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 96)) (word 88):int64 =
                           word_sub x (word 8)`] THEN
    REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `4192 <= val(stackpointer:int64)` THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `trial <=>
    (eds:int32) = word 4 /\ (t:byte) = word TLS_APPLICATION_DATA /\
    (mode:int32) = word S2N_SERVER /\
    ~(s2n_conn_message_type_gcc13_O2 (sm:int32) (hs12:num)
       (val(htype:int32)) (val(mn:int32)) = APPLICATION_DATA)` THEN
  ASM_CASES_TAC `trial:bool` THEN ASM_CASES_TAC `apv:byte = word 34` THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFR_TAIL_RUN_TAC THEN
  TRY(S2N_PC_TAC[S2N_RFR_BYTE_EQ_34] THEN S2N_RFR_TAIL_RUN_TAC) THEN
  S2N_RFR_TTEST_TAC THEN
  S2N_RFR_TAIL_FINAL_TAC);;


(* ------------------------------------------------------------------------- *)
(* The fragment (at 513788, after the store of the record type, with the     *)
(* length len of the fragment in X2 and at stackpointer - 18): as in has no  *)
(* bytes left to read, s2n_stuffer_rewind_read(buffer_in, 0),                *)
(* s2n_recv_buffer_in(conn, len) (with m bytes received) and                 *)
(* s2n_recv_in_init(conn, min(bytes in buffer_in, len), len) make in the     *)
(* view of the fragment at the read cursor brc of buffer_in; then the tail   *)
(* if they are all there. ubb is the list of the unread bytes of buffer_in.  *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_BODY_STMT =
 `!conn rt ssl2 cfl t len bdata bsize brc bwc bhwm ubb ic ifl recvf ctx wb
   rcl apv eds mode sm htype mn hs12 pt sa sl st pc stackpointer tga errf
   eloc mmf msf tlsb ea el ev io iol inp intr x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4192 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     s2n_read_full_record_record_parse_contract_gcc13_O2
      (word(pc + s2n_record_parse)) 4096 pc tga mmf msf tlsb ea el ev conn
      sa sl pt /\
     s2n_read_full_record_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) 4096 pc tga mmf msf
      tlsb ea el ev conn sa sl /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     val brc + val(len:int16) <= val bsize /\ ~bit 0 ifl /\
     (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
      mode = word S2N_SERVER
      ==> val htype < 256 /\ val mn < 32) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; sa,sl; io,iol; eloc,4;
       rt,1; ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; sa,sl; io,iol; eloc,4;
       rt,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el]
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
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = x30v /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = x30v /\
               read X19 s = x19v /\ read X20 s = x20v /\
               read X21 s = x21v /\ read X22 s = x22v /\
               ?m. m <= LENGTH(inp st) /\
                   inp(read (memory :> bytes(io,iol)) s) =
                   SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                   (if (val bwc - val brc) + m < val len then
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
                      (read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = word 1 \/
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = rcl)
                    else
                      (~bit 21 cfl /\ ~(m = 0)
                       ==> (val bwc - val brc) + m = val len) /\
                      (read X0 s = word 0xffffffff /\
                       (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                        mode = word S2N_SERVER /\
                        ~(s2n_conn_message_type_gcc13_O2 sm hs12
                           (val htype) (val mn) = APPLICATION_DATA)
                        ==> read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) \/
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
                             ?c ty np.
                               tls_unpad 0 (REVERSE pt) = SOME(c,ty,np) /\
                               (if 2 EXP 14 < LENGTH c then
                                  read X0 s = word 0xffffffff /\
                                  read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                                  word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                                else
                                  read X0 s = word 0 /\
                                  read (memory :> bytes8 rt) s = ty /\
                                  read (memory :> bytes32(word_add conn
                                    (word s2n_connection__in__read_cursor)))
                                       s = word 0 /\
                                  read (memory :> bytes32(word_add conn
                                    (word s2n_connection__in__write_cursor)))
                                       s = word(LENGTH c) /\
                                  read (memory :> bytelist(word_add bdata
                                         (word(val brc)),LENGTH c)) s = c))
                        else
                          read X0 s = word 0 /\
                          read (memory :> bytes8 rt) s = t))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4192),4192);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(sa,sl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)])`;;

(* The tail at 513888, with in the view of the fragment *)

let S2N_RFR_VIEW_FACTS_TAC =
  SUBGOAL_THEN
   `~(word_add bdata (word(val(brc:int32))):int64 = word 0) /\
    val(word_add bdata (word(val(brc:int32))):int64) + val(len:int16) <=
    2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`bdata:int64`; `brc:int32`; `bsize:int32`]
                 S2N_RFR_NONNULL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (x,k) ->
    MP_TAC(SPECL [`bdata:int64`; `val(bsize:int32)`; `val(brc:int32)`;
                  `val(len:int16)`; x; k] S2N_RFR_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word 4192):int64`,`4192`;
    `tlsb:int64`,`36`; `conn:int64`,`4280`; `sa:int64`,`sl:num`;
    `rt:int64`,`1`; `word pc:int64`,`846976`;
    `word(pc + 1016080):int64`,`205832`; `ea:int64`,`el:num`];;

let S2N_RFR_TAIL_TAC k =
  S2N_RFR_VIEW_FACTS_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `rt:int64`; `ssl2:int64`; `t:byte`;
    `apv:byte`; `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`;
    `mn:int32`; `hs12:num`; `word_add bdata (word(val(brc:int32))):int64`;
    `word_zx(len:int16):int32`; `pt:byte list`; `sa:int64`; `sl:num`;
    `pc:num`; `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `x29v:int64`;
    `x30v:int64`; `x19v:int64`; `x20v:int64`; `x21v:int64`; `x22v:int64`]
   S2N_RFR_TAIL) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC ("s"^string_of_int k);;

(* The argument w (W1) of s2n_recv_in_init: the bytes written into in *)

let S2N_RFR_W1_TAC w k =
  SUBGOAL_THEN (S2N_RFR_AT (mk_eq(`read W1 s:int32`,w)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFR_ZX_CONV THEN
    REWRITE_TAC[ASSUME `val(word_zx(len:int16):int32) = val len`] THEN
    FIRST [MATCH_MP_TAC S2N_RFR_CSEL_LE; MATCH_MP_TAC S2N_RFR_CSEL_LT] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC];;

(* After a receive of m bytes: the value of the new write cursor *)

let S2N_RFR_RECV_FACTS_TAC =
  SUBGOAL_THEN `val(word(val(bwc:int32) + m):int32) = val bwc + m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFR_VAL_WORD32 THEN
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

let S2N_RFR_PART_FACTS_TAC =
  SUBGOAL_THEN
   `~(val(len:int16) < (val(bwc:int32) + m) - val(brc:int32)) /\
    ~(val(bsize:int32) - (val bwc + m) <
      val len - ((val bwc + m) - val brc)) /\
    ~(val bwc + m < val brc + ((val bwc + m) - val brc))`
  STRIP_ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC];;

let S2N_RFR_BODY_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let has tm (asl,_) = exists (fun (_,th) -> concl th = tm) asl in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_rewind_read",
    (fun k ->
       S2N_RFR_WREG_TAC (S2N_RFR_AT `read W1 s = word 0:int32` (k-1)) THEN
       S2N_RFR_SIM S2N_RFR_REWIND0
        [`word_add conn (word 1672):int64`; `brc:int32`; `pc:num`;
         `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] k);
    layout "s2n_recv_buffer_in",
    (fun k ->
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
         lhand(concl th) = S2N_RFR_AT `read X1 s` (k-1))) THEN
       REWRITE_TAC[S2N_RFR_ZX16_64] THEN DISCH_TAC THEN
       S2N_RFR_SIM S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`conn:int64`; `word_zx(len:int16):int64`; `bdata:int64`;
         `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`;
         `read (memory :> bytes8(word_add conn (word 1708))) s`;
         `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
         `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
         `intr:num->num`] k THEN
       TRY(S2N_RFR_RECV_FACTS_TAC THEN S2N_RFR_COND_TAC));
    layout "s2n_recv_in_init",
    (fun k -> W(fun g ->
       let ok = not(has `~(val(brc:int32) + val(len:int16) <=
                           val(bwc:int32) + m)` g) in
       let w = if ok then `word_zx(len:int16):int32`
               else `word_sub (word(val(bwc:int32) + m)) brc:int32` in
       S2N_RFR_W1_TAC w k THEN
       S2N_RFR_WREG_TAC
        (S2N_RFR_AT `read W2 s = word_zx(len:int16):int32` (k-1)) THEN
       (if ok then
          TRY(SUBGOAL_THEN
               `~(val(bwc:int32) + m < val(brc:int32) + val(len:int16))`
              ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC]) THEN
          S2N_RFR_SIM S2N_RFR_RII_ALL
           [`conn:int64`; `word_zx(len:int16):int32`; `bdata:int64`;
            `bsize:int32`; `brc:int32`;
            `read (memory :> bytes32(word_add conn (word 1700))) s`;
            `read (memory :> bytes8(word_add conn (word 1708))) s`;
            `ifl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
            `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k
        else
          S2N_RFR_PART_FACTS_TAC THEN
          S2N_RFR_SIM S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
           [`conn:int64`; w; `word_zx(len:int16):int32`; `bdata:int64`;
            `bsize:int32`; `brc:int32`;
            `read (memory :> bytes32(word_add conn (word 1700))) s`;
            `read (memory :> bytes8(word_add conn (word 1708))) s`;
            `ifl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
            `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)));
    513888, S2N_RFR_TAIL_TAC]);;

let S2N_RFR_BODY_ABBREV_TAC =
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bwcn = val(bwc:int32)`;;

let S2N_RFR_BODY_START_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RFR_BODY_RUN_TAC THEN
  S2N_PC_TAC[WORD_SUB_0; INT_SUB_RZERO; COND_ID;
             TAUT `(if ~p then p else F) <=> F`] THEN
  S2N_RFR_BODY_RUN_TAC;;

(* The end of a receive path of the fragment: complete or not *)

let S2N_RFR_BODY_RECV_END_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `~(brcn + lenn <= bwcn + m)`) asl
    then
      SUBGOAL_THEN `bwcn - brcn + m < lenn` (fun th -> REWRITE_TAC[th])
      THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC WORD_RULE THEN NO_TAC) THENL
       [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        ASM_REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(bwcn - brcn + m) MOD 2 EXP 32 = bwcn - brcn + m`
        SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN S2N_VAL_ARITH_TAC; S2N_VAL_ARITH_TAC];
        MATCH_MP_TAC S2N_RFR_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        SUBGOAL_THEN `brcn + bwcn - brcn = bwcn` SUBST1_TAC THENL
         [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]]]
    else
      SUBGOAL_THEN `~(bwcn - brcn + m < lenn)` (fun th -> REWRITE_TAC[th])
      THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~bit 21 (cfl:int32)`)) THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC);;

let S2N_RFR_BODY = prove
 (S2N_RFR_BODY_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rt:int64`; `ssl2:int64`; `cfl:int32`;
    `t:byte`; `len:int16`; `bdata:int64`; `bsize:int32`; `brc:int32`;
    `bwc:int32`; `bhwm:int32`; `ubb:byte list`; `ic:int32`; `ifl:byte`;
    `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`; `apv:byte`;
    `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `pt:byte list`; `sa:int64`; `sl:num`; `st:num`; `pc:num`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `inp:num->byte list`; `intr:num->num`;
    `x29v:int64`; `x30v:int64`; `x19v:int64`; `x20v:int64`; `x21v:int64`;
    `x22v:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN
   `val(word_zx(len:int16):int64) = val len /\
    val(word_zx(len:int16):int32) = val len /\
    val(len:int16) < 2 EXP 32 /\
    val(bdata:int64) + val(bsize:int32) <= 2 EXP 64 /\
    val(bwc:int32) <= val bsize /\
    ~(val(bsize:int32) < val(brc:int32) + val len) /\
    ~(word_add conn (word 1672):int64 = word 0) /\
    ~(word_add (word_sub stackpointer (word 96)) (word 88):int64 = word 0) /\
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
      REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 96)) (word 88):int64 =
                             word_sub x (word 8)`] THEN
      REWRITE_TAC[WORD_SUB_EQ_0] THEN DISCH_TAC THEN
      UNDISCH_TAC `4192 <= val(stackpointer:int64)` THEN
      ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[VAL_EQ_0]];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(len:int16) <= val(bwc:int32) - val(brc:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The fragment is in buffer_in *)
    SUBGOAL_THEN `val(word_sub bwc brc:int32) = val bwc - val brc /\
                  ~(val(bwc:int32) < val(brc:int32) + val(len:int16))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    S2N_RFR_BODY_START_TAC THEN S2N_RFR_BODY_ABBREV_TAC THEN
    S2N_FINAL_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[LE_0; SUB_0; SUB_LIST_LENGTH; ADD_CLAUSES; GSYM NOT_LE];
    (* A receive *)
    S2N_RFR_BODY_START_TAC THEN S2N_RFR_BODY_ABBREV_TAC THEN
    S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    EXISTS_TAC `m:num` THEN S2N_RFR_BODY_RECV_END_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The header (at 513704, with the 5 bytes CONS t (APPEND (tls_u16 v)        *)
(* (tls_u16 len)) of the header in header_in): the test of bit 7 of the      *)
(* first byte (SSL 2.0, excluded), s2n_record_header_parse(conn, h) with the *)
(* guard of the error blinding (at stackpointer - 8) holding conn; if it     *)
(* fails, the error blinding by its contract and the result -1; otherwise    *)
(* the guard is cleared, the error blinding does nothing (S2N_RFR_BLIND0), t *)
(* is stored at rt, and then the fragment.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_HDR_STMT =
 `!conn rt ssl2 cfl t v len est apv idata isize bdata bsize brc bwc bhwm
   ubb ic ifl recvf ctx wb rcl eds mode sm htype mn hs12 pt sa sl st pc
   stackpointer tga errf eloc mmf msf tlsb ea el ev io iol inp intr
   x29v x30v x19v x20v x21v x22v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4192 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     s2n_read_full_record_record_parse_contract_gcc13_O2
      (word(pc + s2n_record_parse)) 4096 pc tga mmf msf tlsb ea el ev conn
      sa sl pt /\
     s2n_read_full_record_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) 4096 pc tga mmf msf
      tlsb ea el ev conn sa sl /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     val brc + val(len:int16) <= val bsize /\ ~bit 0 ifl /\ ~bit 7 t /\
     (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
      mode = word S2N_SERVER
      ==> val htype < 256 /\ val mn < 32) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; sa,sl; io,iol; eloc,4;
       rt,1; ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; sa,sl; io,iol; eloc,4;
       rt,1]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALL (nonoverlapping (idata,val isize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; word_sub stackpointer (word 4192),4192; io,iol; rt,1]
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
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = x30v /\ read SP s = stackpointer /\
               read X29 s = x29v /\ read X30 s = x30v /\
               read X19 s = x19v /\ read X20 s = x20v /\
               read X21 s = x21v /\ read X22 s = x22v /\
               (if ~(est = word 0) /\ ~(20 <= val t /\ val t <= 23) \/
                   ~(est = word 0) /\
                   ~(s2n_record_version_gcc13_O2 v =
                     (if val apv <= 33 then apv else word 33))
                then read X0 s = word 0xffffffff /\
                     read (memory :> bytes(io,iol)) s = st
                else
               ?m. m <= LENGTH(inp st) /\
                   inp(read (memory :> bytes(io,iol)) s) =
                   SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                   (if (val bwc - val brc) + m < val len then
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
                      (read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = word 1 \/
                       read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = rcl)
                    else
                      (~bit 21 cfl /\ ~(m = 0)
                       ==> (val bwc - val brc) + m = val len) /\
                      (read X0 s = word 0xffffffff /\
                       (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                        mode = word S2N_SERVER /\
                        ~(s2n_conn_message_type_gcc13_O2 sm hs12
                           (val htype) (val mn) = APPLICATION_DATA)
                        ==> read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                            word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) \/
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
                             ?c ty np.
                               tls_unpad 0 (REVERSE pt) = SOME(c,ty,np) /\
                               (if 2 EXP 14 < LENGTH c then
                                  read X0 s = word 0xffffffff /\
                                  read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                                  word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                                else
                                  read X0 s = word 0 /\
                                  read (memory :> bytes8 rt) s = ty /\
                                  read (memory :> bytes32(word_add conn
                                    (word s2n_connection__in__read_cursor)))
                                       s = word 0 /\
                                  read (memory :> bytes32(word_add conn
                                    (word s2n_connection__in__write_cursor)))
                                       s = word(LENGTH c) /\
                                  read (memory :> bytelist(word_add bdata
                                         (word(val brc)),LENGTH c)) s = c))
                        else
                          read X0 s = word 0 /\
                          read (memory :> bytes8 rt) s = t)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4192),4192);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(bdata,val bsize);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(sa,sl);
                      memory :> bytes(io,iol);
                      memory :> bytes(eloc,4);
                      memory :> bytes(rt,1)])`;;

(* The fragment at 513788, after normalising the zero extensions *)

let S2N_RFR_BODY_APPLY_TAC k =
  let lhs = map (fun t -> S2N_RFR_AT t (k-1))
   [`read X2 s`; `read (memory :> bytes8 rt) s`;
    `read (memory :> bytes16(word_add (word_sub (stackpointer:int64)
       (word 96)) (word 78))) s`] in
  RULE_ASSUM_TAC(fun th ->
    if is_eq(concl th) && mem (lhand(concl th)) lhs
    then CONV_RULE(RAND_CONV S2N_RFR_ZX_CONV) th else th) THEN
  MP_TAC(SPECL [`conn:int64`; `rt:int64`; `ssl2:int64`; `cfl:int32`;
    `t:byte`; `len:int16`; `bdata:int64`; `bsize:int32`; `brc:int32`;
    `bwc:int32`; `bhwm:int32`; `ubb:byte list`; `ic:int32`; `ifl:byte`;
    `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`; `apv:byte`;
    `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `pt:byte list`; `sa:int64`; `sl:num`; `st:num`; `pc:num`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `inp:num->byte list`; `intr:num->num`;
    `x29v:int64`; `x30v:int64`; `x19v:int64`; `x20v:int64`; `x21v:int64`;
    `x22v:int64`] S2N_RFR_BODY) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC ("s"^string_of_int k);;

let S2N_RFR_HDR_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_record_header_parse",
    (fun k ->
       S2N_RFR_SIM S2N_RFR_RHP
        [`conn:int64`;
         `word_add (word_sub (stackpointer:int64) (word 96)) (word 80)`;
         `t:byte`; `v:int16`; `len:int16`; `est:byte`; `apv:byte`;
         `read (memory :> bytes8(word_add conn (word 3586))) s`;
         `read (memory :> bytes8(word_add conn (word 3585))) s`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
         `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_connection_apply_error_blinding", S2N_RFR_BLIND_TAC;
    513788, S2N_RFR_BODY_APPLY_TAC]);;

let S2N_RFR_HDR = prove
 (S2N_RFR_HDR_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rt:int64`; `ssl2:int64`; `cfl:int32`;
    `t:byte`; `v:int16`; `len:int16`; `est:byte`; `apv:byte`;
    `idata:int64`; `isize:int32`; `bdata:int64`; `bsize:int32`;
    `brc:int32`; `bwc:int32`; `bhwm:int32`; `ubb:byte list`; `ic:int32`;
    `ifl:byte`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
    `eds:int32`; `mode:int32`; `sm:int32`; `htype:int32`; `mn:int32`;
    `hs12:num`; `pt:byte list`; `sa:int64`; `sl:num`; `st:num`; `pc:num`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `inp:num->byte list`; `intr:num->num`;
    `x29v:int64`; `x30v:int64`; `x19v:int64`; `x20v:int64`; `x21v:int64`;
    `x22v:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mm,rest = CONJ_PAIR rest in
    let ms,rest = CONJ_PAIR rest in
    let rc,rest = CONJ_PAIR rest in
    let rp,rest = CONJ_PAIR rest in
    let bl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spb THEN ASSUME_TAC contract THEN ASSUME_TAC errc THEN
    ASSUME_TAC mm THEN ASSUME_TAC ms THEN ASSUME_TAC rc THEN
    ASSUME_TAC rp THEN ASSUME_TAC bl THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "bl"
     (REWRITE_RULE[s2n_read_full_record_blinding_contract_gcc13_O2] bl) THEN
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
  SUBGOAL_THEN
   `val(word_sub stackpointer (word 16):int64) = val stackpointer - 16 /\
    val(word_sub stackpointer (word 8):int64) = val stackpointer - 8`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `16 <= val(stackpointer:int64) /\ 8 <= val stackpointer`
     (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `4192 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(word_add (word_sub stackpointer (word 96)) (word 80):int64 = word 0) /\
    val(word_add (word_sub stackpointer (word 96)) (word 80):int64) + 6 <=
    2 EXP 64 /\
    ~(word_add (word_sub stackpointer (word 96)) (word 88):int64 = word 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[WORD_RULE `word_add (word_sub x (word 96)) (word 88):int64 =
                           word_sub x (word 8)`;
                WORD_RULE `word_add (word_sub x (word 96)) (word 80):int64 =
                           word_sub x (word 16)`] THEN
    ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
    MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    UNDISCH_TAC `4192 <= val(stackpointer:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <= 23)` THEN
  ASM_CASES_TAC `~(est:byte = word 0) /\
                 ~(s2n_record_version_gcc13_O2 v =
                   (if val(apv:byte) <= 33 then apv else word 33))` THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_RFR_BYTELIST5_HD o check (fun th ->
    is_eq(concl th) && lhand(concl th) =
    `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
  S2N_RFR_HDR_RUN_TAC THEN S2N_PC_TAC[S2N_RFR_SX_BIT] THEN
  S2N_RFR_HDR_RUN_TAC THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY(EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]));;


(* ------------------------------------------------------------------------- *)
(* Tactics for the entry: the callee-saved registers, the run with           *)
(* s2n_stuffer_reread, the header (S2N_RFR_HDR at 513704, split on the       *)
(* failure of the parse of the header) for the arguments of the state of     *)
(* buffer_in and the input after the header bytes are in header_in, and the  *)
(* paths with hwc = 5 (the header in header_in).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_MAIN_PRESERVE_TAC =
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23`;;

let S2N_RFR_REREAD_TAC k =
  S2N_RFR_SIM S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word_add conn (word 1632):int64`; `pc:num`; `read X30 s`;
    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] k;;

let S2N_RFR_MAIN_RUN_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_reread", S2N_RFR_REREAD_TAC]);;

let S2N_RFR_HDR_APPLY_TAC (brc2,bwc2,bhwm2,ubb2,st2,wb2) k =
  let pfail = `~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <= 23) \/
               ~(est:byte = word 0) /\
               ~(s2n_record_version_gcc13_O2 (v:int16) =
                 (if val(apv:byte) <= 33 then apv else word 33))` in
  ASM_CASES_TAC pfail THEN
  MP_TAC(SPECL [`conn:int64`; `rt:int64`; `ssl2:int64`; `cfl:int32`;
    `t:byte`; `v:int16`; `len:int16`; `est:byte`; `apv:byte`;
    `idata:int64`; `isize:int32`; `bdata:int64`; `bsize:int32`;
    brc2; bwc2; bhwm2; ubb2; `ic:int32`; `ifl:byte`; `recvf:int64`;
    `ctx:int64`; wb2; `rcl:int32`; `eds:int32`; `mode:int32`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `pt:byte list`; `sa:int64`;
    `sl:num`; st2; `pc:num`; `stackpointer:int64`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`; `x29_init:int64`;
    `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
    `x21_init:int64`; `x22_init:int64`] S2N_RFR_HDR) THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC ("s"^string_of_int k);;

let S2N_RFR_MAIN_RUN_HDR_TAC args =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_reread", S2N_RFR_REREAD_TAC;
    513704, S2N_RFR_HDR_APPLY_TAC args]);;

let S2N_RFR_HWC5_TAC =
  SUBGOAL_THEN `hwc:int32 = word 5` SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RFR_VAL5]) THEN
  REWRITE_TAC[S2N_RFR_VAL5] THEN
  SUBGOAL_THEN `val(brc:int32) + val(len:int16) <= val(bsize:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(val(brc:int32) + 5) - 5 + val(len:int16) <= val(bsize:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_RFR_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFR_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = 5` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      `read (memory :> bytelist(word_add conn (word 1624),5)) s0`)) THEN
    REWRITE_TAC[S2N_RFR_LENGTH_BYTELIST]; ALL_TAC] THEN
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
  S2N_RFR_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFR_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFR_MAIN_RUN_HDR_TAC
   (`brc:int32`, `bwc:int32`, `bhwm:int32`, `ub:byte list`, `st:num`,
    `wb:int64`);;

(* The ends of the paths with hwc = 5: the parse of the header fails, or *)
(* the outcome of the fragment with m bytes received                     *)

let S2N_RFR_HWC5_END_TAC =
  S2N_FINAL_TAC THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `read X0 s24 = word 4294967295`) asl
       && not(exists (fun (_,th) -> is_cond(concl th)) asl)
    then EXISTS_TAC `0` THEN
         REWRITE_TAC[LE_0; SUB_0; SUB_LIST_LENGTH; ADD_CLAUSES;
                     ARITH_RULE `~(5 + x < 5)`]
    else EXISTS_TAC `m:num` THEN
         REWRITE_TAC[S2N_RFR_CONS5_SUB_LIST] THEN
         REWRITE_TAC[ARITH_RULE `~(5 + x < 5)`; LT_ADD_LCANCEL;
                     EQ_ADD_LCANCEL; ADD_SUB; ADD_SUB2] THEN
         FIRST_ASSUM(fun th ->
           if concl th =
              `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
           then REWRITE_TAC[REWRITE_RULE[th]
                  (ISPEC `ub:byte list` S2N_RFR_SUB_LIST_APPEND_0)]
           else failwith "") THEN
         ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the paths with hwc < 5: the facts about the number 5 - hwc of *)
(* header bytes to get, the run up to the call of s2n_recv_buffer_in(conn, 5 *)
(* - hwc) (S2N_RFR_HRECV_TAC, split on its outcome), s2n_stuffer_copy of kk  *)
(* bytes from buffer_in to header_in (S2N_RFR_HCOPY_TAC) and the facts for   *)
(* S2N_RFR_HDR after the copy (S2N_RFR_PREHDR_TAC).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_HWCLT5_FACTS_TAC =
  SUBGOAL_THEN
   `val(hwc:int32) < 5 /\ val(word_sub (word 5) hwc:int32) = 5 - val hwc /\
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
                S2N_RFR_VAL5] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(hwc:int32) < 5` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LT_IMP_LE; MOD_LT;
                 ARITH_RULE `x < 5 ==> 5 - x < 18446744073709551616`] THEN
    ASM_ARITH_TAC;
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
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
      MATCH_MP_TAC(INT_ARITH `x < y /\ &0 <= z ==> ~(x - y:int = z)`) THEN
      REWRITE_TAC[INT_OF_NUM_LT; INT_POS] THEN ASM_ARITH_TAC];
    ALL_TAC];;

let S2N_RFR_HWCLT5_START_TAC =
  S2N_RFR_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `LENGTH(ub:byte list) = val(bwc:int32) - val(brc:int32)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                 val(bwc:int32) - val brc)) s0`)) THEN
    REWRITE_TAC[S2N_RFR_LENGTH_BYTELIST]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(hb:byte list) = val(hwc:int32)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
       `read (memory :> bytelist(word_add conn (word 1624),
                                 val(hwc:int32))) s0`)) THEN
    REWRITE_TAC[S2N_RFR_LENGTH_BYTELIST]; ALL_TAC] THEN
  S2N_RFR_MAIN_RUN_TAC THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
  S2N_RFR_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_RFR_MAIN_RUN_TAC THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0];;

let S2N_RFR_HRECV_TAC k =
  SUBGOAL_THEN (S2N_RFR_AT `read X1 s = word(5 - val(hwc:int32)):int64`
                 (k-1)) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV S2N_RFR_ZX_CONV) THEN
    REWRITE_TAC[WORD_ADD_0; WORD_SUB_0] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 - val(hwc:int32) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = S2N_RFR_AT `read X1 s` (k-1) &&
    not(rand(concl th) = `word(5 - val(hwc:int32)):int64`))) THEN
  S2N_RFR_SIM S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`conn:int64`; `word(5 - val(hwc:int32)):int64`; `bdata:int64`;
    `bsize:int32`; `brc:int32`; `bwc:int32`; `bhwm:int32`;
    `read (memory :> bytes8(word_add conn (word 1708))) s`;
    `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
    `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `intr:num->num`] k THEN
  TRY(S2N_RFR_RECV_FACTS_TAC THEN S2N_RFR_COND_TAC);;

(* The copy of kk header bytes (kv = val kk) from buffer_in, whose write    *)
(* cursor has the value fwcv: bf is the fact of the bytes at the read      *)
(* cursor (with x its right side), from a bytelist fact of nwit bytes there *)

let S2N_RFR_HCOPY_TAC (kk,kv,fwcv,bf,nwit,x) k =
  SUBGOAL_THEN (S2N_RFR_AT (mk_eq(`read W2 s:int32`,kk)) (k-1)) ASSUME_TAC
  THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC S2N_RFR_ZX_CONV THEN
    FIRST [MATCH_MP_TAC S2N_RFR_CSEL32_LE; MATCH_MP_TAC S2N_RFR_CSEL32_LT]
    THEN ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (S2N_RFR_AT bf (k-1)) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFR_BYTES_OF_LIST THEN EXISTS_TAC nwit THEN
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
                  kv; x; k] S2N_RFR_NONOVERLAPPING_SUB) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE
        (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
        S2N_VAL_ARITH_TAC];
      STRIP_TAC])
   [`word_sub stackpointer (word 4192):int64`,`4192`;
    `tlsb:int64`,`36`; `conn:int64`,`4280`] THEN
  S2N_RFR_SIM S2N_RFR_COPY
   [`conn:int64`; `word_add conn (word 1672):int64`; kk; `bdata:int64`;
    `brc:int32`; `read (memory :> bytes32(word_add conn (word 1700))) s`;
    x; `hwc:int32`;
    `read (memory :> bytes32(word_add conn (word 1664))) s`;
    `read (memory :> bytes8(word_add conn (word 1668))) s`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* Before S2N_RFR_HDR after the copy (state k): the 5 header bytes, the     *)
(* cursors of header_in and buffer_in, and the bytes of buffer_in after its *)
(* new read cursor, for the stream x of buffer_in from brc (nx bytes: ub or *)
(* APPEND ub (SUB_LIST(0,m) (inp st)), m received) and its write cursor wcv *)

let S2N_RFR_PREHDR_TAC (m,x,nx,wcv) k =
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
                   l; s] S2N_RFR_LIST_OF_BYTES) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (at `read (memory :> bytelist(word_add conn (word 1624),5)) s =
                    CONS t (APPEND (tls_u16 v) (tls_u16 len))`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word 1624):int64`; `val(hwc:int32)`;
                   `5 - val(hwc:int32)`; `hb:byte list`; l; s]
                  S2N_RFR_BYTELIST_APPEND) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(hwc:int32) + 5 - val hwc = 5` SUBST1_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   m; `val(hwc:int32)`; `5 - val(hwc:int32)`; `t:byte`;
                   `v:int16`; `len:int16`] S2N_RFR_HEADER_LEMMA) THEN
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
     [MATCH_MP_TAC S2N_RFR_VAL_WORD32 THEN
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
                   x; s] S2N_RFR_BYTELIST_SPLIT) THEN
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

let S2N_RFR_RECVBYTES_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let at t = vsubst [s,`s:armstate`] t in
  SUBGOAL_THEN
   (at `read (memory :> bytelist(word_add bdata (word(val(brc:int32))),
                                 (val(bwc:int32) - val brc) + m)) s =
        APPEND ub (SUB_LIST(0,m) (inp(st:num)))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RFR_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    SUBGOAL_THEN `val(brc:int32) + val(bwc:int32) - val brc = val bwc`
    SUBST1_TAC THENL [S2N_VAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths with hwc < 5. With enough bytes in buffer_in for the header     *)
(* (S2N_RFR_ENOUGH_TAC) nothing is received for it; otherwise                *)
(* s2n_recv_buffer_in receives m bytes (S2N_RFR_RECV_OK_TAC if they complete *)
(* the header, S2N_RFR_RECV_FAIL_TAC otherwise, for its two outcomes of      *)
(* read_closed). The ends abbreviate the values of hwc, len and the cursors  *)
(* of buffer_in (for the frame), and give the m of the statement: the bytes  *)
(* received for the header, plus those m' received for the fragment.         *)
(* ------------------------------------------------------------------------- *)

let S2N_RFR_MAIN_ABBREV_TAC =
  ABBREV_TAC `hwcn = val(hwc:int32)` THEN
  ABBREV_TAC `lenn = val(len:int16)` THEN
  ABBREV_TAC `bszn = val(bsize:int32)` THEN
  ABBREV_TAC `brcn = val(brc:int32)` THEN
  ABBREV_TAC `bwcn = val(bwc:int32)`;;

let S2N_RFR_ENOUGH_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  ARM_STEPS_TAC ex (24--29) THEN S2N_RFR_HRECV_TAC 30 THEN
  ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFR_HCOPY_TAC
   (`word_sub (word 5) hwc:int32`, `5 - val(hwc:int32)`, `val(bwc:int32)`,
    `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                           5 - val(hwc:int32))) s =
     num_of_bytelist(SUB_LIST(0,5 - val hwc) ub)`,
    `val(bwc:int32) - val(brc:int32)`,
    `num_of_bytelist(SUB_LIST(0,5 - val(hwc:int32)) ub)`) 40 THEN
  ARM_STEPS_TAC ex (41--43) THEN
  S2N_RFR_PREHDR_TAC
   (`0`, `ub:byte list`, `val(bwc:int32) - val(brc:int32)`,
    `val(bwc:int32)`) 43 THEN
  SUBGOAL_THEN `(val(brc:int32) + 5) - val(hwc:int32) <= val(bwc:int32)`
  ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_RFR_HDR_APPLY_TAC
   (`word((val(brc:int32) + 5) - val(hwc:int32)):int32`, `bwc:int32`,
    `bhwm:int32`,
    `SUB_LIST(5 - val(hwc:int32),
              val(bwc:int32) - val(brc:int32) - (5 - val hwc))
             (ub:byte list)`,
    `st:num`, `wb:int64`) 44 THENL
   [S2N_RFR_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN EXISTS_TAC `0` THEN
    SUBGOAL_THEN `~(hwcn + bwcn - brcn + 0 < 5)`
      (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LE_0; SUB_0; SUB_LIST_LENGTH];
    S2N_RFR_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN EXISTS_TAC `m:num` THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   `hwcn:num`; `bwcn - brcn:num`; `0`; `m:num`]
                  S2N_RFR_STREAM_LEMMA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0;
                SUB_LIST_LENGTH] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `~(hwcn + bwcn - brcn + m < 5) /\
      (hwcn + bwcn - brcn + m < 5 + lenn <=>
       bwcn - ((brcn + 5) - hwcn) + m < lenn) /\
      (hwcn + bwcn - brcn + m) - 5 = bwcn - ((brcn + 5) - hwcn) + m /\
      (hwcn + bwcn - brcn + m = 5 + lenn <=>
       bwcn - ((brcn + 5) - hwcn) + m = lenn)`
    (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]];;

(* The end of the paths after m bytes received for the header and m' for *)
(* the fragment                                                          *)

let S2N_RFR_RECV_HDR_END_TAC =
  REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
  MP_TAC(ISPECL [`inp(st:num):byte list`; `m:num`;
                 `LENGTH(inp(st:num):byte list) - m`; `m':num`;
                 `(LENGTH(inp(st:num):byte list) - m) - m'`]
                S2N_RFR_SUB_LIST_SUB_LIST) THEN
  ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(LENGTH(inp(st:num):byte list) - m) - m' = LENGTH(inp st) - (m + m')`
  SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    if not(is_conj w) then S2N_VAL_ARITH_TAC else
    CONJ_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~bit 21 (cfl:int32)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `m' = 0` THENL
     [UNDISCH_TAC `~((bwcn + m) - ((brcn + 5) - hwcn) + m' < lenn)` THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        is_conj(lhand(concl th)) &&
        lhand(lhand(concl th)) = `~bit 21 (cfl:int32)`)) THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC]);;

let S2N_RFR_RECV_OK_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFR_RECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFR_HCOPY_TAC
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
  S2N_RFR_PREHDR_TAC
   (`m:num`, x, `(val(bwc:int32) - val(brc:int32)) + m`,
    `val(bwc:int32) + m`) 43 THEN
  ABBREV_TAC `st2 = read (memory :> bytes(io,iol)) s43` THEN
  SUBGOAL_THEN
   `(val(brc:int32) + 5) - val(hwc:int32) <= val(bwc:int32) + m /\
    val(word(MAX (val(bhwm:int32)) (val(bwc:int32) + m)):int32) =
    MAX (val bhwm) (val bwc + m) /\
    val(bwc:int32) + m <= MAX (val(bhwm:int32)) (val bwc + m) /\
    MAX (val(bhwm:int32)) (val(bwc:int32) + m) <= val(bsize:int32)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC S2N_RFR_VAL_WORD32 THEN
        MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_32]) THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  S2N_RFR_HDR_APPLY_TAC
   (`word((val(brc:int32) + 5) - val(hwc:int32)):int32`,
    `word(val(bwc:int32) + m):int32`,
    `word(MAX (val(bhwm:int32)) (val(bwc:int32) + m)):int32`,
    vsubst [x,`x:byte list`]
     `SUB_LIST(5 - val(hwc:int32),
               (val(bwc:int32) - val(brc:int32) + m) - (5 - val hwc))
              (x:byte list)`,
    `st2:num`, `word_add wb (word m):int64`) 44 THENL
   [S2N_RFR_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN EXISTS_TAC `m:num` THEN
    SUBGOAL_THEN `~(hwcn + bwcn - brcn + m < 5)`
      (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    S2N_RFR_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN
    SUBGOAL_THEN
     `LENGTH(SUB_LIST(m,LENGTH(inp(st:num)) - m) (inp st):byte list) =
      LENGTH(inp st) - m`
    ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `LENGTH(SUB_LIST(m,LENGTH(inp(st:num)) - m) (inp st):byte list) =
      LENGTH(inp st) - m`]) THEN
    EXISTS_TAC `m + m':num` THEN
    MP_TAC(ISPECL [`hb:byte list`; `ub:byte list`; `inp(st:num):byte list`;
                   `hwcn:num`; `bwcn - brcn:num`; `m:num`; `m':num`]
                  S2N_RFR_STREAM_LEMMA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`inp(st:num):byte list`; `m:num`;
                   `LENGTH(inp(st:num):byte list) - m`; `m':num`;
                   `(LENGTH(inp(st:num):byte list) - m) - m'`]
                  S2N_RFR_SUB_LIST_SUB_LIST) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN
     `(LENGTH(inp(st:num):byte list) - m) - m' = LENGTH(inp st) - (m + m')`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
    THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(hwcn + bwcn - brcn + m + m' < 5) /\
      (hwcn + bwcn - brcn + m + m' < 5 + lenn <=>
       (bwcn + m) - ((brcn + 5) - hwcn) + m' < lenn) /\
      (hwcn + bwcn - brcn + m + m') - 5 =
      (bwcn + m) - ((brcn + 5) - hwcn) + m' /\
      bwcn + m + m' = (bwcn + m) + m'`
    (fun th -> REWRITE_TAC[th]) THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_CASES_TAC `(bwcn + m) - ((brcn + 5) - hwcn) + m' < lenn` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    S2N_RFR_RECV_HDR_END_TAC];;

let S2N_RFR_HFAIL_END_TAC =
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
     [MATCH_MP_TAC S2N_RFR_BYTELIST_APPEND THEN ASM_REWRITE_TAC[] THEN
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
      DISCH_THEN(MP_TAC o MATCH_MP S2N_RFR_LIST_OF_BYTES) THEN SIMP_TAC[];
      ALL_TAC]) THEN
  S2N_RFR_MAIN_ABBREV_TAC THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN EXISTS_TAC `m:num` THEN
  SUBGOAL_THEN `hwcn + bwcn - brcn + m < 5` (fun th -> REWRITE_TAC[th])
  THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hwcn + (bwcn + m) - brcn = hwcn + bwcn - brcn + m`
  ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         can (find_term ((=) `word 1624:int64`)) (lhand(concl th)) &&
         can (find_term ((=) `hb:byte list`)) (rand(concl th))
      then MP_TAC th else failwith "") THEN
    ASM_REWRITE_TAC[];
    CONV_TAC WORD_RULE];;

let S2N_RFR_RECV_FAIL_TAC =
  let ex = S2N_READ_FULL_RECORD_GCC13_O2_EXEC in
  let x = `APPEND (ub:byte list) (SUB_LIST(0,m) ((inp:num->byte list) st))`
  in
  S2N_RFR_RECVBYTES_TAC 30 THEN ARM_STEPS_TAC ex (31--39) THEN
  S2N_RFR_HCOPY_TAC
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
  S2N_RFR_MAIN_RUN_TAC THEN
  S2N_RFR_HFAIL_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rt:int64`; `ssl2:int64`; `cfl:int32`;
    `isv:int32`; `hwc:int32`; `hb:byte list`; `bdata:int64`; `bsize:int32`;
    `brc:int32`; `bwc:int32`; `bhwm:int32`; `ub:byte list`; `idata:int64`;
    `isize:int32`; `ic:int32`; `ifl:byte`; `recvf:int64`; `ctx:int64`;
    `wb:int64`; `rcl:int32`; `est:byte`; `apv:byte`; `eds:int32`;
    `mode:int32`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
    `t:byte`; `v:int16`; `len:int16`; `pt:byte list`; `sa:int64`;
    `sl:num`; `st:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `inp:num->byte list`; `intr:num->num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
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
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [(* in_status 1: no read *)
    S2N_RFR_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_RFR_MAIN_RUN_TAC THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN S2N_RFR_MAIN_RUN_TAC THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `val(hwc:int32) = 5` THENL
   [(* The header in header_in *)
    S2N_RFR_HWC5_TAC THEN S2N_RFR_HWC5_END_TAC;
    ALL_TAC] THEN
  S2N_RFR_HWCLT5_FACTS_TAC THEN S2N_RFR_HWCLT5_START_TAC THEN
  ASM_CASES_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)`
  THENL
   [S2N_RFR_ENOUGH_TAC;
    ARM_STEPS_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC (24--29) THEN
    S2N_RFR_HRECV_TAC 30 THENL
     [S2N_RFR_RECV_OK_TAC; S2N_RFR_RECV_FAIL_TAC; S2N_RFR_RECV_FAIL_TAC]]);;
