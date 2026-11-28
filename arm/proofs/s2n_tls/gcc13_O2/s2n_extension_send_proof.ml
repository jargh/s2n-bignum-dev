(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_send_spec.ml. The writing of the    *)
(* extension, from the reload of the IANA value at 0x4522c to the return, is *)
(* proved first as a lemma (S2N_EXTENSION_SEND_WRITE), since the code        *)
(* reaches it from four places: the two ways of computing the id (the table  *)
(* for IANA values below 60, whose id is symbolic, and the search loop,      *)
(* whose three entries of 60 or more give concrete ids), each with a test of *)
(* the request received for a response. The lemma calls                      *)
(* s2n_stuffer_write_uint16, s2n_stuffer_reserve_uint16, the send callback   *)
(* through its contracts (success or error, by whether the data fit) and     *)
(* s2n_stuffer_write_vector_size, and assembles the bytes of the extension;  *)
(* for a request it sets the bit of the id in the bitmap of the requests     *)
(* sent, by a case split on the byte of the bitmap (id DIV 8), whose 3       *)
(* bytes it rebuilds afterwards. The main proof does the tests of the        *)
(* pointers, the computation of the id, the tests of the request received    *)
(* (the bit of a symbolic id in the bitmap) and of the minimum version, the  *)
(* call of the should_send callback, and the write of a NULL out; its frame  *)
(* is conditional, so the preservation of the callee-saved registers is      *)
(* proved by cases of its conditions. The lemma has two cases for the        *)
(* location of the stuffer: outside the connection, or its stuffer           *)
(* handshake.io, whose write cursor and high water mark change with the      *)
(* writes of the type and the reservation: the bytes of the connection below *)
(* and above those fields are carried from the start and joined with them    *)
(* for the call of the send callback (S2N_EXTENSION_SEND_IO_JOIN).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about numbers, words and bytes: a sum of cursors, the reservation  *)
(* in the frame, the flags byte after the AND, the high water mark, the      *)
(* bytes of an extension from its parts.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_EXTENSION_SEND_RESERVATION_NONZERO = prove
 (`!sp:int64. 336 <= val sp
              ==> ~(word_add (word_sub sp (word 80)) (word 64) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word 80)) (word 64):int64 =
                word_sub sp (word 16)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `336 <= n ==> 16 <= n`] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_SEND_VAL_ADD = prove
 (`!(w:int32) k.
     val w + k < 2 EXP 32 ==> val(word_add w (word k)) = val w + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_SEND_VAL_MAX = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_SEND_FLAGS = prove
 (`!f:byte.
     word_zx (word_zx (word_zx (word_and
       (word_zx (word_zx (word_zx f:int32):int64):int32)
       (word 4294967291)):int64):int32):byte = word_and f (word 251)`,
  CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_SEND_EXTENSION_BYTES = prove
 (`!(a:int64) w0 w2 w4 n (t:int16) (d:byte list) s.
     w2 = w0 + 2 /\ w4 = w0 + 4 /\ n = LENGTH d /\
     read (memory :> bytelist(word_add a (word w0),2)) s = tls_u16 t /\
     read (memory :> bytelist(word_add a (word w2),2)) s = tls_uint 2 n /\
     read (memory :> bytelist(word_add a (word w4),LENGTH d)) s = d
     ==> read (memory :> bytelist(word_add a (word w0),4 + LENGTH d)) s =
         tls_extension(t,d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_extension; tls_vector] THEN
  REWRITE_TAC[ARITH_RULE `4 + n = 2 + (2 + n)`] THEN
  REWRITE_TAC[SPECL [`2`; `word_add (a:int64) (word w0)`;
                     `2 + LENGTH(d:byte list)`] S2N_EXTENSION_SEND_APPEND] THEN
  REWRITE_TAC[SPECL [`2`; `word_add (word_add (a:int64) (word w0)) (word 2)`;
                     `LENGTH(d:byte list)`] S2N_EXTENSION_SEND_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `w0 + 2 + 2 = w0 + 4`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    rand(concl th) = `LENGTH(d:byte list)`)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ids of the extensions: at most 21, and below 21 just for the          *)
(* supported types; those of the three supported types of 60 or more.       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_INDEX_BOUND = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; LT_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_0; LT_SUC]);;

let S2N_EXTENSION_SEND_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_EXTENSION_SEND_ID_LT = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21 <=>
       MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_SEND_INDEX_BOUND) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_EXTENSION_SEND_ID_LE = prove
 (`!t. s2n_extension_id_gcc13_O2 t <= 21`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_SEND_INDEX_LE) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EXTENSION_SEND_ID_21 = prove
 (`!t. s2n_extension_id_gcc13_O2 t = 21 <=>
       ~MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_EXTENSION_SEND_ID_LT] THEN
  MP_TAC(SPEC `t:int16` S2N_EXTENSION_SEND_ID_LE) THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_IDS_LARGE = prove
 (`s2n_extension_id_gcc13_O2 (word 0xff01) = 0 /\
   s2n_extension_id_gcc13_O2 (word 0xfe01) = 1 /\
   s2n_extension_id_gcc13_O2 (word 0x3374) = 19`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, the comparisons of the IANA value with 59 and with the   *)
(* entries of the table, of the id with 21 and of the versions.              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_ZX_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_SEND_HI59 = prove
 (`!w:int32.
     (&(val w) - &59:int = &(val(word_sub w (word 59))) /\
      ~(val(word_sub w (word 59)) = 0)) <=> 59 < val w`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_SEND_VAL16 = prove
 (`!y:int16. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_VAL8 = prove
 (`!y:byte. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_EQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> (val(word_sub (word c) (word_zx y):int32) = 0 <=> val y = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_VAL16; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_EXTENSION_SEND_NE = prove
 (`!n c. c < 60 /\ ~(n < 60) ==> ~(n = c)`,
  ARITH_TAC);;

let S2N_EXTENSION_SEND_WEQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> ((y = word c <=> val y = c) /\ (word c = y <=> val y = c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_BYTE_ZX = prove
 (`!n. n < 256 ==> word_zx(word_zx(word n:byte):int32):int64 = word n /\
                   (word n:byte = word 21 <=> n = 21)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `n < 2 EXP 8 /\ n MOD 2 EXP 8 < 2 EXP 32` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC LTE_TRANS `2 EXP 8` THEN REWRITE_TAC[MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT];
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
    ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_EXTENSION_SEND_ID21 = prove
 (`!n. n < 22
       ==> (val(word_sub (word_zx (word n:int64):int32) (word 21)) = 0 <=>
            n = 21)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV));;

let S2N_EXTENSION_SEND_SX = prove
 (`!y:int16. word_sx(word_zx y:int32):int64 = word_zx y`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_SEND_TABLE_ADDR = prove
 (`!pc (iana:int16).
     word_add (word_add (word pc) (word data_s2n_extension_ianas_to_ids))
      (word_sx (word_zx (word_zx (word_zx iana:int32):int64):int32):int64) =
     word(pc + data_s2n_extension_ianas_to_ids + val iana)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_SEND_ZX_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_SX] THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_EXTENSION_SEND_VERSION_CONV =
  S2N_EXTENSION_SEND_ZX_CONV THENC
  REWRITE_CONV[S2N_WORD_HI_LEMMA; S2N_EXTENSION_SEND_VAL8;
               S2N_EXTENSION_SEND_VAL16];;

(* ------------------------------------------------------------------------- *)
(* The bitmaps of the requests: the byte id DIV 8 and the bit id MOD 8 as    *)
(* the code computes them (UBFX, AND, LSL, ASR), a region of 3 bytes as its  *)
(* parts below, at and above the byte k, the test of the bit of a request    *)
(* received and the setting of the bit of a request sent.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_INDEX = prove
 (`!n. n < 21
       ==> word_subword (word n:int64) (3,5):int64 = word(n DIV 8) /\
           word_jshl (word 1:int32)
            (word_zx (word_zx (word_and (word_zx (word n:int64):int32)
                                         (word 7)):int64):int32) =
           word(2 EXP (n MOD 8))`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_EXTENSION_SEND_INDEX2 = prove
 (`!n. n < 21
       ==> word_and (word_zx (word n:int64):int32) (word 7) = word(n MOD 8)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_EXTENSION_SEND_BYTES3 = prove
 (`!(a:int64) k s.
     k < 3
     ==> read (memory :> bytes(a,3)) s =
         read (memory :> bytes(a,k)) s +
         2 EXP (8 * k) * val(read (memory :> bytes8(word_add a (word k))) s) +
         2 EXP (8 * (k + 1)) *
         read (memory :> bytes(word_add a (word(k + 1)),2 - k)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `1 + (2 - k)`;
                 `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word k)`; `1`; `2 - k`;
                `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  SUBGOAL_THEN `k + 1 + 2 - k = 3` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `8 * (k + 1) = 8 * k + 8 * 1`; EXP_ADD] THEN
  ARITH_TAC);;

let S2N_EXTENSION_SEND_VAL_OR_POW2 = prove
 (`!(b:byte) j. j < 8
       ==> val(word_or b (word(2 EXP j))) =
           if bit j b then val b else val b + 2 EXP j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_and (b:byte) (word(2 EXP j)) =
                (if bit j b then word(2 EXP j) else word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_POW2; DIMINDEX_8] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BIT_WORD_POW2; BIT_WORD_0; DIMINDEX_8] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(2 EXP j):byte) = 2 EXP j` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP 8` THEN ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:byte`; `word(2 EXP j):byte`] VAL_WORD_ADD_AND_OR) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC);;

(* The number rlo + 2^(8k) * val b + 2^(8(k+1)) * rhi with k = id DIV 8,     *)
(* divided by 2^id, as the bit id MOD 8 of b and the rest.                   *)

let S2N_EXTENSION_SEND_SPLIT_TAC =
  MAP_EVERY ABBREV_TAC [`k = id DIV 8`; `j = id MOD 8`] THEN
  SUBGOAL_THEN `id = 8 * k + j /\ j < 8` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "j"] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP (8 * (k + 1)) = 2 EXP (8 * k) * 256 /\
                2 EXP (8 * k + j) = 2 EXP (8 * k) * 2 EXP j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = 2 EXP (8 * k)` THEN
  SUBGOAL_THEN
   `(lo + p * val(b:byte) + (p * 256) * hi) DIV (p * 2 EXP j) =
    val b DIV 2 EXP j + 2 EXP (8 - j) * hi`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DIV_DIV] THEN
    SUBGOAL_THEN `(lo + p * val(b:byte) + (p * 256) * hi) DIV p =
                  val b + 256 * hi`
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `lo:num` THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `256 * hi = 2 EXP j * (2 EXP (8 - j) * hi)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
      ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> j + 8 - j = 8`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC];;

let S2N_EXTENSION_SEND_RECEIVED = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (ODD((lo + 2 EXP (8 * (id DIV 8)) * val b +
               2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id) <=>
          bit (id MOD 8) b)`,
  REPEAT GEN_TAC THEN S2N_EXTENSION_SEND_SPLIT_TAC THEN
  REWRITE_TAC[BIT_VAL; ODD_ADD; ODD_MULT; ODD_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> ~(8 - j = 0)`] THEN
  REWRITE_TAC[ARITH]);;

let S2N_EXTENSION_SEND_MARK = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> lo +
         2 EXP (8 * (id DIV 8)) * val(word_or b (word(2 EXP (id MOD 8)))) +
         2 EXP (8 * (id DIV 8 + 1)) * hi =
         s2n_extension_send_mark_gcc13_O2
          (lo + 2 EXP (8 * (id DIV 8)) * val b +
           2 EXP (8 * (id DIV 8 + 1)) * hi) id`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_mark_gcc13_O2] THEN
  MAP_EVERY ABBREV_TAC [`k = id DIV 8`; `j = id MOD 8`] THEN
  SUBGOAL_THEN `id = 8 * k + j /\ j < 8` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "j"] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[S2N_EXTENSION_SEND_VAL_OR_POW2] THEN
  SUBGOAL_THEN `2 EXP (8 * (k + 1)) = 2 EXP (8 * k) * 256 /\
                2 EXP (8 * k + j) = 2 EXP (8 * k) * 2 EXP j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = 2 EXP (8 * k)` THEN
  SUBGOAL_THEN
   `(lo + p * val(b:byte) + (p * 256) * hi) DIV (p * 2 EXP j) =
    val b DIV 2 EXP j + 2 EXP (8 - j) * hi`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DIV_DIV] THEN
    SUBGOAL_THEN `(lo + p * val(b:byte) + (p * 256) * hi) DIV p =
                  val b + 256 * hi`
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `lo:num` THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `256 * hi = 2 EXP j * (2 EXP (8 - j) * hi)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
      ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> j + 8 - j = 8`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD(val(b:byte) DIV 2 EXP j + 2 EXP (8 - j) * hi) <=> bit j b`
  SUBST1_TAC THENL
   [REWRITE_TAC[BIT_VAL; ODD_ADD; ODD_MULT; ODD_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> ~(8 - j = 0)`] THEN
    REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_NEWBYTE = prove
 (`!(b:byte) j. j < 8
     ==> word_zx (word_zx (word_zx (word_or
           (word_zx (word_zx (word(2 EXP j):int32):int64):int32)
           (word_zx (word_zx (word_zx b:int32):int64):int32)):int64):int32)
         :byte =
         word_or b (word(2 EXP j))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_SEND_ZX_CONV) THEN
  REWRITE_TAC[WORD_ZX_OR] THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_SEND_ZX_CONV) THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_OR_SYM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN TRANS_TAC LTE_TRANS `2 EXP 8` THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;

let S2N_EXTENSION_SEND_RBIT = prove
 (`!(b:byte) j. j < 8
     ==> (bit 0 (word_zx (word_zx (word_jshr
            (word_zx (word_zx (word_zx b:int32):int64):int32)
            (word_zx (word_zx (word j:int32):int64):int32)):int64):int32) <=>
          bit j b)`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_SEND_ZX_CONV) THEN
  REWRITE_TAC[word_jshr; BIT_WORD_ISHR; BIT_WORD_ZX; DIMINDEX_8;
              DIMINDEX_32] THEN
  SUBGOAL_THEN `val(word j:int32) MOD 32 = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `j MOD 2 EXP 32 = j` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j < 8 ==> j < 32`]);;

(* ------------------------------------------------------------------------- *)
(* The table rodata_s2n_supported_extensions of the image and the search     *)
(* loop, for IANA values of 60 or more, as in the proof of                   *)
(* s2n_extension_supported_iana_value_to_id: the facts ~(val iana = c) for   *)
(* the entries c < 60, the branches on the entries, and the loop with a case *)
(* split at each entry of 60 or more.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_BYTES16 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 16)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 2 <= n ==> MIN (n - k) 2 = 2`]);;

let S2N_EXTENSION_SEND_ENTRIES =
  let chunk = "rodata_s2n_supported_extensions" in
  let base = layout chunk in
  let th1 = REWRITE_RULE
   [s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk; bytes_loaded;
    READ_BYTELIST_EQ_BYTES]
   (SPEC_ALL(S2N_TLS_GCC13_O2_DATA_RULE chunk)) in
  let th2 = UNDISCH(CONV_RULE (RAND_CONV
   (DEPTH_CONV LENGTH_CONV THENC REWRITE_CONV[] THENC
    REWRITE_CONV[num_of_bytelist] THENC DEPTH_CONV WORD_NUM_RED_CONV THENC
    NUM_REDUCE_CONV)) th1) in
  let n = snd(dest_pair(rand(rand(rand(rator(lhand(concl th2))))))) in
  let addr_conv t =
    if is_comb t &&
       (try fst(dest_const(fst(strip_comb t))) = "word_add"
        with Failure _ -> false)
    then (REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV) t
    else failwith "addr_conv" in
  let entry i =
    let th3 = SPECL [mk_comb(`word:num->int64`,
                       mk_binop `(+):num->num->num` `pc:num`
                        (mk_small_numeral base));
                     n; rand(concl th2); mk_small_numeral(2 * i);
                     `s:armstate`]
                    S2N_EXTENSION_SEND_BYTES16 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV addr_conv)) th4 in
  let k = dest_small_numeral n / 2 in
  GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--(k - 1)))));;

let s2n_extension_send_entries =
  map (dest_small_numeral o rand)
      (dest_list(rhs(concl s2n_supported_extensions_gcc13_O2)));;

let S2N_EXTENSION_SEND_SMALL f =
  let ytm = `val(iana:int16)` in
  let bound = mk_neg(mk_binop `(<):num->num->bool` ytm `60`) in
  let small = filter (fun c -> c < 60) s2n_extension_send_entries in
  FIRST_ASSUM(fun bth ->
    if concl bth = bound then
      f (map (fun c ->
           let ctm = mk_small_numeral c in
           MP (SPECL [ytm; ctm] S2N_EXTENSION_SEND_NE)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` ctm `60`))) bth))
         small)
    else NO_TAC);;

let S2N_EXTENSION_SEND_COND_CONV =
  SIMP_CONV[S2N_EXTENSION_SEND_ZX_GEN; WORD_ZX_TRIVIAL;
            S2N_EXTENSION_SEND_EQ;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_SEND_LOOP_PC_TAC =
  let ytm = `val(iana:int16)` in
  let is_case t =
    (is_eq t && lhand t = ytm) ||
    (is_neg t && is_eq(dest_neg t) && lhand(dest_neg t) = ytm) in
  S2N_EXTENSION_SEND_SMALL (fun ths ->
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let cases = filter (is_case o concl) (map snd asl) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (S2N_EXTENSION_SEND_COND_CONV THENC
            REWRITE_CONV (ths @ cases))) th)
        else failwith "the PC")));;

(* The steps from the comparison with the entry i at step k = 20 + 6 i:     *)
(* found_tac i after the test of the response flag when found, notfound_tac *)
(* at the error report after the last entry                                  *)

let S2N_EXTENSION_SEND_LOOP_TAC found_tac notfound_tac =
  let ytm = `val(iana:int16)`
  and entries = s2n_extension_send_entries
  and ex = S2N_EXTENSION_SEND_GCC13_O2_EXEC in
  let last = length entries - 1
  and branch = S2N_EXTENSION_SEND_LOOP_PC_TAC in
  let rec loop i =
    let k = 20 + 6 * i and c = el i entries in
    let found =
      ARM_STEPS_TAC ex ((k + 3)--(k + 5)) THEN found_tac i
    and next =
      ARM_STEPS_TAC ex ((k + 3)--(k + 5)) THEN
      (if i = last then notfound_tac else loop (i + 1)) in
    ARM_STEPS_TAC ex [k; k + 1; k + 2] THEN
    (if c < 60 then branch THEN next
     else ASM_CASES_TAC (mk_eq(ytm,mk_small_numeral c)) THEN
          branch THENL [found; next]) in
  loop 0;;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers: steps relative to the current state, the conversion   *)
(* of the condition of the PC of the current state, the calls of the image   *)
(* functions, the calls of the callbacks through their contracts (labelled   *)
(* assumptions !args. A ==> ensures ...), and the abbreviation of values.    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_EXTENSION_SEND_STATE_NUM";;

let S2N_EXTENSION_SEND_STEPS_TAC n =
  W(fun g -> let k = S2N_EXTENSION_SEND_STATE_NUM g in
             ARM_STEPS_TAC S2N_EXTENSION_SEND_GCC13_O2_EXEC
              ((k + 1)--(k + n)));;

let S2N_EXTENSION_SEND_NEXT_TAC f =
  W(fun g -> f (S2N_EXTENSION_SEND_STATE_NUM g + 1));;

let S2N_EXTENSION_SEND_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_EXTENSION_SEND_PC_BIT_TAC =
  S2N_EXTENSION_SEND_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_EXTENSION_SEND_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_EXTENSION_SEND_GCC13_O2_EXEC, th);;

let S2N_EXTENSION_SEND_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_EXTENSION_SEND_GCC13_O2_EXEC;;

let S2N_EXTENSION_SEND_RUN_TAC =
  S2N_RUN_TAC (S2N_EXTENSION_SEND_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_EXTENSION_SEND_CS [`pc:num`; `read X30 s`] k)]);;

(* The 16-bit type in W1 at the call of s2n_stuffer_write_uint16 at step k  *)

let S2N_EXTENSION_SEND_U16_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
                 `read (W1 :> bottom_16) s = iana`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

let S2N_EXTENSION_SEND_W16_CALL k =
  S2N_EXTENSION_SEND_U16_TAC k THEN
  S2N_EXTENSION_SEND_SIM
   S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `iana:int16`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_EXTENSION_SEND_W16_NULL_CALL k =
  S2N_EXTENSION_SEND_U16_TAC k THEN
  S2N_EXTENSION_SEND_SIM
   S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word 0:int64`; `iana:int16`;
    `read (memory :> bytes64 (word 0)) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 32))) s`;
    `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_EXTENSION_SEND_R16_CALL k =
  S2N_EXTENSION_SEND_SIM
   S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`;
    `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `bdata:int64`; `bsize:int32`; `wc2:int32`;
    `word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   k;;

(* s2n_stuffer_write_vector_size for a reservation of 2 bytes               *)

let S2N_EXTENSION_SEND_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 2:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 2:byte) = 2 /\ ~(word 2:byte = word 0) /\
                   (4 < 2 <=> F) /\ 2 EXP (8 * 2) = 65536`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

let S2N_EXTENSION_SEND_WVS_CALL k =
  S2N_EXTENSION_SEND_SIM S2N_EXTENSION_SEND_VECTOR_SIZE
   [`word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `out:int64`; `wc2:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc6:int32`; `hwm6:int32`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* A W0 result of a callback as the low half of X0, for the tests of it     *)

let S2N_EXTENSION_SEND_W0_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_EXTENSION_SEND_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_EXTENSION_SEND_GCC13_O2_EXEC in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
    LABEL_TAC name th) THEN
  S2N_EXTENSION_SEND_W0_TAC;;

let S2N_EXTENSION_SEND_ABBREV_READ_TAC name ctm =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                   (match lhand(concl th) with
                      Comb(Comb(Const("read",_),c),_) -> c = ctm
                    | _ -> false)) asl) in
    let v = rhs(concl th) in
    ABBREV_TAC(mk_eq(mk_var(name,type_of v),v)));;

(* Expand the abbreviation of the variable name (whose assumption t = name  *)
(* has no read in t)                                                         *)

let S2N_EXTENSION_SEND_EXPAND_TAC name =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
               (match rhs(concl th) with Var(n,_) -> n = name | _ -> false) &&
               not(can (find_term (fun t -> match t with
                                     Const("read",_) -> true | _ -> false))
                         (lhs(concl th)))) asl) in
    SUBST1_TAC(SYM th));;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the values of the 32-bit variables are abbreviated for *)
(* the frame (CONTAINED_TAC ignores the facts about val); the main theorem   *)
(* first resolves the conditions of its frame with the case assumptions.     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_EXTENSION_SEND_FRAME_TAC =
  S2N_EXTENSION_SEND_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_EXTENSION_SEND_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_EXTENSION_SEND_FRAME_TAC;;

let S2N_EXTENSION_SEND_FINISH_TAC =
  S2N_EXTENSION_SEND_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_EXTENSION_SEND_MAIN_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_EXTENSION_SEND_FRAME_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_EXTENSION_SEND_RUN0_TAC =
  S2N_RUN_TAC (S2N_EXTENSION_SEND_GCC13_O2_EXEC, []);;

(* The success of the writing: the postcondition from the facts            *)

let S2N_EXTENSION_SEND_SUCCESS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_EXTENSION_SEND_FLAGS] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC];;

(* Facts that slow down the later steps: the arithmetic with MAX and        *)
(* subtraction (in the nonoverlapping proofs of the stores), and those about *)
(* the whole connection or its bitmaps (split by the store into them)       *)

let S2N_EXTENSION_SEND_DROP_ARITH_TAC =
  let numty = `:num` in
  let is_num_relop tm =
    exists (fun op -> is_binary op tm &&
                      (let x,_ = dest_binary op tm in type_of x = numty))
           ["=";"<";"<="] in
  let is_num_fact tm =
    is_num_relop tm || (is_neg tm && is_num_relop(dest_neg tm)) in
  REPEAT(FIRST_X_ASSUM(fun th ->
     let c = concl th in
     if is_num_fact c &&
        (can (find_term ((=) `MAX`)) c ||
         can (find_term ((=) `(-):num->num->num`)) c)
     then K ALL_TAC th else NO_TAC));;

let S2N_EXTENSION_SEND_DROP_CONN_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
     if is_eq(concl th) && (match lhand(concl th) with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes",_),bn))),_) ->
               (let a,n = dest_pair bn in a = `conn:int64` || n = `3`)
        | _ -> false)
     then K ALL_TAC th else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The bitmap of the requests sent, for the byte k = id DIV 8: its 3 bytes   *)
(* at s33 as the bytes below k (lo), the byte k (bb) and those above (hi),   *)
(* the steps of the load, OR and store of the byte, and the 3 bytes at the   *)
(* end from the same parts.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_BM_PRE_TAC k =
  let ktm = mk_small_numeral k in
  FIRST_ASSUM(fun th -> if concl th = mk_eq(`id DIV 8`, ktm)
     then RULE_ASSUM_TAC(fun th' -> if th' = th then th'
                                    else REWRITE_RULE[th] th')
     else NO_TAC) THEN
  MP_TAC(SPECL [`word_add conn (word 80):int64`; ktm; `s33:armstate`]
               S2N_EXTENSION_SEND_BYTES3) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_EXTENSION_SEND_DROP_CONN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]);;

let S2N_EXTENSION_SEND_BM_ABBREV_TAC k =
  let n tm = mk_small_numeral tm in
  let lo = subst [n k,`k:num`]
    `read (memory :> bytes (word_add conn (word 80),k)) s33`
  and bb = subst [n (80 + k),`k:num`]
    `read (memory :> bytes8 (word_add conn (word k))) s33`
  and hi = subst [n (81 + k),`k:num`; n (2 - k),`l:num`]
    `read (memory :> bytes (word_add conn (word k),l)) s33` in
  ABBREV_TAC(mk_eq(`lo:num`,lo)) THEN
  ABBREV_TAC(mk_eq(`bb:byte`,bb)) THEN
  ABBREV_TAC(mk_eq(`hi:num`,hi)) THEN
  (if k = 0 then ALL_TAC else
   SUBGOAL_THEN (subst [n k,`k:num`]
     `read (memory :> bytes8 (word_add (word_add conn (word k)) (word 80)))
           s33 = bb`)
   ASSUME_TAC THENL
    [EXPAND_TAC "bb" THEN
     REWRITE_TAC[WORD_RULE (subst [n k,`k:num`; n (80 + k),`l:num`]
       `word_add (word_add conn (word k)) (word 80):int64 =
        word_add conn (word l)`)];
     ALL_TAC]) THEN
  SUBGOAL_THEN (subst [n k,`k:num`] `lo < 2 EXP (8 * k)`) ASSUME_TAC THENL
   [EXPAND_TAC "lo" THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC];;

let S2N_EXTENSION_SEND_BM_FINAL_TAC k =
  let ktm = mk_small_numeral k in
  W(fun (asl,w) ->
    let tm = find_term (fun t -> match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes",_),bn))),Var(_,_)) ->
          fst(dest_pair bn) = `word_add conn (word 80):int64` &&
          snd(dest_pair bn) = `3`
      | _ -> false) w in
    let s = rand tm in
    MP_TAC(SPECL [`word_add conn (word 80):int64`; ktm; s]
                 S2N_EXTENSION_SEND_BYTES3) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
    DISCH_THEN(SUBST1_TAC o
      CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_EXTENSION_SEND_NEWBYTE] THEN
    MP_TAC(SPECL [`lo:num`; `bb:byte`; `hi:num`; `id:num`]
                 S2N_EXTENSION_SEND_MARK) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN ACCEPT_TAC);;

let S2N_EXTENSION_SEND_BM_CASE_TAC k =
  S2N_EXTENSION_SEND_BM_PRE_TAC k THEN S2N_EXTENSION_SEND_BM_ABBREV_TAC k THEN
  ARM_STEPS_TAC S2N_EXTENSION_SEND_GCC13_O2_EXEC (34--36) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 1)) (word 80))`)) (concl th) ||
       can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 2)) (word 80))`)) (concl th)
    then CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
    else th) THEN
  S2N_EXTENSION_SEND_RUN0_TAC THEN S2N_EXTENSION_SEND_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_EXTENSION_SEND_FLAGS] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         S2N_EXTENSION_SEND_BM_FINAL_TAC k];;

(* ------------------------------------------------------------------------- *)
(* The connection with the stuffer handshake.io as the output: the bytes of  *)
(* the connection below and above the 9 bytes of the write cursor, the high  *)
(* water mark and the flags of the stuffer, and the connection from these    *)
(* parts and the fields (s2n_extension_send_io_gcc13_O2).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EXTENSION_SEND_PUT9 = prove
 (`!(a:int64) k n c (w:int32) (h:int32) (f:byte) s.
     k + 9 <= n /\
     read (memory :> bytes(a,k)) s = c MOD 2 EXP (8 * k) /\
     read (memory :> bytes32(word_add a (word k))) s = w /\
     read (memory :> bytes32(word_add a (word(k + 4)))) s = h /\
     read (memory :> bytes8(word_add a (word(k + 8)))) s = f /\
     read (memory :> bytes(word_add a (word(k + 9)),n - (k + 9))) s =
     c DIV 2 EXP (8 * (k + 9))
     ==> read (memory :> bytes(a,n)) s =
         s2n_extension_send_put_gcc13_O2 c k 9
          (val w + 2 EXP 32 * val h + 2 EXP 64 * val f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rand(concl th) = t))) [`w:int32`; `h:int32`; `f:byte`]
  THEN REWRITE_TAC[S2N_EXTENSION_SEND_VAL_BYTES] THEN
  SUBGOAL_THEN `n = k + 4 + 4 + 1 + (n - (k + 9))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[s2n_extension_send_put_gcc13_O2] THEN
  MAP_EVERY (fun (t,l) ->
    MP_TAC(ISPECL [t; l; `read memory (s:armstate)`] READ_BYTES_BOUND))
   [`word_add (a:int64) (word k)`,`4`;
    `word_add (a:int64) (word(k + 4))`,`4`;
    `word_add (a:int64) (word(k + 8))`,`1`] THEN
  SPEC_TAC(`read (bytes (word_add (a:int64) (word k),4)) (read memory s)`,
           `b0:num`) THEN
  SPEC_TAC(`read (bytes (word_add (a:int64) (word(k + 4)),4))
                 (read memory s)`, `b1:num`) THEN
  SPEC_TAC(`read (bytes (word_add (a:int64) (word(k + 8)),1))
                 (read memory s)`, `b2:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(b0 + 2 EXP 32 * b1 + 2 EXP 64 * b2) MOD 2 EXP (8 * 9) =
                b0 + 2 EXP 32 * b1 + 2 EXP 64 * b2` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_EXP_CONV)) THEN
  CONV_TAC NUM_RING);;

let S2N_EXTENSION_SEND_IO_SPLIT = prove
 (`!(conn:int64) cc w h f s.
     read (memory :> bytes(conn,4280)) s =
     s2n_extension_send_io_gcc13_O2 T cc w h f
     ==> read (memory :> bytes(conn,1900)) s = cc MOD 2 EXP (8 * 1900) /\
         read (memory :> bytes(word_add conn (word 1909),2371)) s =
         cc DIV 2 EXP (8 * 1909)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_io_gcc13_O2; READ_COMPONENT_COMPOSE] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`cc:num`; `1900`; `9`;
                `val(w:int32) + 2 EXP 32 * val(h:int32) +
                 2 EXP 64 * val(f:byte)`] S2N_EXTENSION_SEND_PUT_PARTS) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_BYTES_MOD; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `MIN 4280 1900 = 1900 /\ 4280 - 1909 = 2371`] THEN
  SIMP_TAC[]);;

let S2N_EXTENSION_SEND_IO_JOIN = prove
 (`!(conn:int64) c (w:int32) (h:int32) (f:byte) s.
     read (memory :> bytes(conn,1900)) s = c MOD 2 EXP (8 * 1900) /\
     read (memory :> bytes32(word_add conn (word 1900))) s = w /\
     read (memory :> bytes32(word_add conn (word 1904))) s = h /\
     read (memory :> bytes8(word_add conn (word 1908))) s = f /\
     read (memory :> bytes(word_add conn (word 1909),2371)) s =
     c DIV 2 EXP (8 * 1909)
     ==> read (memory :> bytes(conn,4280)) s =
         s2n_extension_send_io_gcc13_O2 T c w h f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_extension_send_io_gcc13_O2] THEN
  MATCH_MP_TAC S2N_EXTENSION_SEND_PUT9 THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC
                      NUM_LE_CONV)) THEN
  ASM_REWRITE_TAC[]);;

(* The cases of the location of the stuffer: for handshake.io (ins), the     *)
(* equation as conn + 1872 = out (so that rewriting turns the contract's     *)
(* location into T) and the separation of its 9 bytes from the parts of the  *)
(* connection; the parts at s0; and the connection at the call of the send   *)
(* callback (s17) from them.                                                 *)

let S2N_EXTENSION_SEND_INS_TAC ins =
  if ins then
    FIRST_X_ASSUM(fun th -> if concl th = `ins:bool`
      then RULE_ASSUM_TAC(REWRITE_RULE[EQT_INTRO th]) THEN
           REWRITE_TAC[EQT_INTRO th]
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `out = word_add conn (word 1872):int64`
      then ASSUME_TAC(SYM th) else NO_TAC) THEN
    SUBGOAL_THEN
     `nonoverlapping (word_add out (word 28),9) (conn:int64,1900) /\
      nonoverlapping (word_add out (word 28),9)
                     (word_add conn (word 1909),2371) /\
      nonoverlapping (word_add out (word 28),9) (word_add conn (word 80),3)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `word_add conn (word 1872) = out:int64`)) THEN
      REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC]
  else
    FIRST_X_ASSUM(fun th -> if concl th = `~ins`
      then RULE_ASSUM_TAC(REWRITE_RULE[EQF_INTRO th;
                                       s2n_extension_send_io_gcc13_O2]) THEN
           REWRITE_TAC[EQF_INTRO th; s2n_extension_send_io_gcc13_O2]
      else NO_TAC);;

let S2N_EXTENSION_SEND_SPLIT0_TAC ins =
  if ins then
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_EXTENSION_SEND_IO_SPLIT o
      check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read (memory :> bytes(conn,4280)) s0`))
  else ALL_TAC;;

let S2N_EXTENSION_SEND_CONN17_TAC ins =
  if not ins then ALL_TAC else
  SUBGOAL_THEN
   `read (memory :> bytes(conn,4280)) s17 =
    s2n_extension_send_io_gcc13_O2 T cc (word_add wc (word 4))
     (word(MAX (val(hwm:int32)) (val(wc:int32) + 4))) fl`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EXTENSION_SEND_IO_JOIN THEN
    SUBGOAL_THEN
     `word_add conn (word 1900):int64 = word_add out (word 28) /\
      word_add conn (word 1904):int64 = word_add out (word 32) /\
      word_add conn (word 1908):int64 = word_add out (word 36)`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `word_add conn (word 1872) = out:int64`)) THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY S2N_EXTENSION_SEND_EXPAND_TAC ["wc4"; "wc2"] THEN
      CONV_TAC WORD_RULE;
      GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The writing of the extension, from the reload of the type at 0x4522c (as  *)
(* the main proof reaches it, with the id of the extension in x19, the       *)
(* pointers in x20 to x22, the reservation at sp + 64 and the saved          *)
(* registers in the frame) to the return of s2n_extension_send.              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_WRITE = prove
 (`!ext conn out ins iana resp sendf cc snt d err bdata bsize rc wc hwm fl
   pc stackpointer tga mmf msf tlsb ea el ev xa xl xv
   ra x19 x20 x21 x22 x23 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 336 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_send_xcontract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn
      (s2n_extension_send_io_gcc13_O2 ins cc (word_add wc (word 4))
        (word(MAX (val hwm) (val wc + 4))) fl) d /\
     s2n_extension_send_send_error_xcontract_gcc13_O2 sendf 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn
      (s2n_extension_send_io_gcc13_O2 ins cc (word_add wc (word 4))
        (word(MAX (val hwm) (val wc + 4))) fl) d err /\
     MEM iana s2n_supported_extensions_gcc13_O2 /\
     ~(conn = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 336),336))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; xa,xl] /\
     ALL (nonoverlapping (ext,40))
         [word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
          ea,el; ext,40; xa,xl] /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (val bsize < val wc + 4 + LENGTH d ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize; ext,40; xa,xl] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 336),336; tlsb,libs2n_tls_size;
       ea,el; conn,s2n_connection_size; ext,40; xa,xl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x4522c) /\
               read SP s = word_sub stackpointer (word 80) /\
               read X19 s = word(s2n_extension_id_gcc13_O2 iana) /\
               read X20 s = ext /\ read X21 s = conn /\ read X22 s = out /\
               read X23 s = x23 /\
               read (memory :> bytes64(word_sub stackpointer (word 80))) s =
               x29 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 32))) s = x21 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 80)) (word 40))) s = x22 /\
               read (memory :> bytes16 ext) s = iana /\
               read (memory :> bytes8(word_add ext (word 2))) s = resp /\
               read (memory :> bytes64(word_add ext (word 8))) s = sendf /\
               read (memory :> bytes(conn,s2n_connection_size)) s =
               s2n_extension_send_io_gcc13_O2 ins cc wc hwm fl /\
               read (memory :> bytes(word_add conn (word 80),3)) s = snt /\
               read (memory :> bytes64 out) s = bdata /\
               read (memory :> bytes32(word_add out (word 8))) s = bsize /\
               read (memory :> bytes32(word_add out (word 24))) s = rc /\
               read (memory :> bytes32(word_add out (word 28))) s = wc /\
               read (memory :> bytes32(word_add out (word 32))) s = hwm /\
               read (memory :> bytes8(word_add out (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X23 s = x23 /\ read X29 s = x29 /\
               read X30 s = ra /\
               (if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if val bsize < val wc + 4 + LENGTH d then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else if 2 EXP 16 <= LENGTH d then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + LENGTH d)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + LENGTH d)) /\
                  read (memory :> bytes8(word_add out (word 36))) s =
                  word_and fl (word 251) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                                           4 + LENGTH d)) s =
                  tls_extension(iana,d) /\
                  read (memory :> bytes(word_add conn (word 80),3)) s =
                  (if bit 0 resp then snt
                   else s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 336),336);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn (word 80),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  let ex = S2N_EXTENSION_SEND_GCC13_O2_EXEC in
  (* The bitmap of the requests sent: the byte k = id DIV 8 of a request     *)
  let bitmap_tac =
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (29--33) THEN
    SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_EXTENSION_SEND_ID_LT]; ALL_TAC] THEN
    ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
    FIRST_ASSUM(fun th -> if concl th = `id < 21` then
       RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_SEND_INDEX th])
       else NO_TAC) THEN
    SUBGOAL_THEN `id DIV 8 = 0 \/ id DIV 8 = 1 \/ id DIV 8 = 2` MP_TAC THENL
     [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [S2N_EXTENSION_SEND_BM_CASE_TAC 0; S2N_EXTENSION_SEND_BM_CASE_TAC 1;
      S2N_EXTENSION_SEND_BM_CASE_TAC 2] in
  (* The length fits in its 2 bytes: the last facts, then the test of the   *)
  (* response flag                                                          *)
  let length_tac =
    S2N_EXTENSION_SEND_WVS_CALL 25 THEN
    SUBGOAL_THEN
     `hwm6:int32 = word(MAX (val(hwm:int32))
                            (val(wc:int32) + 4 + LENGTH(d:byte list)))`
    ASSUME_TAC THENL
     [S2N_EXTENSION_SEND_EXPAND_TAC "hwm6" THEN AP_TERM_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`val(hwm6:int32) <=
         MAX (val(hwm4:int32)) (val(wc4:int32) + LENGTH(d:byte list))`;
        `MAX (val(hwm4:int32)) (val(wc4:int32) + LENGTH(d:byte list)) <=
         val(hwm6:int32)`;
        `val(hwm4:int32) <= MAX (val(hwm:int32)) (val(wc:int32) + 4)`;
        `MAX (val(hwm:int32)) (val(wc:int32) + 4) <= val(hwm4:int32)`;
        `val(wc:int32) + 2 <= val(wc2:int32)`;
        `val(wc2:int32) <= val(wc:int32) + 2`;
        `val(wc2:int32) + 2 <= val(wc4:int32)`;
        `val(wc4:int32) <= val(wc2:int32) + 2`] THEN
      REWRITE_TAC[MAX] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(2 EXP 16 <= LENGTH(d:byte list)) /\
                  val(wc6:int32) - val(wc2:int32) - 2 = LENGTH d`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(65536 <= val(wc6:int32) - val(wc2:int32) - 2)`;
        `val(wc2:int32) + 2 <= val(wc4:int32)`;
        `val(wc4:int32) <= val(wc2:int32) + 2`;
        `val(wc4:int32) + LENGTH(d:byte list) <= val(wc6:int32)`;
        `val(wc6:int32) <= val(wc4:int32) + LENGTH(d:byte list)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytelist(word_add bdata (word(val(wc:int32))),
                               4 + LENGTH(d:byte list))) s25 =
      tls_extension(iana,d)` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_EXTENSION_SEND_EXTENSION_BYTES THEN
      MAP_EVERY EXISTS_TAC [`val(wc2:int32)`; `val(wc4:int32)`;
                            `val(wc6:int32) - val(wc2:int32) - 2`] THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(wc:int32) + 2 <= val(wc2:int32)`;
        `val(wc2:int32) <= val(wc:int32) + 2`;
        `val(wc2:int32) + 2 <= val(wc4:int32)`;
        `val(wc4:int32) <= val(wc2:int32) + 2`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_EXTENSION_SEND_DROP_ARITH_TAC THEN
    SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 4) /\
                  ~(val bsize < val wc + 4 + LENGTH(d:byte list))`
    STRIP_ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `wc6:int32 = word_add wc (word(4 + LENGTH(d:byte list)))`
    ASSUME_TAC THENL
     [MAP_EVERY S2N_EXTENSION_SEND_EXPAND_TAC ["wc6";"wc4";"wc2"] THEN
      CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (26--28) THEN S2N_EXTENSION_SEND_PC_BIT_TAC THEN
    ASM_CASES_TAC `bit 0 (resp:byte)` THENL
     [S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_RUN0_TAC THEN
      S2N_EXTENSION_SEND_FINAL_TAC THEN S2N_EXTENSION_SEND_SUCCESS_TAC;
      bitmap_tac] in
  (* The send callback succeeds: the flags, then the write of the length    *)
  let send_tac ins =
    S2N_EXTENSION_SEND_CONN17_TAC ins THEN
    S2N_EXTENSION_SEND_CALLBACK_TAC "send"
     [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc4:int32`;
      `hwm4:int32`; `fl:byte`; `read X30 s`; `read SP s`] 18 THEN
    ARM_STEPS_TAC ex [19] THEN
    ABBREV_TAC `fl1 = read (memory :> bytes8(word_add out (word 36))) s19` THEN
    ARM_STEPS_TAC ex (20--24) THEN
    SUBGOAL_THEN
     `val(wc4:int32) + LENGTH(d:byte list) <=
      val(word_add wc4 (word(LENGTH d)):int32) /\
      val(word_add wc4 (word(LENGTH d)):int32) <= val wc4 + LENGTH d`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc4:int32`; `LENGTH(d:byte list)`]
        S2N_EXTENSION_SEND_VAL_ADD) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `wc6 = word_add wc4 (word(LENGTH(d:byte list))):int32` THEN
    SUBGOAL_THEN
     `MAX (val(hwm4:int32)) (val(wc4:int32) + LENGTH(d:byte list)) <=
      val(word(MAX (val hwm4) (val wc4 + LENGTH d)):int32) /\
      val(word(MAX (val hwm4) (val wc4 + LENGTH d)):int32) <=
      MAX (val hwm4) (val wc4 + LENGTH d)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`hwm4:int32`; `val(wc4:int32) + LENGTH(d:byte list)`]
        S2N_EXTENSION_SEND_VAL_MAX) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC
     `hwm6 = word(MAX (val(hwm4:int32))
                      (val(wc4:int32) + LENGTH(d:byte list))):int32` THEN
    SUBGOAL_THEN
     `val(wc6:int32) <= val(hwm6:int32) /\ val hwm6 <= val(bsize:int32) /\
      ~(val wc6 < val(wc2:int32) + 2) /\ ~(val wc2 < val(rc:int32))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(hwm6:int32) <=
         MAX (val(hwm4:int32)) (val(wc4:int32) + LENGTH(d:byte list))`;
        `MAX (val(hwm4:int32)) (val(wc4:int32) + LENGTH(d:byte list)) <=
         val(hwm6:int32)`] THEN
      REWRITE_TAC[MAX] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `65536 <= val(wc6:int32) - val(wc2:int32) - 2` THENL
     [S2N_EXTENSION_SEND_WVS_CALL 25 THEN S2N_EXTENSION_SEND_RUN0_TAC THEN
      SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 4) /\
                    ~(val bsize < val wc + 4 + LENGTH(d:byte list)) /\
                    2 EXP 16 <= LENGTH d` STRIP_ASSUME_TAC THENL
       [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      S2N_EXTENSION_SEND_FINISH_TAC;
      length_tac] in
  (* The send callback fails: the data do not fit                            *)
  let send_error_tac ins =
    SUBGOAL_THEN
     `~bit 1 (fl:byte) /\
      val(bsize:int32) < val(wc:int32) + 4 + LENGTH(d:byte list) /\
      val bsize < val(wc4:int32) + LENGTH d /\ ~(val bsize < val wc + 4)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(q ==> p) /\ q /\ r /\ s ==> p /\ q /\ r /\ s`) THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_ACCEPT_TAC o check (is_imp o concl)); ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(val(wc4:int32) + LENGTH(d:byte list) <= val(bsize:int32))`;
        `val(wc:int32) + 2 <= val(wc2:int32)`;
        `val(wc2:int32) <= val(wc:int32) + 2`;
        `val(wc2:int32) + 2 <= val(wc4:int32)`;
        `val(wc4:int32) <= val(wc2:int32) + 2`;
        `~(val(bsize:int32) < val(wc2:int32) + 2)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_EXTENSION_SEND_CONN17_TAC ins THEN
    S2N_EXTENSION_SEND_CALLBACK_TAC "send_error"
     [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc4:int32`;
      `hwm4:int32`; `fl:byte`; `read X30 s`; `read SP s`] 18 THEN
    S2N_EXTENSION_SEND_RUN0_TAC THEN S2N_EXTENSION_SEND_FINAL_TAC THEN
    CONV_TAC WORD_RULE in
  (* The path for the case ins of the location of the stuffer           *)
  let write_path_tac ins =
    SUBGOAL_THEN `~(val(out:int64) = 0) /\ ~(val(conn:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_EXTENSION_SEND_RESERVATION_NONZERO) THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    (* The 2 bytes of the type do not fit *)
    ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 2` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
      ARM_STEPS_TAC ex (1--3) THEN S2N_EXTENSION_SEND_W16_CALL 4 THEN
      S2N_EXTENSION_SEND_RUN0_TAC THEN S2N_EXTENSION_SEND_FINISH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_EXTENSION_SEND_SPLIT0_TAC ins THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_EXTENSION_SEND_W16_CALL 4 THEN
    (* A NULL data pointer of the blob: the error of the write of the type  *)
    ASM_CASES_TAC `bdata:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
                    check (is_cond o concl)) THEN
      S2N_EXTENSION_SEND_RUN0_TAC THEN S2N_EXTENSION_SEND_FINISH_TAC;
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`] o
        check (is_cond o concl))] THEN
    (* The reservation of the length, with the write cursor wc2 = wc + 2    *)
    ARM_STEPS_TAC ex (5--11) THEN
    SUBGOAL_THEN `val(wc:int32) + 2 <= val(word_add wc (word 2):int32) /\
                  val(word_add wc (word 2):int32) <= val(wc:int32) + 2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc:int32`; `2`] S2N_EXTENSION_SEND_VAL_ADD) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `wc2 = word_add wc (word 2):int32` THEN
    ASM_CASES_TAC `val(bsize:int32) < val(wc2:int32) + 2` THENL
     [SUBGOAL_THEN `~bit 1 (fl:byte) /\ val(bsize:int32) < val(wc:int32) + 4`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)); ALL_TAC] THEN
        S2N_VAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `val(wc2:int32) <= val(bsize:int32)` ASSUME_TAC THENL
       [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
      S2N_EXTENSION_SEND_R16_CALL 12 THEN S2N_EXTENSION_SEND_RUN0_TAC THEN
      S2N_EXTENSION_SEND_FINISH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(wc2:int32) <= val(bsize:int32)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_EXTENSION_SEND_R16_CALL 12 THEN ARM_STEPS_TAC ex (13--17) THEN
    (* The cursors at the call of the send callback: wc4 = wc + 4 and hwm4  *)
    SUBGOAL_THEN
     `val(wc2:int32) + 2 <= val(word_add wc2 (word 2):int32) /\
      val(word_add wc2 (word 2):int32) <= val(wc2:int32) + 2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc2:int32`; `2`] S2N_EXTENSION_SEND_VAL_ADD) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `wc4 = word_add wc2 (word 2):int32` THEN
    S2N_EXTENSION_SEND_ABBREV_READ_TAC "hwm4"
     `memory :> bytes32 (word_add out (word 32))` THEN
    SUBGOAL_THEN
     `MAX (val(hwm:int32)) (val(wc:int32) + 4) <= val(hwm4:int32) /\
      val hwm4 <= MAX (val hwm) (val wc + 4)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hwm4" THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
         S2N_EXTENSION_SEND_VAL_MAX (rand(lhand w)))) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`hwm:int32`; `val(wc:int32) + 2`]
        S2N_EXTENSION_SEND_VAL_MAX) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[MAX] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(rc:int32) <= val(wc4:int32) /\
                  val wc4 <= val(hwm4:int32) /\
                  val hwm4 <= val(bsize:int32)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY S2N_VAL_ARITH_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`val(hwm4:int32) <= MAX (val(hwm:int32)) (val(wc:int32) + 4)`;
        `MAX (val(hwm:int32)) (val(wc:int32) + 4) <= val(hwm4:int32)`] THEN
      REWRITE_TAC[MAX] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `val(wc4:int32) + LENGTH(d:byte list) <= val(bsize:int32)`
    THENL [send_tac ins; send_error_tac ins] in
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `iana:int16`; `resp:byte`; `sendf:int64`; `cc:num`; `snt:num`;
    `d:byte list`; `err:num`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `ra:int64`;
    `x19:int64`; `x20:int64`; `x21:int64`; `x22:int64`; `x23:int64`;
    `x29:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spnz,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let sdc,rest = CONJ_PAIR rest in
    let sec,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spnz THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    LABEL_TAC "send"
      (REWRITE_RULE[s2n_extension_send_send_xcontract_gcc13_O2] sdc) THEN
    LABEL_TAC "send_error"
      (REWRITE_RULE[s2n_extension_send_send_error_xcontract_gcc13_O2] sec) THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `ins:bool` THENL
   [S2N_EXTENSION_SEND_INS_TAC true THEN write_path_tac true;
    S2N_EXTENSION_SEND_INS_TAC false THEN write_path_tac false]);;

(* ------------------------------------------------------------------------- *)
(* The preservation of the callee-saved registers for a frame with           *)
(* conditionals: the side condition !s s'. R s s' ==> read c s' = read c s   *)
(* of ENSURES_PRESERVED_TAC and ENSURES_EXISTING_PRESERVED_TAC is proved by  *)
(* cases of the conditions of R.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_FRAME_SIDE_TAC =
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  SPEC_TAC(`s':armstate`,`s':armstate`) THEN
  SPEC_TAC(`s:armstate`,`s:armstate`) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV
   COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
  REFL_TAC;;

let S2N_EXTENSION_SEND_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_SEND_FRAME_SIDE_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC] THEN
    W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))))];;

let S2N_EXTENSION_SEND_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_SEND_FRAME_SIDE_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]];;

let S2N_EXTENSION_SEND_PRESERVE_TAC =
  S2N_EXTENSION_SEND_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_EXTENSION_SEND_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x21_init" `X21` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x22_init" `X22` THEN
  S2N_EXTENSION_SEND_PRESERVED_TAC "x23_init" `X23`;;

(* ------------------------------------------------------------------------- *)
(* The cases of the main theorem: the error reports for NULL pointers, with  *)
(* the plain preservation tactics, and the implications with a pointer that  *)
(* is not NULL as their antecedent.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_NONNULL_TAC p =
  let th = ASSUME(mk_neg(mk_eq(p,`word 0:int64`))) in
  RULE_ASSUM_TAC(fun th' ->
    if concl th' = concl th then th'
    else REWRITE_RULE[EQT_INTRO th] th') THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_EXTENSION_SEND_NULL_CASE_TAC p =
  ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_EXTENSION_SEND_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
    S2N_EXTENSION_SEND_NONNULL_TAC p];;

(* ------------------------------------------------------------------------- *)
(* The test of the request received for a response, at 45210: the 3 bytes   *)
(* rcv of the bitmap as the parts below, at and above the byte id DIV 8 (a  *)
(* load only, so with a symbolic id), and the bit of the byte as the bit id  *)
(* of rcv.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_RCV_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`word_add conn (word 83):int64`; `id DIV 8`; s]
                 S2N_EXTENSION_SEND_BYTES3) THEN
    ANTS_TAC THENL [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ABBREV_TAC (mk_eq(`rlo:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add conn (word 83),id DIV 8)) s`)) THEN
    ABBREV_TAC (mk_eq(`rb:byte`, subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add (word_add conn (word 83))
                                       (word(id DIV 8)))) s`)) THEN
    ABBREV_TAC (mk_eq(`rhi:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add (word_add conn (word 83))
                                      (word(id DIV 8 + 1)),2 - id DIV 8)) s`))
    THEN
    SUBGOAL_THEN (subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add conn (word(id DIV 8 + 83)))) s = rb`)
    ASSUME_TAC THENL
     [EXPAND_TAC "rb" THEN
      REWRITE_TAC[WORD_RULE
       `word_add (word_add conn (word 83)) (word k):int64 =
        word_add conn (word(k + 83))`];
      ALL_TAC] THEN
    SUBGOAL_THEN `rlo < 2 EXP (8 * id DIV 8)` ASSUME_TAC THENL
     [EXPAND_TAC "rlo" THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC]);;

let S2N_EXTENSION_SEND_RCV_PC_TAC =
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `rcv:num` &&
                           not(can (find_term ((=) `memory`)) (concl th)) then
    FIRST_ASSUM(fun bth -> if concl bth = `rlo < 2 EXP (8 * id DIV 8)` then
      let rth = MP (SPECL [`rlo:num`; `rb:byte`; `rhi:num`; `id:num`]
                          S2N_EXTENSION_SEND_RECEIVED) bth in
      let rth' = REWRITE_RULE[th] rth in
      S2N_EXTENSION_SEND_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_EXTENSION_SEND_RBIT (ASSUME `id MOD 8 < 8`);
                     GSYM rth'])
    else NO_TAC) else NO_TAC);;

let S2N_EXTENSION_SEND_RESP_TAC =
  S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_STEPS_TAC 3 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_SEND_INDEX th;
                                 MATCH_MP S2N_EXTENSION_SEND_INDEX2 th])
     else NO_TAC) THEN
  S2N_EXTENSION_SEND_RCV_PRE_TAC THEN
  S2N_EXTENSION_SEND_STEPS_TAC 3 THEN S2N_EXTENSION_SEND_RCV_PC_TAC THEN
  ASM_CASES_TAC `ODD(rcv DIV 2 EXP id)` THENL
   [S2N_PC_TAC[];
    S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_RUN_TAC THEN
    S2N_EXTENSION_SEND_MAIN_FINISH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The endings at 0x4522c: the writing lemma for an out that is not NULL     *)
(* (with its postcondition rewritten by the case facts of the response flag  *)
(* and the abbreviation of the id, as the goal is), or the error of          *)
(* s2n_stuffer_write_uint16 for a NULL out.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_NORM_POST_TAC =
  W(fun (asl,w) ->
    let facts = filter (fun th -> let c = concl th in
        c = `bit 0 (resp:byte)` || c = `~bit 0 (resp:byte)` ||
        c = `s2n_extension_id_gcc13_O2 iana = id`) (map snd asl) in
    let facts' = map (fun th ->
        if is_eq(concl th) then th
        else if is_neg(concl th) then EQF_INTRO th else EQT_INTRO th) facts in
    FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) then ASSUME_TAC(REWRITE_RULE facts' th)
      else NO_TAC));;

let S2N_EXTENSION_SEND_WRITE_TAC =
  S2N_EXTENSION_SEND_NEXT_TAC(fun n ->
  MP_TAC(SPECL [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`;
      `iana:int16`; `resp:byte`; `sendf:int64`; `cc:num`; `snt:num`;
      `d:byte list`; `err:num`; `bdata:int64`; `bsize:int32`; `rc:int32`;
      `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `stackpointer:int64`;
      `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
      `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`;
      `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
      `x21_init:int64`; `x22_init:int64`; `x23_init:int64`; `x29_init:int64`]
     S2N_EXTENSION_SEND_WRITE) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_EXTENSION_SEND_GCC13_O2_EXEC ("s"^string_of_int n) THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC)) THEN
  S2N_EXTENSION_SEND_NORM_POST_TAC THEN S2N_EXTENSION_SEND_MAIN_FINISH_TAC;;

let S2N_EXTENSION_SEND_NULL_OUT_TAC =
  S2N_EXTENSION_SEND_STEPS_TAC 3 THEN
  S2N_EXTENSION_SEND_NEXT_TAC S2N_EXTENSION_SEND_W16_NULL_CALL THEN
  S2N_EXTENSION_SEND_RUN_TAC THEN S2N_EXTENSION_SEND_MAIN_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* From the test of the minimum version at 451c4 to the end, and from the    *)
(* test of the response flag (with the id in x19) to the end.                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_VERSION_TAC ending =
  S2N_EXTENSION_SEND_STEPS_TAC 4 THEN
  S2N_EXTENSION_SEND_PC_CONV_TAC S2N_EXTENSION_SEND_VERSION_CONV THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
   [S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_RUN_TAC THEN
    S2N_EXTENSION_SEND_MAIN_FINISH_TAC;
    S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_STEPS_TAC 2 THEN
    ASM_CASES_TAC `b:bool` THEN
    S2N_EXTENSION_SEND_NEXT_TAC
     (S2N_EXTENSION_SEND_CALLBACK_TAC "should_send"
       [`read X30 s`; `read SP s`])
    THENL
     [S2N_EXTENSION_SEND_STEPS_TAC 1 THEN ending;
      S2N_EXTENSION_SEND_RUN_TAC THEN S2N_EXTENSION_SEND_MAIN_FINISH_TAC]];;

let S2N_EXTENSION_SEND_TAIL_TAC ending =
  S2N_EXTENSION_SEND_PC_BIT_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_EXTENSION_SEND_ID_LT]; ALL_TAC] THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [S2N_EXTENSION_SEND_RESP_TAC; S2N_PC_TAC[]] THEN
  S2N_EXTENSION_SEND_VERSION_TAC ending;;

(* ------------------------------------------------------------------------- *)
(* The computation of the id: from the table in the writable data for an     *)
(* IANA value below 60 (with the error for the id 21 of an unsupported       *)
(* type), or by the search loop (with x19 rewritten to the id of the entry   *)
(* found, and the error when none is).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_TABLE_TAC ending =
  let ex = S2N_EXTENSION_SEND_GCC13_O2_EXEC in
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [20;21] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [22] THEN
  FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `s2n_extension_id_gcc13_O2`)) (concl th)
      then FIRST_ASSUM(fun bth ->
             if concl bth = `val(iana:int16) < 60`
             then ASSUME_TAC(REWRITE_RULE[GSYM S2N_EXTENSION_SEND_TABLE_ADDR;
                                          WORD_VAL]
                   (MP (SPEC `val(iana:int16)` th) bth))
             else NO_TAC)
      else failwith "the table") THEN
  ARM_STEPS_TAC ex [23] THEN
  MP_TAC(SPEC `iana:int16` S2N_EXTENSION_SEND_ID_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 256 /\
                s2n_extension_id_gcc13_O2 iana < 22`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_extension_id_gcc13_O2 iana <= 21` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 256` then
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_SEND_BYTE_ZX th])
    else NO_TAC) THEN
  ARM_STEPS_TAC ex [24;25] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 22` then
      S2N_EXTENSION_SEND_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_EXTENSION_SEND_ID21 th;
                     S2N_EXTENSION_SEND_ID_21])
    else NO_TAC) THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THENL
   [S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [26;27] THEN
    S2N_EXTENSION_SEND_TAIL_TAC ending;
    S2N_PC_TAC[] THEN S2N_EXTENSION_SEND_RUN_TAC THEN
    S2N_EXTENSION_SEND_MAIN_FINISH_TAC];;

let S2N_EXTENSION_SEND_X19_TAC c =
  W(fun (asl,w) ->
    let s = rand w in
    let x19 = mk_comb(`read X19:armstate->int64`, s) in
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                     lhand(concl th) = x19) asl) in
    let ctm = mk_small_numeral c in
    SUBGOAL_THEN (mk_eq(x19, `word(s2n_extension_id_gcc13_O2 iana):int64`))
    ASSUME_TAC THENL
     [REWRITE_TAC[th] THEN
      SUBGOAL_THEN (mk_eq(`iana:int16`, mk_comb(`word:num->int16`, ctm)))
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[S2N_EXTENSION_SEND_WEQ; ARITH]; ALL_TAC] THEN
      REWRITE_TAC[S2N_EXTENSION_SEND_IDS_LARGE] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_THEN (concl th) (K ALL_TAC));;

let S2N_EXTENSION_SEND_FOUND_TAC ending i =
  let c = el i s2n_extension_send_entries in
  SUBGOAL_THEN `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
    SIMP_TAC[S2N_EXTENSION_SEND_WEQ; ARITH] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_EXTENSION_SEND_X19_TAC c THEN
  S2N_EXTENSION_SEND_TAIL_TAC ending;;

let S2N_EXTENSION_SEND_NOTFOUND_TAC =
  SUBGOAL_THEN `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM; DE_MORGAN_THM] THEN
    SIMP_TAC[S2N_EXTENSION_SEND_WEQ; ARITH] THEN
    S2N_EXTENSION_SEND_SMALL ASM_REWRITE_TAC;
    ALL_TAC] THEN
  S2N_EXTENSION_SEND_RUN_TAC THEN S2N_EXTENSION_SEND_MAIN_FINISH_TAC;;

let S2N_EXTENSION_SEND_SEARCH_TAC ending =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_EXTENSION_SEND_ENTRIES) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PC_TAC[] THEN
  S2N_EXTENSION_SEND_LOOP_TAC (S2N_EXTENSION_SEND_FOUND_TAC ending)
    S2N_EXTENSION_SEND_NOTFOUND_TAC;;

(* The main path, given the NULL tests of the pointers, for an ending at     *)
(* 0x4522c                                                                   *)

let S2N_EXTENSION_SEND_MAIN_TAC ending =
  S2N_EXTENSION_SEND_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_EXTENSION_SEND_RUN_TAC THEN
  S2N_EXTENSION_SEND_PC_CONV_TAC (S2N_EXTENSION_SEND_ZX_CONV THENC
     REWRITE_CONV[S2N_EXTENSION_SEND_HI59; S2N_EXTENSION_SEND_VAL16;
                  ARITH_RULE `59 < n <=> ~(n < 60)`]) THEN
  ASM_CASES_TAC `val(iana:int16) < 60` THENL
   [S2N_EXTENSION_SEND_TABLE_TAC ending;
    S2N_EXTENSION_SEND_SEARCH_TAC ending];;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL tests of ext, its should_send and send pointers and   *)
(* conn, then the main path for a NULL out and for an out that is not NULL   *)
(* (split first, since the facts about the stuffer are carried only when its *)
(* nonoverlapping facts hold).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `iana:int16`; `resp:byte`; `minv:int16`; `sendf:int64`; `shouldf:int64`;
    `cc:num`; `av:byte`; `rcv:num`; `snt:num`; `b:bool`; `d:byte list`;
    `err:num`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
    `xv:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let spnz,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let shc,rest = CONJ_PAIR rest in
    let sdc,rest = CONJ_PAIR rest in
    let sec,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC spnz THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC sdc THEN ASSUME_TAC sec THEN
    LABEL_TAC "should_send"
      (REWRITE_RULE[s2n_extension_send_should_send_xcontract_gcc13_O2] shc)
    THEN
    STRIP_ASSUME_TAC rest) THEN
  S2N_EXTENSION_SEND_NULL_CASE_TAC `ext:int64` THEN
  S2N_EXTENSION_SEND_NULL_CASE_TAC `shouldf:int64` THEN
  S2N_EXTENSION_SEND_NULL_CASE_TAC `sendf:int64` THEN
  S2N_EXTENSION_SEND_NULL_CASE_TAC `conn:int64` THEN
  ASM_CASES_TAC `out:int64 = word 0` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `out:int64 = word 0`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    REWRITE_TAC[] THEN
    S2N_EXTENSION_SEND_MAIN_TAC S2N_EXTENSION_SEND_NULL_OUT_TAC;
    S2N_EXTENSION_SEND_NONNULL_TAC `out:int64` THEN
    S2N_EXTENSION_SEND_MAIN_TAC S2N_EXTENSION_SEND_WRITE_TAC]);;
