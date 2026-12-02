(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_extension_send_gen_spec.ml: the statement of *)
(* s2n_extension_send with the generalized contracts of its callbacks, and   *)
(* the lifting lemma of the send contract. The proof is that of              *)
(* s2n_extension_send_proof.ml (its helpers are copied here with the prefix  *)
(* S2N_ESG_), for pointers that are not NULL and data that fit: the writing  *)
(* of the extension from 0x4522c to the return is the lemma S2N_ESG_WRITE,   *)
(* with the call of the send callback through its generalized contract,      *)
(* whose frame has the owned regions of the allocator, with the tactics of  *)
(* utils/alloc_call.ml (copied from s2n_server_key_share_send_proof.ml with  *)
(* the prefix S2N_ESGA_): the snapshot of the allocator's state is carried   *)
(* to the call, the frame of the goal is restarted after it, and the facts   *)
(* about the memory outside the regions are carried across it. The callback  *)
(* succeeds with some data d of its relation D, or fails, which is split on  *)
(* right after the call. The bytes of the connection are those of            *)
(* s2n_extension_send_proof.ml with the kex_params put into the base cc.     *)
(*                                                                           *)
(* The proof is that of the statement with the keeping contract of the send *)
(* callback (S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT): the *)
(* contents of AWS-LC's region, which the code of s2n_extension_send and the *)
(* callees other than the send callback do not write, are carried to the    *)
(* end, through the call of the send callback by its contract; the statement *)
(* with the generalized contract follows from it for the decoder \m. T.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ESG_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas about numbers, words and bytes: a sum of cursors, the reservation  *)
(* in the frame, the flags byte after the AND, the high water mark, the      *)
(* bytes of an extension from its parts.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_APPEND = prove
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

let S2N_ESG_RESERVATION_NONZERO = prove
 (`!sp:int64. 336 <= val sp
              ==> ~(word_add (word_sub sp (word 80)) (word 64) = word 0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (word_sub sp (word 80)) (word 64):int64 =
                word_sub sp (word 16)` SUBST1_TAC THENL
   [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `336 <= n ==> 16 <= n`] THEN ASM_ARITH_TAC);;

let S2N_ESG_VAL_ADD = prove
 (`!(w:int32) k.
     val w + k < 2 EXP 32 ==> val(word_add w (word k)) = val w + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_ESG_VAL_MAX = prove
 (`!(h:int32) n.
     n < 2 EXP 32 ==> val(word(MAX (val h) n):int32) = MAX (val h) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32; MAX] THEN ASM_ARITH_TAC);;

let S2N_ESG_FLAGS = prove
 (`!f:byte.
     word_zx (word_zx (word_zx (word_and
       (word_zx (word_zx (word_zx f:int32):int64):int32)
       (word 4294967291)):int64):int32):byte = word_and f (word 251)`,
  CONV_TAC WORD_BLAST);;

let S2N_ESG_EXTENSION_BYTES = prove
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
                     `2 + LENGTH(d:byte list)`] S2N_ESG_APPEND] THEN
  REWRITE_TAC[SPECL [`2`; `word_add (word_add (a:int64) (word w0)) (word 2)`;
                     `LENGTH(d:byte list)`] S2N_ESG_APPEND] THEN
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

let S2N_ESG_INDEX_BOUND = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; LT_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_0; LT_SUC]);;

let S2N_ESG_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_ESG_ID_LT = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21 <=>
       MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_ESG_INDEX_BOUND) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_ESG_ID_LE = prove
 (`!t. s2n_extension_id_gcc13_O2 t <= 21`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_ESG_INDEX_LE) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESG_ID_21 = prove
 (`!t. s2n_extension_id_gcc13_O2 t = 21 <=>
       ~MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_ESG_ID_LT] THEN
  MP_TAC(SPEC `t:int16` S2N_ESG_ID_LE) THEN ARITH_TAC);;

let S2N_ESG_IDS_LARGE = prove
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

let S2N_ESG_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_ESG_ZX_CONV =
  SIMP_CONV[S2N_ESG_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_ESG_HI59 = prove
 (`!w:int32.
     (&(val w) - &59:int = &(val(word_sub w (word 59))) /\
      ~(val(word_sub w (word 59)) = 0)) <=> 59 < val w`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC);;

let S2N_ESG_VAL16 = prove
 (`!y:int16. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_ESG_VAL8 = prove
 (`!y:byte. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_ESG_EQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> (val(word_sub (word c) (word_zx y):int32) = 0 <=> val y = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_ESG_VAL16; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_ESG_NE = prove
 (`!n c. c < 60 /\ ~(n < 60) ==> ~(n = c)`,
  ARITH_TAC);;

let S2N_ESG_WEQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> ((y = word c <=> val y = c) /\ (word c = y <=> val y = c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let S2N_ESG_BYTE_ZX = prove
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

let S2N_ESG_ID21 = prove
 (`!n. n < 22
       ==> (val(word_sub (word_zx (word n:int64):int32) (word 21)) = 0 <=>
            n = 21)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV));;

let S2N_ESG_SX = prove
 (`!y:int16. word_sx(word_zx y:int32):int64 = word_zx y`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_ESG_TABLE_ADDR = prove
 (`!pc (iana:int16).
     word_add (word_add (word pc) (word data_s2n_extension_ianas_to_ids))
      (word_sx (word_zx (word_zx (word_zx iana:int32):int64):int32):int64) =
     word(pc + data_s2n_extension_ianas_to_ids + val iana)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV S2N_ESG_ZX_CONV) THEN
  REWRITE_TAC[S2N_ESG_SX] THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_ESG_VERSION_CONV =
  S2N_ESG_ZX_CONV THENC
  REWRITE_CONV[S2N_WORD_HI_LEMMA; S2N_ESG_VAL8;
               S2N_ESG_VAL16];;

(* ------------------------------------------------------------------------- *)
(* The bitmaps of the requests: the byte id DIV 8 and the bit id MOD 8 as    *)
(* the code computes them (UBFX, AND, LSL, ASR), a region of 3 bytes as its  *)
(* parts below, at and above the byte k, the test of the bit of a request    *)
(* received and the setting of the bit of a request sent.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_INDEX = prove
 (`!n. n < 21
       ==> word_subword (word n:int64) (3,5):int64 = word(n DIV 8) /\
           word_jshl (word 1:int32)
            (word_zx (word_zx (word_and (word_zx (word n:int64):int32)
                                         (word 7)):int64):int32) =
           word(2 EXP (n MOD 8))`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_ESG_INDEX2 = prove
 (`!n. n < 21
       ==> word_and (word_zx (word n:int64):int32) (word 7) = word(n MOD 8)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_ESG_BYTES3 = prove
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

let S2N_ESG_VAL_OR_POW2 = prove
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

let S2N_ESG_SPLIT_TAC =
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

let S2N_ESG_RECEIVED = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (ODD((lo + 2 EXP (8 * (id DIV 8)) * val b +
               2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id) <=>
          bit (id MOD 8) b)`,
  REPEAT GEN_TAC THEN S2N_ESG_SPLIT_TAC THEN
  REWRITE_TAC[BIT_VAL; ODD_ADD; ODD_MULT; ODD_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> ~(8 - j = 0)`] THEN
  REWRITE_TAC[ARITH]);;

let S2N_ESG_MARK = prove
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
  DISCH_TAC THEN ASM_SIMP_TAC[S2N_ESG_VAL_OR_POW2] THEN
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

let S2N_ESG_NEWBYTE = prove
 (`!(b:byte) j. j < 8
     ==> word_zx (word_zx (word_zx (word_or
           (word_zx (word_zx (word(2 EXP j):int32):int64):int32)
           (word_zx (word_zx (word_zx b:int32):int64):int32)):int64):int32)
         :byte =
         word_or b (word(2 EXP j))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_ESG_ZX_CONV) THEN
  REWRITE_TAC[WORD_ZX_OR] THEN
  CONV_TAC(LAND_CONV S2N_ESG_ZX_CONV) THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_OR_SYM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN TRANS_TAC LTE_TRANS `2 EXP 8` THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;

let S2N_ESG_RBIT = prove
 (`!(b:byte) j. j < 8
     ==> (bit 0 (word_zx (word_zx (word_jshr
            (word_zx (word_zx (word_zx b:int32):int64):int32)
            (word_zx (word_zx (word j:int32):int64):int32)):int64):int32) <=>
          bit j b)`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_ESG_ZX_CONV) THEN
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

let S2N_ESG_BYTES16 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 16)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 2 <= n ==> MIN (n - k) 2 = 2`]);;

let S2N_ESG_ENTRIES =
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
                    S2N_ESG_BYTES16 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV addr_conv)) th4 in
  let k = dest_small_numeral n / 2 in
  GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--(k - 1)))));;

let s2n_extension_send_entries =
  map (dest_small_numeral o rand)
      (dest_list(rhs(concl s2n_supported_extensions_gcc13_O2)));;

let S2N_ESG_SMALL f =
  let ytm = `val(iana:int16)` in
  let bound = mk_neg(mk_binop `(<):num->num->bool` ytm `60`) in
  let small = filter (fun c -> c < 60) s2n_extension_send_entries in
  FIRST_ASSUM(fun bth ->
    if concl bth = bound then
      f (map (fun c ->
           let ctm = mk_small_numeral c in
           MP (SPECL [ytm; ctm] S2N_ESG_NE)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` ctm `60`))) bth))
         small)
    else NO_TAC);;

let S2N_ESG_COND_CONV =
  SIMP_CONV[S2N_ESG_ZX_GEN; WORD_ZX_TRIVIAL;
            S2N_ESG_EQ;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_ESG_LOOP_PC_TAC =
  let ytm = `val(iana:int16)` in
  let is_case t =
    (is_eq t && lhand t = ytm) ||
    (is_neg t && is_eq(dest_neg t) && lhand(dest_neg t) = ytm) in
  S2N_ESG_SMALL (fun ths ->
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let cases = filter (is_case o concl) (map snd asl) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (S2N_ESG_COND_CONV THENC
            REWRITE_CONV (ths @ cases))) th)
        else failwith "the PC")));;

(* The steps from the comparison with the entry i at step k = 20 + 6 i:     *)
(* found_tac i after the test of the response flag when found, notfound_tac *)
(* at the error report after the last entry                                  *)

let S2N_ESG_LOOP_TAC found_tac notfound_tac =
  let ytm = `val(iana:int16)`
  and entries = s2n_extension_send_entries
  and ex = S2N_ESG_GCC13_O2_EXEC in
  let last = length entries - 1
  and branch = S2N_ESG_LOOP_PC_TAC in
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

let S2N_ESG_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_ESG_STATE_NUM";;

let S2N_ESG_STEPS_TAC n =
  W(fun g -> let k = S2N_ESG_STATE_NUM g in
             ARM_STEPS_TAC S2N_ESG_GCC13_O2_EXEC
              ((k + 1)--(k + n)));;

let S2N_ESG_NEXT_TAC f =
  W(fun g -> f (S2N_ESG_STATE_NUM g + 1));;

let S2N_ESG_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_ESG_PC_BIT_TAC =
  S2N_ESG_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_ESG_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ESG_GCC13_O2_EXEC, th);;

let S2N_ESG_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_ESG_GCC13_O2_EXEC;;

let S2N_ESG_RUN_TAC =
  S2N_RUN_TAC (S2N_ESG_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_ESG_CS [`pc:num`; `read X30 s`] k)]);;

(* The 16-bit type in W1 at the call of s2n_stuffer_write_uint16 at step k  *)

let S2N_ESG_U16_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
                 `read (W1 :> bottom_16) s = iana`)
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottomhalf;
                READ_SUBWORD; DIMINDEX_16] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST;
    ALL_TAC];;

let S2N_ESG_W16_CALL k =
  S2N_ESG_U16_TAC k THEN
  S2N_ESG_SIM
   S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`; `iana:int16`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_ESG_W16_NULL_CALL k =
  S2N_ESG_U16_TAC k THEN
  S2N_ESG_SIM
   S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`word 0:int64`; `iana:int16`;
    `read (memory :> bytes64 (word 0)) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 8))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 28))) s`;
    `read (memory :> bytes32 (word_add (word 0) (word 32))) s`;
    `read (memory :> bytes8 (word_add (word 0) (word 36))) s`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_ESG_R16_CALL k =
  S2N_ESG_SIM
   S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`out:int64`;
    `word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `bdata:int64`; `bsize:int32`; `wc2:int32`;
    `word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32`; `fl:byte`;
    `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   k;;

(* s2n_stuffer_write_vector_size for a reservation of 2 bytes               *)

let S2N_ESG_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 2:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 2:byte) = 2 /\ ~(word 2:byte = word 0) /\
                   (4 < 2 <=> F) /\ 2 EXP (8 * 2) = 65536`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

let S2N_ESG_WVS_CALL k =
  S2N_ESG_SIM S2N_ESG_VECTOR_SIZE
   [`word_add (word_sub stackpointer (word 80)) (word 64):int64`;
    `out:int64`; `wc2:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`;
    `wc6:int32`; `hwm6:int32`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* A W0 result of a callback as the low half of X0, for the tests of it     *)

let S2N_ESG_W0_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_ESG_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_ESG_GCC13_O2_EXEC in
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
  S2N_ESG_W0_TAC;;

let S2N_ESG_ABBREV_READ_TAC name ctm =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                   (match lhand(concl th) with
                      Comb(Comb(Const("read",_),c),_) -> c = ctm
                    | _ -> false)) asl) in
    let v = rhs(concl th) in
    ABBREV_TAC(mk_eq(mk_var(name,type_of v),v)));;

(* Expand the abbreviation of the variable name (whose assumption t = name  *)
(* has no read in t)                                                         *)

let S2N_ESG_EXPAND_TAC name =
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

let S2N_ESG_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_ESG_FRAME_TAC =
  S2N_ESG_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_ESG_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN S2N_ESG_FRAME_TAC;;

let S2N_ESG_FINISH_TAC =
  S2N_ESG_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_ESG_MAIN_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_ESG_FRAME_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_ESG_RUN0_TAC =
  S2N_RUN_TAC (S2N_ESG_GCC13_O2_EXEC, []);;

(* The success of the writing: the postcondition from the facts            *)

let S2N_ESG_SUCCESS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_ESG_FLAGS] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC];;

(* Facts that slow down the later steps: the arithmetic with MAX and        *)
(* subtraction (in the nonoverlapping proofs of the stores), and those about *)
(* the whole connection or its bitmaps (split by the store into them)       *)

let S2N_ESG_DROP_ARITH_TAC =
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

let S2N_ESG_DROP_CONN_TAC =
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

let S2N_ESG_BM_PRE_TAC k =
  let ktm = mk_small_numeral k in
  FIRST_ASSUM(fun th -> if concl th = mk_eq(`id DIV 8`, ktm)
     then RULE_ASSUM_TAC(fun th' -> if th' = th then th'
                                    else REWRITE_RULE[th] th')
     else NO_TAC) THEN
  MP_TAC(SPECL [`word_add conn (word 80):int64`; ktm; `s33:armstate`]
               S2N_ESG_BYTES3) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_ESG_DROP_CONN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]);;

let S2N_ESG_BM_ABBREV_TAC k =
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

let S2N_ESG_BM_FINAL_TAC k =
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
                 S2N_ESG_BYTES3) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
    DISCH_THEN(SUBST1_TAC o
      CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_ESG_NEWBYTE] THEN
    MP_TAC(SPECL [`lo:num`; `bb:byte`; `hi:num`; `id:num`]
                 S2N_ESG_MARK) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN ACCEPT_TAC);;

let S2N_ESG_BM_CASE_TAC k =
  S2N_ESG_BM_PRE_TAC k THEN S2N_ESG_BM_ABBREV_TAC k THEN
  ARM_STEPS_TAC S2N_ESG_GCC13_O2_EXEC (34--36) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 1)) (word 80))`)) (concl th) ||
       can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 2)) (word 80))`)) (concl th)
    then CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
    else th) THEN
  S2N_ESG_RUN0_TAC THEN S2N_ESG_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_ESG_FLAGS] THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         S2N_ESG_BM_FINAL_TAC k];;

(* ------------------------------------------------------------------------- *)
(* The connection with the stuffer handshake.io as the output: the bytes of  *)
(* the connection below and above the 9 bytes of the write cursor, the high  *)
(* water mark and the flags of the stuffer, and the connection from these    *)
(* parts and the fields (s2n_extension_send_io_gcc13_O2).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_VAL_BYTES = prove
 (`(!(a:int64) s. val(read (memory :> bytes32 a) s) =
                  read (memory :> bytes(a,4)) s) /\
   (!(a:int64) s. val(read (memory :> bytes8 a) s) =
                  read (memory :> bytes(a,1)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; BYTES8_WBYTES;
              VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ESG_PUT9 = prove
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
  THEN REWRITE_TAC[S2N_ESG_VAL_BYTES] THEN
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

let S2N_ESG_IO_SPLIT = prove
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

let S2N_ESG_IO_JOIN = prove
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
  MATCH_MP_TAC S2N_ESG_PUT9 THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_SUB_CONV ORELSEC
                      NUM_LE_CONV)) THEN
  ASM_REWRITE_TAC[]);;

(* The cases of the location of the stuffer: for handshake.io (ins), the     *)
(* equation as conn + 1872 = out (so that rewriting turns the contract's     *)
(* location into T) and the separation of its 9 bytes from the parts of the  *)
(* connection; the parts at s0; and the connection at the call of the send   *)
(* callback (s17) from them.                                                 *)

let S2N_ESG_INS_TAC ins =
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

let S2N_ESG_SPLIT0_TAC ins =
  if ins then
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ESG_IO_SPLIT o
      check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `read (memory :> bytes(conn,4280)) s0`))
  else ALL_TAC;;

let S2N_ESG_CONN17_TAC ins =
  if not ins then ALL_TAC else
  SUBGOAL_THEN
   `read (memory :> bytes(conn,4280)) s17 =
    s2n_extension_send_io_gcc13_O2 T cc (word_add wc (word 4))
     (word(MAX (val(hwm:int32)) (val(wc:int32) + 4))) fl`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESG_IO_JOIN THEN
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
     [MAP_EVERY S2N_ESG_EXPAND_TAC ["wc4"; "wc2"] THEN
      CONV_TAC WORD_RULE;
      GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[]];
    ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the calls whose frame has the     *)
(* owned regions of the allocator, as adapted in                           *)
(* s2n_server_key_share_send_proof.ml (copied with the prefix S2N_ESGA_).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGA_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_ESGA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_ESGA_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC)
    | _ -> failwith "S2N_ESGA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_ESGA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_ESGA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_ESGA_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

(* A region at an offset from a base inside one at a smaller offset from the *)
(* same base, by the arithmetic of the numeric facts (as for the regions of  *)
(* the stuffer's data after the write cursors)                               *)

let S2N_ESGA_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_ESGA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_ESGA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_ESGA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ESGA_CONTAINED_TAC ORELSE
     S2N_ESGA_CONTAINED_DATA_TAC ORELSE S2N_ESGA_CONTAINED_ADD_TAC) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_ESGA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ESGA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ESGA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ESGA_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_ESGA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ESGA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGA_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ESGA_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_ESGA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ESGA_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_ESGA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ESGA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ESGA_FINAL_TAC sv =
  S2N_ESGA_IDEMPOT_TAC THEN S2N_ESGA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_ESGA_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_ESGA_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_ESGA_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_ESGA_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_ESGA_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_ESGA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ESGA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ESGA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ESGA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ESGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_ESGA_PLAIN_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_ESGA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ESGA_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ESGA_PLAIN_SUBSUMED_TAC;;


(* ------------------------------------------------------------------------- *)
(* The kex_params of the connection from its bytes, and the setup of the     *)
(* writing lemma: the generalized contract of the send callback unfolded and *)
(* labelled "send".                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_KEX_READ = prove
 (`!(conn:int64) ins cc0 kx wc hwm fl s.
     kx < 2 EXP (8 * 440) /\
     read (memory :> bytes(conn,4280)) s =
     s2n_extension_send_io_gcc13_O2 ins
      (s2n_extension_send_put_gcc13_O2 cc0 592 440 kx) wc hwm fl
     ==> read (memory :> bytes(word_add conn (word 592),440)) s = kx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ins:bool`; `s2n_extension_send_put_gcc13_O2 cc0 592 440 kx`;
                 `wc:int32`; `hwm:int32`; `fl:byte`; `592`; `440`]
                S2N_EXTENSION_SEND_IO_BYTES) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_SEND_PUT_BYTES] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[s2n_extension_send_bytes_gcc13_O2] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let S2N_ESG_KEX0_TAC ins =
  MP_TAC(SPECL [`conn:int64`; (if ins then `T` else `F`); `cc0:num`; `kx:num`;
                `wc:int32`; `hwm:int32`; `fl:byte`; `s0:armstate`]
               S2N_ESG_KEX_READ) THEN
  ASM_REWRITE_TAC[] THEN
  (if ins then ALL_TAC else REWRITE_TAC[s2n_extension_send_io_gcc13_O2]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The blocks whose contents are carried are in the owned regions, and the  *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_ESG_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_ESG_SNAP0_TAC =
  S2N_ESGA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_ESG_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_ESG_WRITE_SETUP_TAC =
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `iana:int16`; `resp:byte`; `sendf:int64`; `cc0:num`; `kx:num`; `snt:num`;
    `P:num->bool`; `Q:num->bool`; `l:num`; `D:byte list->bool`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
    `pc:num`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
    `ka:int64`; `kl:num`; `ko:num->K`; `mka:num`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ra:int64`; `x19:int64`; `x20:int64`; `x21:int64`; `x22:int64`;
    `x23:int64`; `x29:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_esg_conn_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let isg t = can (find_term (fun x -> match x with
        Const("s2n_extension_send_send_kcontract_gcc13_O2",_) -> true
      | _ -> false)) (concl t) in
    let gs = filter isg ths and rest = filter (not o isg) ths in
    MAP_EVERY ASSUME_TAC rest THEN
    MAP_EVERY (fun t -> LABEL_TAC "send"
      (REWRITE_RULE[s2n_extension_send_send_kcontract_gcc13_O2] t)) gs) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The writing of the extension, from the reload of the type at 0x4522c (as  *)
(* the main proof reaches it, with the id of the extension in x19, the       *)
(* pointers in x20 to x22, the reservation at sp + 64 and the saved          *)
(* registers in the frame) to the return of s2n_extension_send, for data     *)
(* that fit, with the keeping contract of the send callback: the contents    *)
(* mka of AWS-LC's region at the start keep their value of ko.               *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_WRITE_STMT =
 `!ext conn out ins iana resp sendf cc0 kx snt P Q l D bdata bsize rc wc hwm
   fl h blocks cont pc stackpointer tga mmf msf tlsb ea el ev xa xl xv dv ka kl
   (ko:num->K) mka regions align (heap_repr:H->armstate->bool) live alloc free
   ra x19 x20 x21 x22 x23 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 336 <= val stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_send_send_kcontract_gcc13_O2 sendf 65536 pc
      tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live
      ins conn cc0 P Q l D /\
     (!x. P x ==> Q x) /\ P kx /\ kx < 2 EXP (8 * 440) /\
     MEM iana s2n_supported_extensions_gcc13_O2 /\
     ~(conn = word 0) /\ ~(out = word 0) /\ ~(bdata = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val wc + 4 + l <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     (if ins then out = word_add conn (word s2n_connection__handshake__io)
      else nonoverlapping (out,40) (conn,s2n_connection_size)) /\
     ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word 65616),65616;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65616),65616))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl;
       tlsb,libs2n_tls_size; ka,kl; ext,40; conn,s2n_connection_size;
       out,40; bdata,val bsize] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el; xa,xl; ka,kl;
       ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size; out,40; bdata,val bsize] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40] /\
     ALL (nonoverlapping (out,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       xa,xl; ext,40; conn,s2n_connection_size]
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
               s2n_esg_conn_gcc13_O2 ins cc0 kx wc hwm fl /\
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
               read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size))
                    s = dv /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv /\
               read (memory :> bytes(ka,kl)) s = mka /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X22 s = x22 /\ read X23 s = x23 /\ read X29 s = x29 /\
               read X30 s = ra /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h'))) /\
               (?kx'. read (memory :> bytes(word_add conn (word 592),440)) s =
                      kx' /\ Q kx') /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     ko m' = ko mka) /\
               (if 2 EXP 16 <= l then read X0 s = word 0xffffffff
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 28))) s =
                  word_add wc (word(4 + l)) /\
                  read (memory :> bytes32(word_add out (word 32))) s =
                  word(MAX (val hwm) (val wc + 4 + l)) /\
                  (?d. D d /\ LENGTH d = l /\
                       read (memory :> bytelist(word_add bdata (word(val wc)),
                                                4 + l)) s =
                       tls_extension(iana,d)) /\
                  read (memory :> bytes(word_add conn (word 80),3)) s =
                  (if bit 0 resp then snt
                   else s2n_extension_send_mark_gcc13_O2 snt
                         (s2n_extension_id_gcc13_O2 iana)) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X22; X23; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 65616),
                                      65616);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add out (word 28),9);
                      memory :> bytes(word_add conn (word 80),3);
                      memory :> bytes(word_add conn (word 592),440);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;
(* ------------------------------------------------------------------------- *)
(* The end of a path of the writing lemma: the frame (with the owned regions *)
(* of the allocator) and the snapshot at the final state, then the ghosts of *)
(* the allocator, the kex_params and AWS-LC's region, then the rest of the   *)
(* postcondition.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_GHOST_POST_TAC =
  W(fun (asl,w) ->
    let s = rand(lhand(hd(conjuncts w))) in
    let hths = filter (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s') -> s' = s | _ -> false) asl in
    let kths = filter (fun (_,th) -> is_eq(concl th) &&
        lhand(concl th) = mk_comb(`read (memory :> bytes(word_add conn
                                     (word 592),440)):armstate->num`,s)) asl in
    let mths = filter (fun (_,th) -> is_eq(concl th) &&
        lhand(concl th) = mk_comb(`read (memory :> bytes(ka:int64,kl:num)):
                                     armstate->num`,s)) asl in
    (match hths with
       (_,hth)::_ ->
         let hv = rand(rator(concl hth)) in
         RULE_ASSUM_TAC(fun th -> th) THEN
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?h'. (heap_repr:H->armstate->bool) h' (s:armstate) /\
                 (!b. MEM b ((live:H->(int64#num)list) h) ==>
                      MEM b (live h'))`)
         ASSUME_TAC THENL
          [EXISTS_TAC hv THEN ASM_REWRITE_TAC[] THEN
           TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REWRITE_TAC[];
           ALL_TAC]
     | [] -> ALL_TAC) THEN
    (match kths with
       (_,kth)::_ ->
         let kv = rand(concl kth) in
         SUBGOAL_THEN (subst [kv,`kk:num`; s,`s:armstate`]
           `?kx'. read (memory :> bytes(word_add (conn:int64) (word 592),440))
                       (s:armstate) = kx' /\ (Q:num->bool) kx'`)
         ASSUME_TAC THENL
          [EXISTS_TAC kv THEN ASM_REWRITE_TAC[] THEN
           FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
                  FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
           ALL_TAC]
     | [] -> ALL_TAC) THEN
    (match mths with
       (_,mth)::_ ->
         let mv = rand(concl mth) in
         SUBGOAL_THEN (subst [s,`s:armstate`]
           `?m'. read (memory :> bytes(ka:int64,kl:num)) (s:armstate) = m' /\
                 (ko:num->K) m' = ko mka`)
         ASSUME_TAC THENL
          [EXISTS_TAC mv THEN ASM_REWRITE_TAC[]; ALL_TAC]
     | [] -> ALL_TAC)) THEN
  ASM_REWRITE_TAC[];;

let S2N_ESG_AFINAL_TAC =
  W(fun (asl,w) -> S2N_ESGA_FINAL_TAC (rand w)) THEN
  S2N_ESG_GHOST_POST_TAC THEN REWRITE_TAC[COND_ID];;

let S2N_ESG_AFINISH_TAC =
  S2N_ESG_AFINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

(* The success of the callback with the data d of length l: the flags, the  *)
(* write of the length, the test of the response flag and the bitmap        *)

let S2N_ESG_SUCCESS_POST_TAC =
  W(fun (asl,w) ->
    if is_cond w then
      let c = lhand(rator w) in
      SUBGOAL_THEN (mk_neg c) (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC]
    else ALL_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
         EXISTS_TAC `d:byte list` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN EXISTS_TAC `d:byte list` THEN ASM_REWRITE_TAC[] THEN
         NO_TAC;
         DISJ1_TAC THEN REPEAT CONJ_TAC THEN
         FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
                EXISTS_TAC `d:byte list` THEN ASM_REWRITE_TAC[] THEN NO_TAC];
         ALL_TAC];;

let S2N_ESG_OK_TAC bitmap_tac =
  let ex = S2N_ESG_GCC13_O2_EXEC in
  S2N_ESG_W0_TAC THEN ARM_STEPS_TAC ex [19] THEN
  ABBREV_TAC `fl1 = read (memory :> bytes8(word_add out (word 36))) s19` THEN
  ARM_STEPS_TAC ex (20--24) THEN
  SUBGOAL_THEN
   `val(wc4:int32) + l <= val(word_add wc4 (word l):int32) /\
    val(word_add wc4 (word l):int32) <= val wc4 + l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`wc4:int32`; `l:num`] S2N_ESG_VAL_ADD) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `wc6 = word_add wc4 (word l):int32` THEN
  SUBGOAL_THEN
   `MAX (val(hwm4:int32)) (val(wc4:int32) + l) <=
    val(word(MAX (val hwm4) (val wc4 + l)):int32) /\
    val(word(MAX (val hwm4) (val wc4 + l)):int32) <=
    MAX (val hwm4) (val wc4 + l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`hwm4:int32`; `val(wc4:int32) + l`] S2N_ESG_VAL_MAX) THEN
    ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `hwm6 = word(MAX (val(hwm4:int32)) (val(wc4:int32) + l)):int32`
  THEN
  SUBGOAL_THEN
   `val(wc6:int32) <= val(hwm6:int32) /\ val hwm6 <= val(bsize:int32) /\
    ~(val wc6 < val(wc2:int32) + 2) /\ ~(val wc2 < val(rc:int32))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(hwm6:int32) <= MAX (val(hwm4:int32)) (val(wc4:int32) + l)`;
      `MAX (val(hwm4:int32)) (val(wc4:int32) + l) <= val(hwm6:int32)`] THEN
    REWRITE_TAC[MAX] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `65536 <= val(wc6:int32) - val(wc2:int32) - 2` THENL
   [S2N_ESG_WVS_CALL 25 THEN S2N_ESG_RUN0_TAC THEN
    SUBGOAL_THEN `2 EXP 16 <= l` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_ESG_AFINISH_TAC;
    ALL_TAC] THEN
  S2N_ESG_WVS_CALL 25 THEN
  SUBGOAL_THEN
   `hwm6:int32 = word(MAX (val(hwm:int32)) (val(wc:int32) + 4 + l))`
  ASSUME_TAC THENL
   [S2N_ESG_EXPAND_TAC "hwm6" THEN AP_TERM_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`val(hwm4:int32) <= MAX (val(hwm:int32)) (val(wc:int32) + 4)`;
      `MAX (val(hwm:int32)) (val(wc:int32) + 4) <= val(hwm4:int32)`;
      `val(wc:int32) + 2 <= val(wc2:int32)`;
      `val(wc2:int32) <= val(wc:int32) + 2`;
      `val(wc2:int32) + 2 <= val(wc4:int32)`;
      `val(wc4:int32) <= val(wc2:int32) + 2`] THEN
    REWRITE_TAC[MAX] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 EXP 16 <= l) /\ val(wc6:int32) - val(wc2:int32) - 2 = l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(65536 <= val(wc6:int32) - val(wc2:int32) - 2)`;
      `val(wc2:int32) + 2 <= val(wc4:int32)`;
      `val(wc4:int32) <= val(wc2:int32) + 2`;
      `val(wc4:int32) + l <= val(wc6:int32)`;
      `val(wc6:int32) <= val(wc4:int32) + l`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(wc4:int32))),
                             LENGTH(d:byte list))) s25 = d`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytelist(word_add bdata (word(val(wc:int32))),
                             4 + l)) s25 =
    tls_extension(iana,d)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `LENGTH(d:byte list) = l`)) THEN
    MATCH_MP_TAC S2N_ESG_EXTENSION_BYTES THEN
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
  S2N_ESG_DROP_ARITH_TAC THEN
  SUBGOAL_THEN `wc6:int32 = word_add wc (word(4 + l))` ASSUME_TAC THENL
   [MAP_EVERY S2N_ESG_EXPAND_TAC ["wc6";"wc4";"wc2"] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (26--28) THEN S2N_ESG_PC_BIT_TAC THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [S2N_PC_TAC[] THEN S2N_ESG_RUN0_TAC THEN S2N_ESG_AFINAL_TAC THEN
    S2N_ESG_SUCCESS_POST_TAC;
    bitmap_tac];;

(* The bitmap of the requests sent at the end of a success (as             *)
(* S2N_ESG_BM_CASE_TAC, with the final state of the frame with the owned     *)
(* regions)                                                                  *)

let S2N_ESG_GBM_CASE_TAC k =
  S2N_ESG_BM_PRE_TAC k THEN S2N_ESG_BM_ABBREV_TAC k THEN
  ARM_STEPS_TAC S2N_ESG_GCC13_O2_EXEC (34--36) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 1)) (word 80))`)) (concl th) ||
       can (find_term ((=)
         `bytes8 (word_add (word_add conn (word 2)) (word 80))`)) (concl th)
    then CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
    else th) THEN
  S2N_ESG_RUN0_TAC THEN S2N_ESG_AFINAL_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
         DISJ1_TAC THEN REPEAT CONJ_TAC THEN
         FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
                EXISTS_TAC `d:byte list` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
                S2N_ESG_BM_FINAL_TAC k]];;

(* The connection at the call of the send callback, for handshake.io        *)

let S2N_ESG_GCONN17_TAC ins =
  if not ins then ALL_TAC else
  SUBGOAL_THEN
   `read (memory :> bytes(conn,4280)) s17 =
    s2n_extension_send_io_gcc13_O2 T cc wc4 hwm4 fl`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ESG_IO_JOIN THEN
    SUBGOAL_THEN
     `word_add conn (word 1900):int64 = word_add out (word 28) /\
      word_add conn (word 1904):int64 = word_add out (word 32) /\
      word_add conn (word 1908):int64 = word_add out (word 36)`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `word_add conn (word 1872) = out:int64`)) THEN
      REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The call of the send callback through its keeping contract, at step 18,  *)
(* split on its outcome                                                      *)

let S2N_ESG_SEND_CALL_TAC ins =
  REMOVE_THEN "send" (fun th ->
    let th' = REWRITE_RULE(if ins then [s2n_esg_conn_gcc13_O2]
                           else [s2n_esg_conn_gcc13_O2;
                                 s2n_extension_send_io_gcc13_O2]) th in
    S2N_ESGA_SUB_TAC (S2N_ESG_GCC13_O2_EXEC, th')
     [`out:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc4:int32`;
      `hwm4:int32`; `fl:byte`; `kx:num`; `h:H`; `blocks:(int64#num)list`;
      `cont:int64#num->num`; `mka:num`; `read X30 s`; `read SP s`] 18 THEN
    LABEL_TAC "send" th);;

let S2N_ESG_FAIL_TAC =
  S2N_ESG_W0_TAC THEN S2N_ESG_RUN0_TAC THEN S2N_ESG_AFINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The writing lemma.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_WRITE = prove
 (S2N_ESG_WRITE_STMT,
  let ex = S2N_ESG_GCC13_O2_EXEC in
  let bitmap_tac =
    S2N_PC_TAC[] THEN ARM_STEPS_TAC ex (29--33) THEN
    SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_ESG_ID_LT]; ALL_TAC] THEN
    ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
    FIRST_ASSUM(fun th -> if concl th = `id < 21` then
       RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ESG_INDEX th])
       else NO_TAC) THEN
    SUBGOAL_THEN `id DIV 8 = 0 \/ id DIV 8 = 1 \/ id DIV 8 = 2` MP_TAC THENL
     [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [S2N_ESG_GBM_CASE_TAC 0; S2N_ESG_GBM_CASE_TAC 1;
      S2N_ESG_GBM_CASE_TAC 2] in
  let write_path_tac ins =
    SUBGOAL_THEN `~(val(out:int64) = 0) /\ ~(val(conn:int64) = 0)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `val(wc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_ESG_RESERVATION_NONZERO) THEN
    MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + 2)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_ESG_SNAP0_TAC THEN
    S2N_ESG_KEX0_TAC ins THEN
    S2N_ESG_SPLIT0_TAC ins THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ESG_U16_TAC 4 THEN
    S2N_ESG_SIM
     S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`out:int64`; `iana:int16`; `bdata:int64`; `bsize:int32`; `wc:int32`;
      `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 4 THEN
    TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
          REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`] o
          check (is_cond o concl))) THEN
    ARM_STEPS_TAC ex (5--11) THEN
    SUBGOAL_THEN `val(wc:int32) + 2 <= val(word_add wc (word 2):int32) /\
                  val(word_add wc (word 2):int32) <= val(wc:int32) + 2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc:int32`; `2`] S2N_ESG_VAL_ADD) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `wc2 = word_add wc (word 2):int32` THEN
    SUBGOAL_THEN
     `val(wc2:int32) <= val(bsize:int32) /\ ~(val bsize < val wc2 + 2)`
    STRIP_ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_ESG_R16_CALL 12 THEN ARM_STEPS_TAC ex (13--17) THEN
    SUBGOAL_THEN
     `val(wc2:int32) + 2 <= val(word_add wc2 (word 2):int32) /\
      val(word_add wc2 (word 2):int32) <= val(wc2:int32) + 2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`wc2:int32`; `2`] S2N_ESG_VAL_ADD) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `wc4 = word_add wc2 (word 2):int32` THEN
    S2N_ESG_ABBREV_READ_TAC "hwm4"
     `memory :> bytes32 (word_add out (word 32))` THEN
    SUBGOAL_THEN
     `MAX (val(hwm:int32)) (val(wc:int32) + 4) <= val(hwm4:int32) /\
      val hwm4 <= MAX (val hwm) (val wc + 4)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hwm4" THEN
      W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
         S2N_ESG_VAL_MAX (rand(lhand w)))) THEN
      ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`hwm:int32`; `val(wc:int32) + 2`]
        S2N_ESG_VAL_MAX) THEN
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
    SUBGOAL_THEN `val(wc4:int32) + l <= val(bsize:int32)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_ESG_GCONN17_TAC ins THEN
    S2N_ESG_SEND_CALL_TAC ins THENL
     [S2N_ESG_OK_TAC bitmap_tac; S2N_ESG_FAIL_TAC] in
  S2N_ESG_WRITE_SETUP_TAC THEN
  ABBREV_TAC `cc = s2n_extension_send_put_gcc13_O2 cc0 592 440 kx` THEN
  ASM_CASES_TAC `ins:bool` THENL
   [S2N_ESG_INS_TAC true THEN
    SUBGOAL_THEN `nonoverlapping (out:int64,40) (word_add conn (word 592),440)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `word_add conn (word 1872) = out:int64`)) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    write_path_tac true;
    S2N_ESG_INS_TAC false THEN write_path_tac false]);;
(* ------------------------------------------------------------------------- *)
(* The main theorem: the preservation of the callee-saved registers for the  *)
(* frame with the owned regions, and the ends of the paths with its final    *)
(* state.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_APRESERVE_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23`;;

let S2N_ESG_AMAIN_FINISH_TAC =
  S2N_ESG_AFINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The test of the request received for a response, at 45210: the 3 bytes   *)
(* rcv of the bitmap as the parts below, at and above the byte id DIV 8 (a  *)
(* load only, so with a symbolic id), and the bit of the byte as the bit id  *)
(* of rcv.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_RCV_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`word_add conn (word 83):int64`; `id DIV 8`; s]
                 S2N_ESG_BYTES3) THEN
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

let S2N_ESG_RCV_PC_TAC =
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `rcv:num` &&
                           not(can (find_term ((=) `memory`)) (concl th)) then
    FIRST_ASSUM(fun bth -> if concl bth = `rlo < 2 EXP (8 * id DIV 8)` then
      let rth = MP (SPECL [`rlo:num`; `rb:byte`; `rhi:num`; `id:num`]
                          S2N_ESG_RECEIVED) bth in
      let rth' = REWRITE_RULE[th] rth in
      S2N_ESG_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_ESG_RBIT (ASSUME `id MOD 8 < 8`);
                     GSYM rth'])
    else NO_TAC) else NO_TAC);;

let S2N_ESG_RESP_TAC =
  S2N_PC_TAC[] THEN S2N_ESG_STEPS_TAC 3 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ESG_INDEX th;
                                 MATCH_MP S2N_ESG_INDEX2 th])
     else NO_TAC) THEN
  S2N_ESG_RCV_PRE_TAC THEN
  S2N_ESG_STEPS_TAC 3 THEN S2N_ESG_RCV_PC_TAC THEN
  ASM_CASES_TAC `ODD(rcv DIV 2 EXP id)` THENL
   [S2N_PC_TAC[];
    S2N_PC_TAC[] THEN S2N_ESG_RUN_TAC THEN
    S2N_ESG_AMAIN_FINISH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The endings at 0x4522c: the writing lemma for an out that is not NULL     *)
(* (with its postcondition rewritten by the case facts of the response flag  *)
(* and the abbreviation of the id, as the goal is), or the error of          *)
(* s2n_stuffer_write_uint16 for a NULL out.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_NORM_POST_TAC =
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

let S2N_ESG_WRITE_TAC =
  S2N_ESG_NEXT_TAC(fun n ->
    S2N_ESGA_SUB_TAC (S2N_ESG_GCC13_O2_EXEC,
                      REWRITE_RULE[s2n_esg_conn_gcc13_O2] S2N_ESG_WRITE)
     [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`; `iana:int16`;
      `resp:byte`; `sendf:int64`; `cc:num`; `kx:num`; `snt:num`;
      `P:num->bool`; `Q:num->bool`; `l:num`; `D:byte list->bool`;
      `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
      `fl:byte`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
      `pc:num`; `stackpointer:int64`; `tga:int64`; `mmf:int64`; `msf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`; `xl:num`;
      `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`; `mka:num`;
      `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`;
      `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
      `x21_init:int64`; `x22_init:int64`; `x23_init:int64`;
      `x29_init:int64`] n) THEN
  S2N_ESG_NORM_POST_TAC THEN S2N_ESG_AMAIN_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* From the test of the minimum version at 451c4 to the end, and from the    *)
(* test of the response flag (with the id in x19) to the end.                *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_VERSION_TAC ending =
  S2N_ESG_STEPS_TAC 4 THEN
  S2N_ESG_PC_CONV_TAC S2N_ESG_VERSION_CONV THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
   [S2N_PC_TAC[] THEN S2N_ESG_RUN_TAC THEN
    S2N_ESG_AMAIN_FINISH_TAC;
    S2N_PC_TAC[] THEN S2N_ESG_STEPS_TAC 2 THEN
    ASM_CASES_TAC `b:bool` THEN
    S2N_ESG_NEXT_TAC
     (S2N_ESG_CALLBACK_TAC "should_send"
       [`read X30 s`; `read SP s`])
    THENL
     [S2N_ESG_STEPS_TAC 1 THEN ending;
      S2N_ESG_RUN_TAC THEN S2N_ESG_AMAIN_FINISH_TAC]];;

let S2N_ESG_TAIL_TAC ending =
  S2N_ESG_PC_BIT_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_ESG_ID_LT]; ALL_TAC] THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [S2N_ESG_RESP_TAC; S2N_PC_TAC[]] THEN
  S2N_ESG_VERSION_TAC ending;;

(* ------------------------------------------------------------------------- *)
(* The computation of the id: from the table in the writable data for an     *)
(* IANA value below 60 (with the error for the id 21 of an unsupported       *)
(* type), or by the search loop (with x19 rewritten to the id of the entry   *)
(* found, and the error when none is).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_TABLE_TAC ending =
  let ex = S2N_ESG_GCC13_O2_EXEC in
  S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [20;21] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [22] THEN
  FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `s2n_extension_id_gcc13_O2`)) (concl th)
      then FIRST_ASSUM(fun bth ->
             if concl bth = `val(iana:int16) < 60`
             then ASSUME_TAC(REWRITE_RULE[GSYM S2N_ESG_TABLE_ADDR;
                                          WORD_VAL]
                   (MP (SPEC `val(iana:int16)` th) bth))
             else NO_TAC)
      else failwith "the table") THEN
  ARM_STEPS_TAC ex [23] THEN
  MP_TAC(SPEC `iana:int16` S2N_ESG_ID_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 256 /\
                s2n_extension_id_gcc13_O2 iana < 22`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_extension_id_gcc13_O2 iana <= 21` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 256` then
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_ESG_BYTE_ZX th])
    else NO_TAC) THEN
  ARM_STEPS_TAC ex [24;25] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 22` then
      S2N_ESG_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_ESG_ID21 th;
                     S2N_ESG_ID_21])
    else NO_TAC) THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THENL
   [S2N_PC_TAC[] THEN ARM_STEPS_TAC ex [26;27] THEN
    S2N_ESG_TAIL_TAC ending;
    S2N_PC_TAC[] THEN S2N_ESG_RUN_TAC THEN
    S2N_ESG_AMAIN_FINISH_TAC];;

let S2N_ESG_X19_TAC c =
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
       [ASM_SIMP_TAC[S2N_ESG_WEQ; ARITH]; ALL_TAC] THEN
      REWRITE_TAC[S2N_ESG_IDS_LARGE] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_THEN (concl th) (K ALL_TAC));;

let S2N_ESG_FOUND_TAC ending i =
  let c = el i s2n_extension_send_entries in
  SUBGOAL_THEN `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
    SIMP_TAC[S2N_ESG_WEQ; ARITH] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_ESG_X19_TAC c THEN
  S2N_ESG_TAIL_TAC ending;;

let S2N_ESG_NOTFOUND_TAC =
  SUBGOAL_THEN `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM; DE_MORGAN_THM] THEN
    SIMP_TAC[S2N_ESG_WEQ; ARITH] THEN
    S2N_ESG_SMALL ASM_REWRITE_TAC;
    ALL_TAC] THEN
  S2N_ESG_RUN_TAC THEN S2N_ESG_AMAIN_FINISH_TAC;;

let S2N_ESG_SEARCH_TAC ending =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_ESG_ENTRIES) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PC_TAC[] THEN
  S2N_ESG_LOOP_TAC (S2N_ESG_FOUND_TAC ending)
    S2N_ESG_NOTFOUND_TAC;;

(* The main path, given the NULL tests of the pointers, for an ending at     *)
(* 0x4522c                                                                   *)

let S2N_ESG_MAIN_TAC ending =
  S2N_ESG_APRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_ESG_SNAP0_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_ESG_KEX_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN S2N_ESG_RUN_TAC THEN
  S2N_ESG_PC_CONV_TAC (S2N_ESG_ZX_CONV THENC
     REWRITE_CONV[S2N_ESG_HI59; S2N_ESG_VAL16;
                  ARITH_RULE `59 < n <=> ~(n < 60)`]) THEN
  ASM_CASES_TAC `val(iana:int16) < 60` THENL
   [S2N_ESG_TABLE_TAC ending;
    S2N_ESG_SEARCH_TAC ending];;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL tests of ext, its should_send and send pointers and   *)
(* conn, then the main path for a NULL out and for an out that is not NULL   *)
(* (split first, since the facts about the stuffer are carried only when its *)
(* nonoverlapping facts hold).                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The proof of the keeping form: the generalized should_send contract for   *)
(* the stuffer at the start, then the main path as in                        *)
(* s2n_extension_send_proof.ml.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let is_c name t = can (find_term (fun x -> match x with
      Const(n,_) -> n = name | _ -> false)) (concl t) in
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`;
    `iana:int16`; `resp:byte`; `minv:int16`; `sendf:int64`; `shouldf:int64`;
    `cc:num`; `kx:num`; `av:byte`; `rcv:num`; `snt:num`; `b:bool`;
    `P:num->bool`; `Q:num->bool`; `l:num`; `D:byte list->bool`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `h:H`; `blocks:(int64#num)list`; `cont:int64#num->num`;
    `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `mka:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_els_sent_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let shc = find (is_c "s2n_extension_send_should_send_gcontract_gcc13_O2")
                ths in
    let rest = filter (fun t -> not(t = shc)) ths in
    MAP_EVERY ASSUME_TAC rest THEN
    let pth = find (fun t -> concl t = `(P:num->bool) kx`) rest in
    LABEL_TAC "should_send"
     (REWRITE_RULE[s2n_extension_send_should_send_xcontract_gcc13_O2;
                   s2n_esg_conn_gcc13_O2]
       (MP (SPECL [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`]
             (REWRITE_RULE[s2n_extension_send_should_send_gcontract_gcc13_O2]
               shc)) pth))) THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `tls_get_addr_contract a b c d e`) (concl th)
    then S2N_TLS_CONTRACTS_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `336 <= val(stackpointer:int64)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun p ->
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC])
   [`ext:int64`; `shouldf:int64`; `sendf:int64`; `conn:int64`;
    `out:int64`] THEN
  REWRITE_TAC[s2n_esg_conn_gcc13_O2] THEN
  S2N_ESG_MAIN_TAC S2N_ESG_WRITE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statement with the generalized contract, from the keeping form for    *)
(* the decoder \m. T and the contents of AWS-LC's region at the start.       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `mka:num` `read (memory :> bytes(ka:int64,kl:num))` THEN
  MP_TAC(ISPECL
   [`ext:int64`; `conn:int64`; `out:int64`; `ins:bool`; `iana:int16`;
    `resp:byte`; `minv:int16`; `sendf:int64`; `shouldf:int64`; `cc:num`;
    `kx:num`; `av:byte`; `rcv:num`; `snt:num`; `b:bool`; `P:num->bool`;
    `Q:num->bool`; `l:num`; `D:byte list->bool`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `\m:num. T`;
    `mka:num`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`]
   S2N_EXTENSION_SEND_KGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_SIMP_TAC[S2N_EXTENSION_SEND_SEND_KCONTRACT_TRIVIAL] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  FIRST_ASSUM(fun th ->
    let args = snd(strip_comb(concl th)) in
    MAP_EVERY EXISTS_TAC [el 1 args; el 2 args]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN BETA_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma: the extended contract of a send callback, for the      *)
(* bytes of the connection with any kex_params of P and any fields of the    *)
(* stuffer, as a big step whose frame lies in that of the generalized        *)
(* contract; the kex_params and the allocator's state are kept.              *)
(* ------------------------------------------------------------------------- *)

let S2N_ESG_GLIFT_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_extension_send"];;

(* The kex_params are apart from the cursors of the stuffer, which is      *)
(* handshake.io (ins) or outside the connection                             *)

let S2N_ESG_GLIFT_KEXSEP_TAC =
  SUBGOAL_THEN
   `nonoverlapping (word_add (out:int64) (word 28),9)
                   (word_add (conn:int64) (word 592),440)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_CASES_TAC `ins:bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      NONOVERLAPPING_TAC;
      NONOVERLAPPING_TAC];
    ALL_TAC];;

let S2N_EXTENSION_SEND_SEND_GLIFT = prove
 (S2N_EXTENSION_SEND_SEND_GLIFT_STMT,
  MAP_EVERY X_GEN_TAC [`g:int64`; `pc:num`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `ins:bool`; `conn:int64`; `cc:num`;
    `P:num->bool`; `d:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x")) THEN
  REWRITE_TAC[s2n_extension_send_send_gcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o SPECL
   [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`]) THEN
  ASM_REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o SPECL [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun xth ->
    S2N_ESG_GLIFT_KEXSEP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_ESG_SNAP0_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_ESG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] xth) THEN
    ARM_BIGSTEP_TAC S2N_ESG_GLIFT_EXEC "s1") THEN
  S2N_ESGA_FINAL_TAC `s1:armstate` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `kx:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:byte list` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma of the keeping contract: as the one above, with the     *)
(* contents of AWS-LC's region, which the frame of the extended contract     *)
(* does not have, carried across the call.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_SEND_SEND_KLIFT = prove
 (S2N_EXTENSION_SEND_SEND_KLIFT_STMT,
  MAP_EVERY X_GEN_TAC [`g:int64`; `pc:num`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
    `xl:num`; `xv:num`; `dv:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `ins:bool`; `conn:int64`; `cc:num`;
    `P:num->bool`; `d:byte list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x")) THEN
  REWRITE_TAC[s2n_extension_send_send_kcontract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `kx:num`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `mka:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  REMOVE_THEN "x" (MP_TAC o SPECL
   [`kx:num`; `wc:int32`; `hwm:int32`; `fl:byte`]) THEN
  ASM_REWRITE_TAC[s2n_extension_send_send_xcontract_gcc13_O2] THEN
  DISCH_THEN(MP_TAC o SPECL [`out:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `returnaddress:int64`;
    `stackpointer:int64`]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun xth ->
    S2N_ESG_GLIFT_KEXSEP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    S2N_ESG_SNAP0_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `ins:bool`; `cc:num`; `kx:num`; `wc:int32`;
                  `hwm:int32`; `fl:byte`; `s0:armstate`] S2N_ESG_KEX_READ) THEN
    ASM_REWRITE_TAC[GSYM s2n_esg_conn_gcc13_O2] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] xth) THEN
    ARM_BIGSTEP_TAC S2N_ESG_GLIFT_EXEC "s1") THEN
  S2N_ESGA_FINAL_TAC `s1:armstate` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `kx:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         EXISTS_TAC `mka:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:byte list` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ALL_TAC]);;
