(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_recv_spec.ml. The call of the recv  *)
(* callback, from 0x45490 to the return, is proved first as a lemma          *)
(* (S2N_EXTENSION_RECV_CALL), since the code reaches it from four places:    *)
(* the two ways of computing the id (the table for IANA values below 60,     *)
(* whose id is symbolic, and the search loop, whose three entries of 60 or   *)
(* more give concrete ids), as in s2n_extension_send_proof.ml, from which    *)
(* the tactics for the id are adapted. The lemma calls the callback through  *)
(* its contract and, on success, sets the bit of the id in the bitmap of the *)
(* responses or requests received, by a case split on the byte of the       *)
(* bitmap (id DIV 8). The main proof does the tests of the pointers, the     *)
(* computation of the id, the test of the request sent for a response (the   *)
(* bit of a symbolic id in the bitmap) and that of the minimum version; its  *)
(* frame is conditional, so the preservation of the callee-saved registers   *)
(* is proved by cases of its conditions.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Zero extensions, and the byte id DIV 8 and the bit id MOD 8 as the code   *)
(* computes them for the bitmaps (UBFX, LSR, AND, LSL, ASR).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_ZX_CONV =
  SIMP_CONV[S2N_EXTENSION_RECV_ZX_GEN; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_RECV_INDEX = prove
 (`!n. n < 21
       ==> word_zx (word_ushr (word_zx (word n:int64):int32) 3):int64 =
           word(n DIV 8) /\
           word_and (word_jshl (word 1:int32)
                      (word_and (word_zx (word n:int64)) (word 7)))
                    (word 255) =
           word(2 EXP (n MOD 8)) /\
           word_subword (word n:int64) (3,5):int64 = word(n DIV 8) /\
           word_and (word_zx (word n:int64):int32) (word 7) = word(n MOD 8)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV));;

let S2N_EXTENSION_RECV_RBIT = prove
 (`!(b:byte) j. j < 8
     ==> (bit 0 (word_zx (word_zx (word_jshr
            (word_zx (word_zx (word_zx b:int32):int64):int32)
            (word_zx (word_zx (word j:int32):int64):int32)):int64):int32) <=>
          bit j b)`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_RECV_ZX_CONV) THEN
  REWRITE_TAC[word_jshr; BIT_WORD_ISHR; BIT_WORD_ZX; DIMINDEX_8;
              DIMINDEX_32] THEN
  SUBGOAL_THEN `val(word j:int32) MOD 32 = j` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `j MOD 2 EXP 32 = j` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j < 8 ==> j < 32`]);;

let S2N_EXTENSION_RECV_NEWBYTE = prove
 (`!(b:byte) j. j < 8
     ==> word_zx (word_zx (word_zx (word_or
           (word_zx (word_zx (word(2 EXP j):int32):int64):int32)
           (word_zx (word_zx (word_zx b:int32):int64):int32)):int64):int32)
         :byte =
         word_or b (word(2 EXP j))`,
  REPEAT STRIP_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_RECV_ZX_CONV) THEN
  REWRITE_TAC[WORD_ZX_OR] THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_RECV_ZX_CONV) THEN
  GEN_REWRITE_TAC LAND_CONV [WORD_OR_SYM] THEN AP_TERM_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_LT THEN TRANS_TAC LTE_TRANS `2 EXP 8` THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bitmaps: a region of 3 bytes as its parts below, at and above the     *)
(* byte k, the test of the bit id of a bitmap as the bit id MOD 8 of its     *)
(* byte id DIV 8, and the setting of that bit.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_BYTES3 = prove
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

let S2N_EXTENSION_RECV_VAL_OR_POW2 = prove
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

let S2N_EXTENSION_RECV_SPLIT = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (lo + 2 EXP (8 * (id DIV 8)) * val b +
          2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id =
         val b DIV 2 EXP (id MOD 8) + 2 EXP (8 - id MOD 8) * hi`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ABBREV_TAC [`k = id DIV 8`; `j = id MOD 8`] THEN
  SUBGOAL_THEN `id = 8 * k + j /\ j < 8` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k"; "j"] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP (8 * (k + 1)) = 2 EXP (8 * k) * 256 /\
                2 EXP (8 * k + j) = 2 EXP (8 * k) * 2 EXP j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `p = 2 EXP (8 * k)` THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(lo + p * val(b:byte) + (p * 256) * hi) DIV p =
                val b + 256 * hi`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `lo:num` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `256 * hi = 2 EXP j * (2 EXP (8 - j) * hi)` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_ASSOC; GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> j + 8 - j = 8`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ]);;

let S2N_EXTENSION_RECV_ODD_BIT = prove
 (`!(b:byte) hi j.
     j < 8
     ==> (ODD(val b DIV 2 EXP j + 2 EXP (8 - j) * hi) <=> bit j b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIT_VAL; ODD_ADD; ODD_MULT; ODD_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < 8 ==> ~(8 - j = 0)`] THEN
  REWRITE_TAC[ARITH]);;

let S2N_EXTENSION_RECV_RECEIVED = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> (ODD((lo + 2 EXP (8 * (id DIV 8)) * val b +
               2 EXP (8 * (id DIV 8 + 1)) * hi) DIV 2 EXP id) <=>
          bit (id MOD 8) b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_EXTENSION_RECV_SPLIT] THEN
  MATCH_MP_TAC S2N_EXTENSION_RECV_ODD_BIT THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_MARK = prove
 (`!lo (b:byte) hi id.
     lo < 2 EXP (8 * (id DIV 8))
     ==> lo +
         2 EXP (8 * (id DIV 8)) * val(word_or b (word(2 EXP (id MOD 8)))) +
         2 EXP (8 * (id DIV 8 + 1)) * hi =
         s2n_extension_send_mark_gcc13_O2
          (lo + 2 EXP (8 * (id DIV 8)) * val b +
           2 EXP (8 * (id DIV 8 + 1)) * hi) id`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_extension_send_mark_gcc13_O2] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_RECV_RECEIVED] THEN
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_EXTENSION_RECV_VAL_OR_POW2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 EXP id = 2 EXP (8 * (id DIV 8)) * 2 EXP (id MOD 8)`
   SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ids of the extensions (as in s2n_extension_send_proof.ml): at most    *)
(* 21, and below 21 just for the supported types; those of the three         *)
(* supported types of 60 or more; the comparisons of the IANA value with 59  *)
(* and with the entries of the table, of the id with 21 and of the versions. *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_INDEX_BOUND = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l < LENGTH l <=> MEM t l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; MEM; LT_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_0; LT_SUC]);;

let S2N_EXTENSION_RECV_INDEX_LE = prove
 (`!(t:int16) l. s2n_extension_index_gcc13_O2 t l <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_index_gcc13_O2; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_0; LE_SUC]);;

let S2N_EXTENSION_RECV_ID_LT = prove
 (`!t. s2n_extension_id_gcc13_O2 t < 21 <=>
       MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_RECV_INDEX_BOUND) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_EXTENSION_RECV_ID_LE = prove
 (`!t. s2n_extension_id_gcc13_O2 t <= 21`,
  GEN_TAC THEN REWRITE_TAC[s2n_extension_id_gcc13_O2] THEN
  MP_TAC(ISPECL [`t:int16`; `s2n_supported_extensions_gcc13_O2`]
    S2N_EXTENSION_RECV_INDEX_LE) THEN
  REWRITE_TAC[s2n_supported_extensions_gcc13_O2; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EXTENSION_RECV_ID_21 = prove
 (`!t. s2n_extension_id_gcc13_O2 t = 21 <=>
       ~MEM t s2n_supported_extensions_gcc13_O2`,
  GEN_TAC THEN REWRITE_TAC[GSYM S2N_EXTENSION_RECV_ID_LT] THEN
  MP_TAC(SPEC `t:int16` S2N_EXTENSION_RECV_ID_LE) THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_IDS_LARGE = prove
 (`s2n_extension_id_gcc13_O2 (word 0xff01) = 0 /\
   s2n_extension_id_gcc13_O2 (word 0xfe01) = 1 /\
   s2n_extension_id_gcc13_O2 (word 0x3374) = 19`,
  REWRITE_TAC[s2n_extension_id_gcc13_O2; s2n_supported_extensions_gcc13_O2;
              s2n_extension_index_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EXTENSION_RECV_HI59 = prove
 (`!w:int32.
     (&(val w) - &59:int = &(val(word_sub w (word 59))) /\
      ~(val(word_sub w (word 59)) = 0)) <=> 59 < val w`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC);;

let S2N_EXTENSION_RECV_VAL16 = prove
 (`!y:int16. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_VAL8 = prove
 (`!y:byte. val(word_zx y:int32) = val y`,
  GEN_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32] THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_EQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> (val(word_sub (word c) (word_zx y):int32) = 0 <=> val y = c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
  REWRITE_TAC[S2N_EXTENSION_RECV_VAL16; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `c MOD 2 EXP 32 = c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let S2N_EXTENSION_RECV_NE = prove
 (`!n c. c < 60 /\ ~(n < 60) ==> ~(n = c)`,
  ARITH_TAC);;

let S2N_EXTENSION_RECV_WEQ = prove
 (`!(y:int16) c.
     c < 65536
     ==> ((y = word c <=> val y = c) /\ (word c = y <=> val y = c))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let S2N_EXTENSION_RECV_BYTE_ZX = prove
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

let S2N_EXTENSION_RECV_ID21 = prove
 (`!n. n < 22
       ==> (val(word_sub (word_zx (word n:int64):int32) (word 21)) = 0 <=>
            n = 21)`,
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV));;

let S2N_EXTENSION_RECV_SX = prove
 (`!y:int16. word_sx(word_zx y:int32):int64 = word_zx y`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_EXTENSION_RECV_TABLE_ADDR = prove
 (`!pc (iana:int16).
     word_add (word_add (word pc) (word data_s2n_extension_ianas_to_ids))
      (word_sx (word_zx (word_zx (word_zx iana:int32):int64):int32):int64) =
     word(pc + data_s2n_extension_ianas_to_ids + val iana)`,
  REPEAT GEN_TAC THEN
  CONV_TAC(LAND_CONV S2N_EXTENSION_RECV_ZX_CONV) THEN
  REWRITE_TAC[S2N_EXTENSION_RECV_SX] THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD; ADD_ASSOC]);;

let S2N_EXTENSION_RECV_VERSION_CONV =
  S2N_EXTENSION_RECV_ZX_CONV THENC
  REWRITE_CONV[S2N_WORD_HI_LEMMA; S2N_EXTENSION_RECV_VAL8;
               S2N_EXTENSION_RECV_VAL16];;

(* ------------------------------------------------------------------------- *)
(* The table rodata_s2n_supported_extensions of the image and the search     *)
(* loop, for IANA values of 60 or more (as in s2n_extension_send_proof.ml).  *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_BYTES16 = prove
 (`!(a:int64) n N k s.
     read (memory :> bytes(a,n)) s = N /\ k + 2 <= n
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word((N DIV 2 EXP (8 * k)) MOD 2 EXP 16)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytes16; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 16 = 2 EXP (8 * 2)`; READ_BYTES_DIV;
              READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k + 2 <= n ==> MIN (n - k) 2 = 2`]);;

let S2N_EXTENSION_RECV_ENTRIES =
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
                    S2N_EXTENSION_RECV_BYTES16 in
    let th4 = MP th3 (CONJ th2 (EQT_ELIM(NUM_REDUCE_CONV
                (rand(lhand(concl th3)))))) in
    CONV_RULE (RAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
               LAND_CONV(ONCE_DEPTH_CONV addr_conv)) th4 in
  let k = dest_small_numeral n / 2 in
  GEN_ALL(DISCH_ALL(end_itlist CONJ (map entry (0--(k - 1)))));;

let s2n_extension_recv_entries =
  map (dest_small_numeral o rand)
      (dest_list(rhs(concl s2n_supported_extensions_gcc13_O2)));;

let S2N_EXTENSION_RECV_SMALL f =
  let ytm = `val(iana:int16)` in
  let bound = mk_neg(mk_binop `(<):num->num->bool` ytm `60`) in
  let small = filter (fun c -> c < 60) s2n_extension_recv_entries in
  FIRST_ASSUM(fun bth ->
    if concl bth = bound then
      f (map (fun c ->
           let ctm = mk_small_numeral c in
           MP (SPECL [ytm; ctm] S2N_EXTENSION_RECV_NE)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` ctm `60`))) bth))
         small)
    else NO_TAC);;

let S2N_EXTENSION_RECV_COND_CONV =
  SIMP_CONV[S2N_EXTENSION_RECV_ZX_GEN; WORD_ZX_TRIVIAL;
            S2N_EXTENSION_RECV_EQ;
            DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_EXTENSION_RECV_LOOP_PC_TAC =
  let ytm = `val(iana:int16)` in
  let is_case t =
    (is_eq t && lhand t = ytm) ||
    (is_neg t && is_eq(dest_neg t) && lhand(dest_neg t) = ytm) in
  S2N_EXTENSION_RECV_SMALL (fun ths ->
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let cases = filter (is_case o concl) (map snd asl) in
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = pct then
          ASSUME_TAC(CONV_RULE(RAND_CONV
           (S2N_EXTENSION_RECV_COND_CONV THENC
            REWRITE_CONV (ths @ cases))) th)
        else failwith "the PC")));;

(* The steps from the comparison with the entry i at step k = k0 + 6 i (the  *)
(* LDRH of the entry): found_tac i after the test of the response flag when  *)
(* found, notfound_tac at the error report after the last entry              *)

let S2N_EXTENSION_RECV_LOOP_TAC ex k0 found_tac notfound_tac =
  let ytm = `val(iana:int16)`
  and entries = s2n_extension_recv_entries in
  let last = length entries - 1
  and branch = S2N_EXTENSION_RECV_LOOP_PC_TAC in
  let rec loop i =
    let k = k0 + 6 * i and c = el i entries in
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
(* of the condition of the PC of the current state, the call of the callback *)
(* through its contract (a labelled assumption !args. A ==> ensures ...),    *)
(* and the end of a path, with the values of 32-bit variables abbreviated    *)
(* for the frame (CONTAINED_TAC ignores the facts about val).                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_STATE_NUM (asl,w) =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_EXTENSION_RECV_STATE_NUM";;

let S2N_EXTENSION_RECV_STEPS_TAC n =
  W(fun g -> let k = S2N_EXTENSION_RECV_STATE_NUM g in
             ARM_STEPS_TAC S2N_EXTENSION_RECV_GCC13_O2_EXEC
              ((k + 1)--(k + n)));;

let S2N_EXTENSION_RECV_NEXT_TAC f =
  W(fun g -> f (S2N_EXTENSION_RECV_STATE_NUM g + 1));;

let S2N_EXTENSION_RECV_PC_CONV_TAC conv =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = pct
      then ASSUME_TAC(CONV_RULE(RAND_CONV conv) th)
      else failwith "PC"));;

let S2N_EXTENSION_RECV_PC_BIT_TAC =
  S2N_EXTENSION_RECV_PC_CONV_TAC
   (REWRITE_CONV[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                 DIMINDEX_64; ARITH]);;

let S2N_EXTENSION_RECV_W0_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_EXTENSION_RECV_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_EXTENSION_RECV_GCC13_O2_EXEC in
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
  S2N_EXTENSION_RECV_W0_TAC;;

let S2N_EXTENSION_RECV_ABBREV_VALS_TAC =
  W(fun (asl,w) ->
    let tms = w :: map (concl o snd) asl in
    let vs = setify(List.concat (map (find_terms (fun t -> match t with
        Comb(Const("val",_),Var(_,ty)) -> ty = `:int32`
      | _ -> false)) tms)) in
    MAP_EVERY (fun t -> ABBREV_TAC(mk_eq(mk_var(fst(dest_var(rand t))^"_n",
                                                 `:num`),t))) vs);;

let S2N_EXTENSION_RECV_FRAME_TAC =
  S2N_EXTENSION_RECV_ABBREV_VALS_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

let S2N_EXTENSION_RECV_MAIN_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  S2N_EXTENSION_RECV_FRAME_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;;

let S2N_EXTENSION_RECV_CS =
  S2N_CALCULATE_STACKTRACE_TAC S2N_EXTENSION_RECV_GCC13_O2_EXEC;;

let S2N_EXTENSION_RECV_RUN_TAC =
  S2N_RUN_TAC (S2N_EXTENSION_RECV_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_EXTENSION_RECV_CS [`pc:num`; `read X30 s`] k)]);;

(* ------------------------------------------------------------------------- *)
(* The bitmap at conn + base (3 bytes) for the byte j = id DIV 8: its 3      *)
(* bytes at the state s as the bytes below j (lo), the byte j (bb) and those *)
(* above (hi); and the 3 bytes at the end from the same parts.               *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_BM_PRE_TAC base j s =
  let n = mk_small_numeral in
  let jtm = n j in
  let a = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,n base))
  and cadd k = mk_comb(`word_add (conn:int64)`,
                       mk_comb(`word:num->int64`,n k)) in
  let rdb t = list_mk_comb(`read:(armstate,num)component->armstate->num`,
                [mk_comb(`(:>) memory:(int64->byte,num)component->
                                      (armstate,num)component`,
                         mk_comb(`bytes:int64#num->
                                  (int64->byte,num)component`, t)); s])
  and rd8 t = list_mk_comb(`read:(armstate,byte)component->armstate->byte`,
                [mk_comb(`(:>) memory:(int64->byte,byte)component->
                                      (armstate,byte)component`,
                         mk_comb(`bytes8:int64->
                                  (int64->byte,byte)component`, t)); s]) in
  FIRST_ASSUM(fun th -> if concl th = mk_eq(`id DIV 8`, jtm)
     then RULE_ASSUM_TAC(fun th' -> if th' = th then th'
                                    else REWRITE_RULE[th] th')
     else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  MP_TAC(SPECL [a; jtm; s] S2N_EXTENSION_RECV_BYTES3) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ABBREV_TAC(mk_eq(`lo:num`, rdb(mk_pair(a,jtm)))) THEN
  ABBREV_TAC(mk_eq(`bb:byte`, rd8(cadd(base + j)))) THEN
  ABBREV_TAC(mk_eq(`hi:num`, rdb(mk_pair(cadd(base + j + 1),n(2 - j))))) THEN
  SUBGOAL_THEN (subst [jtm,`j:num`] `lo < 2 EXP (8 * j)`) ASSUME_TAC THENL
   [EXPAND_TAC "lo" THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
    ALL_TAC];;

let S2N_EXTENSION_RECV_BM_FINAL_TAC base j =
  let n = mk_small_numeral in
  let a = mk_comb(`word_add (conn:int64)`,
                  mk_comb(`word:num->int64`,n base)) in
  W(fun (asl,w) ->
    let tm = find_term (fun t -> match t with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes",_),bn))),Var(_,_)) ->
          fst(dest_pair bn) = a && snd(dest_pair bn) = `3`
      | _ -> false) w in
    let s = rand tm in
    MP_TAC(SPECL [a; n j; s] S2N_EXTENSION_RECV_BYTES3) THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
    DISCH_THEN(SUBST1_TAC o
      CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_EXTENSION_RECV_NEWBYTE] THEN
    MP_TAC(SPECL [`lo:num`; `bb:byte`; `hi:num`; `id:num`]
                 S2N_EXTENSION_RECV_MARK) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The call of the callback, from 0x45490 (with the id in x19, the pointers  *)
(* in x1, x2, x20 and x21, and the saved registers in the frame) to the      *)
(* return of s2n_extension_recv, for the bitmap at conn + k (the responses   *)
(* received for a response, the requests received otherwise) with bits bm.  *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_CALL = prove
 (`!ext conn stuffer resp recvf cc k bm wa wl cw d b cw' err
   bdata bsize rc wc hwm fl id pc stackpointer tga mmf msf tlsb ea el ev
   ra x19 x20 x21 x29.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_extension_recv_recv_contract_gcc13_O2 recvf 512 pc
      tga mmf msf tlsb ea el ev conn cc wa wl cw d b cw' err /\
     id < 21 /\ k = (if bit 0 resp then 86 else 83) /\
     ~(conn = word 0) /\ ~(stuffer = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     val bdata + val bsize < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 560),560))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (ext,40))
         [word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
       ea,el; ext,40; stuffer,40; bdata,val bsize] /\
     ALL (nonoverlapping (wa,wl))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
       ea,el; ext,40; stuffer,40; bdata,val bsize;
       word_add conn (word 80),9] /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
       ea,el; ext,40; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8; word(pc + got_memset),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 560),560; tlsb,libs2n_tls_size;
       ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x45490) /\
               read SP s = word_sub stackpointer (word 48) /\
               read X1 s = stuffer /\ read X2 s = recvf /\
               read X19 s = word id /\ read X20 s = ext /\
               read X21 s = conn /\
               read (memory :> bytes64(word_sub stackpointer (word 48))) s =
               x29 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 8))) s = ra /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 16))) s = x19 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 24))) s = x20 /\
               read (memory :> bytes64(word_add
                      (word_sub stackpointer (word 48)) (word 32))) s = x21 /\
               read (memory :> bytes8(word_add ext (word 2))) s = resp /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes(word_add conn (word k),3)) s = bm /\
               read (memory :> bytes(wa,wl)) s = cw /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = d /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = ra /\ read SP s = stackpointer /\
               read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
               read X29 s = x29 /\ read X30 s = ra /\
               (if ~b then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err /\
                  read (memory :> bytes(wa,wl)) s = cw'
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(wa,wl)) s = cw' /\
                  read (memory :> bytes(word_add conn (word k),3)) s =
                  s2n_extension_send_mark_gcc13_O2 bm id))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X18; X19; X20; X21; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 560),560);
                      memory :> bytes(wa,wl);
                      memory :> bytes(word_add conn (word k),3);
                      memory :> bytes(word_add stuffer (word 24),13);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  let ex = S2N_EXTENSION_RECV_GCC13_O2_EXEC in
  (* The bit of the id set in the byte j = id DIV 8 of the bitmap at base   *)
  let bm_case base j =
    S2N_EXTENSION_RECV_BM_PRE_TAC base j `s12:armstate` THEN
    S2N_RUN_TAC (ex,[]) THEN ENSURES_FINAL_STATE_TAC THEN
    S2N_EXTENSION_RECV_FRAME_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC WORD_RULE THEN NO_TAC; FIRST_ASSUM ACCEPT_TAC;
           S2N_EXTENSION_RECV_BM_FINAL_TAC base j] in
  (* The success of the callback: the bitmap at base, by the byte of the id *)
  let success base =
    ARM_STEPS_TAC ex (4--10) THEN ARM_STEPS_TAC ex [11] THEN
    S2N_EXTENSION_RECV_PC_BIT_TAC THEN S2N_PC_TAC[] THEN
    ARM_STEPS_TAC ex [12] THEN
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(RAND_CONV S2N_EXTENSION_RECV_ZX_CONV)))
    THEN
    FIRST_ASSUM(fun th -> if concl th = `id < 21` then
       RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_RECV_INDEX th])
       else NO_TAC) THEN
    SUBGOAL_THEN `id DIV 8 = 0 \/ id DIV 8 = 1 \/ id DIV 8 = 2` MP_TAC THENL
     [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL [bm_case base 0; bm_case base 1; bm_case base 2]
  (* The failure of the callback *)
  and failure =
    S2N_RUN_TAC (ex,[]) THEN ENSURES_FINAL_STATE_TAC THEN
    S2N_EXTENSION_RECV_FRAME_TAC THEN REPEAT CONJ_TAC THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `stuffer:int64`;
    `resp:byte`; `recvf:int64`; `cc:num`; `k:num`; `bm:num`; `wa:int64`;
    `wl:num`; `cw:num`; `d:byte list`; `b:bool`; `cw':num`; `err:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `id:num`; `pc:num`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `ra:int64`; `x19:int64`; `x20:int64`; `x21:int64`; `x29:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let rcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    LABEL_TAC "recv"
      (REWRITE_RULE[s2n_extension_recv_recv_contract_gcc13_O2] rcc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhand(concl th) = `k:num`
     then SUBST_ALL_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--2) THEN
  S2N_EXTENSION_RECV_CALLBACK_TAC "recv"
   [`stuffer:int64`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `read X30 s`; `read SP s`] 3 THENL
   [success 86; failure; success 83; failure]);;

(* ------------------------------------------------------------------------- *)
(* The preservation of the callee-saved registers for a frame with           *)
(* conditionals (as in s2n_extension_send_proof.ml): the side condition of   *)
(* ENSURES_PRESERVED_TAC and ENSURES_EXISTING_PRESERVED_TAC is proved by     *)
(* cases of the conditions of the frame.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_FRAME_SIDE_TAC =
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

let S2N_EXTENSION_RECV_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_RECV_FRAME_SIDE_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC] THEN
    W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))))];;

let S2N_EXTENSION_RECV_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [S2N_EXTENSION_RECV_FRAME_SIDE_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC; GSYM SEQ_ASSOC]];;

let S2N_EXTENSION_RECV_PRESERVE_TAC =
  S2N_EXTENSION_RECV_EXISTING_PRESERVED_TAC `SP` THEN
  S2N_EXTENSION_RECV_EXISTING_PRESERVED_TAC `X30` THEN
  S2N_EXTENSION_RECV_PRESERVED_TAC "x29_init" `X29` THEN
  S2N_EXTENSION_RECV_PRESERVED_TAC "x19_init" `X19` THEN
  S2N_EXTENSION_RECV_PRESERVED_TAC "x20_init" `X20` THEN
  S2N_EXTENSION_RECV_PRESERVED_TAC "x21_init" `X21`;;

(* ------------------------------------------------------------------------- *)
(* The NULL tests: the error reports, with the plain preservation tactics,   *)
(* and the implications with a pointer that is not NULL as their antecedent. *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_NONNULL_TAC p =
  let th = ASSUME(mk_neg(mk_eq(p,`word 0:int64`))) in
  RULE_ASSUM_TAC(fun th' ->
    if concl th' = concl th then th'
    else REWRITE_RULE[EQT_INTRO th] th') THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(`val:int64->num`,p),`0`))) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC];;

let S2N_EXTENSION_RECV_NULL_CASE_TAC p =
  ASM_CASES_TAC (mk_eq(p,`word 0:int64`)) THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_EXTENSION_RECV_RUN_TAC THEN S2N_FINAL_TAC THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE;
    S2N_EXTENSION_RECV_NONNULL_TAC p];;

(* ------------------------------------------------------------------------- *)
(* The test of the request sent for a response, at 454f8: the 3 bytes snt of *)
(* the bitmap as the parts below, at and above the byte id DIV 8 (a load     *)
(* only, so with a symbolic id), and the bit of the byte as the bit id of    *)
(* snt.                                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_SNT_PRE_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`word_add conn (word 80):int64`; `id DIV 8`; s]
                 S2N_EXTENSION_RECV_BYTES3) THEN
    ANTS_TAC THENL [UNDISCH_TAC `id < 21` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    ABBREV_TAC (mk_eq(`rlo:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add conn (word 80),id DIV 8)) s`)) THEN
    ABBREV_TAC (mk_eq(`rb:byte`, subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add (word_add conn (word 80))
                                       (word(id DIV 8)))) s`)) THEN
    ABBREV_TAC (mk_eq(`rhi:num`, subst[s,`s:armstate`]
      `read (memory :> bytes(word_add (word_add conn (word 80))
                                      (word(id DIV 8 + 1)),2 - id DIV 8)) s`))
    THEN
    SUBGOAL_THEN (subst[s,`s:armstate`]
      `read (memory :> bytes8(word_add conn (word(id DIV 8 + 80)))) s = rb`)
    ASSUME_TAC THENL
     [EXPAND_TAC "rb" THEN
      REWRITE_TAC[WORD_RULE
       `word_add (word_add conn (word 80)) (word k):int64 =
        word_add conn (word(k + 80))`];
      ALL_TAC] THEN
    SUBGOAL_THEN `rlo < 2 EXP (8 * id DIV 8)` ASSUME_TAC THENL
     [EXPAND_TAC "rlo" THEN
      REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]; ALL_TAC]);;

let S2N_EXTENSION_RECV_SNT_PC_TAC =
  SUBGOAL_THEN `id MOD 8 < 8` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `snt:num` &&
                           not(can (find_term ((=) `memory`)) (concl th)) then
    FIRST_ASSUM(fun bth -> if concl bth = `rlo < 2 EXP (8 * id DIV 8)` then
      let rth = MP (SPECL [`rlo:num`; `rb:byte`; `rhi:num`; `id:num`]
                          S2N_EXTENSION_RECV_RECEIVED) bth in
      let rth' = REWRITE_RULE[th] rth in
      S2N_EXTENSION_RECV_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_EXTENSION_RECV_RBIT
                       (ASSUME `id MOD 8 < 8`);
                     GSYM rth'])
    else NO_TAC) else NO_TAC);;

let S2N_EXTENSION_RECV_SENT_TAC =
  S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_STEPS_TAC 3 THEN
  FIRST_ASSUM(fun th -> if concl th = `id < 21` then
     RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_RECV_INDEX th])
     else NO_TAC) THEN
  S2N_EXTENSION_RECV_SNT_PRE_TAC THEN
  S2N_EXTENSION_RECV_STEPS_TAC 3 THEN S2N_EXTENSION_RECV_SNT_PC_TAC THEN
  ASM_CASES_TAC `ODD(snt DIV 2 EXP id)` THENL
   [S2N_PC_TAC[];
    S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_RUN_TAC THEN
    S2N_EXTENSION_RECV_MAIN_FINISH_TAC];;

(* ------------------------------------------------------------------------- *)
(* From the test of the minimum version at 45480 to the end: the version     *)
(* below the minimum (the return of 0), or the call lemma for the bitmap of *)
(* the responses or the requests received, by the response flag.            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_CALL1_TAC n =
  W(fun (asl,w) ->
    let resp = exists (fun (_,th) -> concl th = `bit 0 (resp:byte)`) asl in
    let k = if resp then `86` else `83`
    and bm = if resp then `rsp:num` else `rcv:num` in
    MP_TAC(SPECL [`ext:int64`; `conn:int64`; `stuffer:int64`; `resp:byte`;
       `recvf:int64`; `cc:num`; k; bm; `wa:int64`; `wl:num`; `cw:num`;
       `d:byte list`; `b:bool`; `cw':num`; `err:num`; `bdata:int64`;
       `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
       `id:num`; `pc:num`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
       `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
       `returnaddress:int64`; `x19_init:int64`; `x20_init:int64`;
       `x21_init:int64`; `x29_init:int64`]
      S2N_EXTENSION_RECV_CALL)) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS] THEN
  ARM_BIGSTEP_TAC S2N_EXTENSION_RECV_GCC13_O2_EXEC ("s"^string_of_int n) THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  S2N_EXTENSION_RECV_MAIN_FINISH_TAC;;

let S2N_EXTENSION_RECV_CALL_TAC =
  S2N_EXTENSION_RECV_NEXT_TAC(fun n ->
    ASM_CASES_TAC `b:bool` THEN S2N_EXTENSION_RECV_CALL1_TAC n);;

let S2N_EXTENSION_RECV_VERSION_TAC =
  S2N_EXTENSION_RECV_RUN_TAC THEN
  S2N_EXTENSION_RECV_PC_CONV_TAC S2N_EXTENSION_RECV_VERSION_CONV THEN
  ASM_CASES_TAC `val(av:byte) < val(minv:int16)` THENL
   [S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_RUN_TAC THEN
    S2N_EXTENSION_RECV_MAIN_FINISH_TAC;
    S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_CALL_TAC];;

(* From the test of the response flag (with the id in x19) to the end        *)

let S2N_EXTENSION_RECV_TAIL_TAC =
  S2N_EXTENSION_RECV_PC_BIT_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 21` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_EXTENSION_RECV_ID_LT]; ALL_TAC] THEN
  ABBREV_TAC `id = s2n_extension_id_gcc13_O2 iana` THEN
  ASM_CASES_TAC `bit 0 (resp:byte)` THENL
   [S2N_EXTENSION_RECV_SENT_TAC; S2N_PC_TAC[]] THEN
  S2N_EXTENSION_RECV_VERSION_TAC;;

(* ------------------------------------------------------------------------- *)
(* The computation of the id: from the table in the writable data for an     *)
(* IANA value below 60 (with the error for the id 21 of an unsupported       *)
(* type), or by the search loop (with x19 rewritten to the id of the entry   *)
(* found, and the error when none is).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_TABLE_TAC =
  S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_STEPS_TAC 2 THEN S2N_ADRP_TAC THEN
  S2N_EXTENSION_RECV_STEPS_TAC 1 THEN
  FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `s2n_extension_id_gcc13_O2`)) (concl th)
      then FIRST_ASSUM(fun bth ->
             if concl bth = `val(iana:int16) < 60`
             then ASSUME_TAC(REWRITE_RULE[GSYM S2N_EXTENSION_RECV_TABLE_ADDR;
                                          WORD_VAL]
                   (MP (SPEC `val(iana:int16)` th) bth))
             else NO_TAC)
      else failwith "the table") THEN
  S2N_EXTENSION_RECV_STEPS_TAC 1 THEN
  MP_TAC(SPEC `iana:int16` S2N_EXTENSION_RECV_ID_LE) THEN DISCH_TAC THEN
  SUBGOAL_THEN `s2n_extension_id_gcc13_O2 iana < 256 /\
                s2n_extension_id_gcc13_O2 iana < 22`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_extension_id_gcc13_O2 iana <= 21` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 256` then
      RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_EXTENSION_RECV_BYTE_ZX th])
    else NO_TAC) THEN
  S2N_EXTENSION_RECV_STEPS_TAC 2 THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_extension_id_gcc13_O2 iana < 22` then
      S2N_EXTENSION_RECV_PC_CONV_TAC
       (REWRITE_CONV[MATCH_MP S2N_EXTENSION_RECV_ID21 th;
                     S2N_EXTENSION_RECV_ID_21])
    else NO_TAC) THEN
  ASM_CASES_TAC `MEM (iana:int16) s2n_supported_extensions_gcc13_O2` THENL
   [S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_STEPS_TAC 2 THEN
    S2N_EXTENSION_RECV_TAIL_TAC;
    S2N_PC_TAC[] THEN S2N_EXTENSION_RECV_RUN_TAC THEN
    S2N_EXTENSION_RECV_MAIN_FINISH_TAC];;

let S2N_EXTENSION_RECV_X19_TAC c =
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
       [ASM_SIMP_TAC[S2N_EXTENSION_RECV_WEQ; ARITH]; ALL_TAC] THEN
      REWRITE_TAC[S2N_EXTENSION_RECV_IDS_LARGE] THEN
      CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_THEN (concl th) (K ALL_TAC));;

let S2N_EXTENSION_RECV_FOUND_TAC i =
  let c = el i s2n_extension_recv_entries in
  SUBGOAL_THEN `MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM] THEN
    SIMP_TAC[S2N_EXTENSION_RECV_WEQ; ARITH] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_EXTENSION_RECV_X19_TAC c THEN
  S2N_EXTENSION_RECV_TAIL_TAC;;

let S2N_EXTENSION_RECV_NOTFOUND_TAC =
  SUBGOAL_THEN `~MEM (iana:int16) s2n_supported_extensions_gcc13_O2`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_supported_extensions_gcc13_O2; MEM; DE_MORGAN_THM] THEN
    SIMP_TAC[S2N_EXTENSION_RECV_WEQ; ARITH] THEN
    S2N_EXTENSION_RECV_SMALL ASM_REWRITE_TAC;
    ALL_TAC] THEN
  S2N_EXTENSION_RECV_RUN_TAC THEN S2N_EXTENSION_RECV_MAIN_FINISH_TAC;;

let S2N_EXTENSION_RECV_SEARCH_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_EXTENSION_RECV_ENTRIES) THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_PC_TAC[] THEN
  S2N_EXTENSION_RECV_NEXT_TAC(fun k0 ->
    S2N_EXTENSION_RECV_LOOP_TAC S2N_EXTENSION_RECV_GCC13_O2_EXEC k0
     S2N_EXTENSION_RECV_FOUND_TAC S2N_EXTENSION_RECV_NOTFOUND_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof: the NULL tests of ext, its recv pointer and conn, then the     *)
(* main path, with the contract of the callback.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`ext:int64`; `conn:int64`; `stuffer:int64`;
    `iana:int16`; `resp:byte`; `minv:int16`; `recvf:int64`; `cc:num`;
    `av:byte`; `snt:num`; `rcv:num`; `rsp:num`; `wa:int64`; `wl:num`;
    `cw:num`; `d:byte list`; `b:bool`; `cw':num`; `err:num`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let rcc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN ASSUME_TAC rcc THEN
    STRIP_ASSUME_TAC rest) THEN
  S2N_EXTENSION_RECV_NULL_CASE_TAC `ext:int64` THEN
  S2N_EXTENSION_RECV_NULL_CASE_TAC `recvf:int64` THEN
  S2N_EXTENSION_RECV_NULL_CASE_TAC `conn:int64` THEN
  S2N_EXTENSION_RECV_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
  S2N_PCREL_MEMORY_TAC THEN S2N_EXTENSION_RECV_RUN_TAC THEN
  S2N_EXTENSION_RECV_PC_CONV_TAC (S2N_EXTENSION_RECV_ZX_CONV THENC
     REWRITE_CONV[S2N_EXTENSION_RECV_HI59; S2N_EXTENSION_RECV_VAL16;
                  ARITH_RULE `59 < n <=> ~(n < 60)`]) THEN
  ASM_CASES_TAC `val(iana:int16) < 60` THENL
   [S2N_EXTENSION_RECV_TABLE_TAC; S2N_EXTENSION_RECV_SEARCH_TAC]);;
