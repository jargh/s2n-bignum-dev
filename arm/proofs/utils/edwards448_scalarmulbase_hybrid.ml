(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof support for edwards448_scalarmulbase_alt and curve448_x448base_alt: *)
(* the signed comb of edwards448_scalarmulbase_common.ml (5 blocks of 6      *)
(* teeth, spacing 15) with all 75 table entries selected first, by NEON TBL  *)
(* lookups in a table of byte planes, and point operations whose field       *)
(* multiplications are done partly by scalar code (radix 2^56) and partly by *)
(* NEON (radix 2^28).                                                        *)
(*                                                                           *)
(* On top of edwards448_scalarmulbase_common.ml this has the statements and  *)
(* tactics for the selection pieces (the records of indices and masks, and   *)
(* the TBL loop body), the selection theorem for the table, the              *)
(* point-operation pieces, and the driver tactic for the main code of both   *)
(* functions (curve448_x448base_alt differs in the recoding of the scalar    *)
(* and the end of the computation).                                          *)
(* ========================================================================= *)

needs "arm/proofs/utils/edwards448_scalarmulbase_common.ml";;

(* ========================================================================= *)
(* The selection of the table entries.                                       *)
(*                                                                           *)
(* The table (30720 bytes, the same in both functions) is 15 parts of 2048   *)
(* bytes: part t = 3 * (4 - m) + g is coordinate g (x, y, k) of the 32       *)
(* entries of block m, as 64 byte planes of 32 bytes: byte e of plane p      *)
(* (p < 64) of part t is byte p of the 64-byte (8 x 64-bit limb) coordinate  *)
(* g of entry e of block m. With tb the table as a number (num_of_bytelist   *)
(* of the table data, i.e. its memory read), c448s_tq tb t k is the 16-byte  *)
(* chunk k (k < 128) of part t, so plane p is chunks 2p (bytes 0..15) and    *)
(* 2p+1 (bytes 16..31).                                                      *)
(*                                                                           *)
(* One iteration of the selection loop handles part t with a 32-byte record  *)
(* (ix, mk): ix = index vector (lane i = entry index for round i), mk = mask *)
(* vector (lane i = 255 to complement, 0 not). For section c < 4 it looks up *)
(* planes 16c + r (r < 16) with TBL (c448s_tblsel), XORs the result with mk  *)
(* except for r = 7, 15 (the top bytes of the limbs), transposes so that     *)
(* lane i becomes a 16-byte word whose byte r is lane i of the plane result  *)
(* r (c448s_selv), adds c448s_kv c by 64-bit lanes (c448s_chunk) and stores  *)
(* it at bp + 960 * (14 - i) + 16 * c (i < 15; lane 15 is not stored).       *)
(* ========================================================================= *)

(* 16 bytes into a 128-bit word, byte r = f r *)

let c448s_bytes16 = new_definition
 `c448s_bytes16 (f:num->byte) : int128 =
    word_join
     (word_join
       (word_join (word_join (f 15) (f 14):16 word)
        (word_join (f 13) (f 12):16 word):32 word)
       (word_join (word_join (f 11) (f 10):16 word)
        (word_join (f 9) (f 8):16 word):32 word):64 word)
     (word_join
       (word_join (word_join (f 7) (f 6):16 word)
        (word_join (f 5) (f 4):16 word):32 word)
       (word_join (word_join (f 3) (f 2):16 word)
        (word_join (f 1) (f 0):16 word):32 word):64 word)`;;

(* TBL with a 32-byte table (two registers): lane j is byte (lane j of ix) *)
(* of p, and 0 when that index is out of range.                              *)

let c448s_tblsel = new_definition
 `c448s_tblsel (p:256 word) (ix:int128) : int128 =
    usimd16 (\x:byte. word_subword p (8 * val x,8):byte) ix`;;

(* plane r of a table part given by its 16-byte chunks *)

let c448s_plane = new_definition
 `c448s_plane (q:num->int128) r : 256 word =
    word_join (q(2 * r + 1)) (q(2 * r))`;;

(* lane i of section c of an iteration, before the constant is added *)

let c448s_selv = new_definition
 `c448s_selv (q:num->int128) (ix:int128) (mk:int128) c i =
    c448s_bytes16
     (\r. word_subword
           (if r MOD 8 = 7 then c448s_tblsel (c448s_plane q (16 * c + r)) ix
            else word_xor (c448s_tblsel (c448s_plane q (16 * c + r)) ix) mk)
           (8 * i,8))`;;

(* the radix-2^56 limbs of p_448 - 2^223 *)

let c448s_kw = new_definition
 `c448s_kw j =
    if j = 3 then 36028797018963967
    else if j = 4 then 72057594037927934 else 72057594037927935`;;

(* the constant of section c (limbs 2c and 2c + 1), as held in Q28           *)
(* (c = 0, 3), Q29 (c = 1) and Q30 (c = 2)                                   *)

let c448s_kv = new_definition
 `c448s_kv c : int128 =
    word_join (word(c448s_kw (2 * c + 1)):int64)
              (word(c448s_kw (2 * c)):int64)`;;

(* the stored 16-byte chunk: lane i of section c plus the constant *)

let c448s_chunk = new_definition
 `c448s_chunk q ix mk c i =
    simd2 word_add (c448s_selv q ix mk c i) (c448s_kv c)`;;

(* chunk k of part t of the table, the table being the number tb *)

let c448s_tq = new_definition
 `c448s_tq (tb:num) t k : int128 =
    word(tb DIV 2 EXP (8 * (2048 * t + 16 * k)))`;;

(* the 64-byte selected coordinate (8 limbs) of round i from part t *)

let c448s_part = new_definition
 `c448s_part tb t ix mk i =
    val(c448s_chunk (c448s_tq tb t) ix mk 0 i) +
    2 EXP 128 * val(c448s_chunk (c448s_tq tb t) ix mk 1 i) +
    2 EXP 256 * val(c448s_chunk (c448s_tq tb t) ix mk 2 i) +
    2 EXP 384 * val(c448s_chunk (c448s_tq tb t) ix mk 3 i)`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the loop body piece (offset 0x6e0, 562 instructions:     *)
(* the record load, the 4 sections and the final add of 64 to x3). The x1,   *)
(* x2 increments are by the post-indexed loads.                              *)
(* ------------------------------------------------------------------------- *)

let c448s_tblbody_goal mc = vsubst [mc,`mc:byte list`]
 `!tp rp bp ix mk q pc.
     nonoverlapping (word pc,2248) (bp,13504) /\
     nonoverlapping (tp,2048) (bp,13504) /\
     nonoverlapping (rp,32) (bp,13504)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X1 s = tp /\ read X2 s = rp /\ read X3 s = bp /\
               read Q28 s = c448s_kv 0 /\ read Q29 s = c448s_kv 1 /\
               read Q30 s = c448s_kv 2 /\
               read (memory :> bytes128 rp) s = ix /\
               read (memory :> bytes128 (word_add rp (word 16))) s = mk /\
               (!k. k < 128
                    ==> read (memory :> bytes128
                               (word_add tp (word(16 * k)))) s = q k))
          (\s. read PC s = word(pc + 2248) /\
               read X1 s = word_add tp (word 2048) /\
               read X2 s = word_add rp (word 32) /\
               read X3 s = word_add bp (word 64) /\
               (!i c. i < 15 /\ c < 4
                      ==> read (memory :> bytes128
                                 (word_add bp (word(960 * (14 - i) + 16 * c))))
                               s =
                          c448s_chunk q ix mk c i))
          (MAYCHANGE [PC; X1; X2; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q26; Q27] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(bp,64);
                      memory :> bytes(word_add bp (word 960),64);
                      memory :> bytes(word_add bp (word 1920),64);
                      memory :> bytes(word_add bp (word 2880),64);
                      memory :> bytes(word_add bp (word 3840),64);
                      memory :> bytes(word_add bp (word 4800),64);
                      memory :> bytes(word_add bp (word 5760),64);
                      memory :> bytes(word_add bp (word 6720),64);
                      memory :> bytes(word_add bp (word 7680),64);
                      memory :> bytes(word_add bp (word 8640),64);
                      memory :> bytes(word_add bp (word 9600),64);
                      memory :> bytes(word_add bp (word 10560),64);
                      memory :> bytes(word_add bp (word 11520),64);
                      memory :> bytes(word_add bp (word 12480),64);
                      memory :> bytes(word_add bp (word 13440),64)])`;;

(* ========================================================================= *)
(* The selection records (from the comb digits of                            *)
(* common/edwards448_signed_comb.ml) and the statement of the records piece. *)
(* ========================================================================= *)

(* The selection records of block m: lane i < 15 (round i) holds the entry *)
(* index edwards448_comb_idx u m i and the mask (255 iff the entry is        *)
(* negated, i.e. edwards448_comb_neg u m i); lane 15 holds index 31 and      *)
(* mask 255 (computed from zero bits) and is never stored.                   *)

let c448s_idxv = new_definition
 `c448s_idxv u m =
    c448s_bytes16 (\i. if i < 15 then word(edwards448_comb_idx u m i)
                       else word 31)`;;

let c448s_mskv = new_definition
 `c448s_mskv u m =
    c448s_bytes16 (\i. if i < 15 /\ ~edwards448_comb_neg u m i then word 0
                       else word 255)`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the records piece (offset 0x160, 340 instructions): from *)
(* u (8 words at sp + 1024) the records of block m at sp + 1824 + 96 *       *)
(* (4 - m): (index, mask) for x, (index, 0) for y, (index, mask) for k.      *)
(* ------------------------------------------------------------------------- *)

let c448s_records_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer u pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1360) (word_add stackpointer (word 1824),480)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               bignum_from_memory (word_add stackpointer (word 1024),8) s = u)
          (\s. read PC s = word(pc + 1360) /\
               (!m g. m < 5 /\ g < 3
                      ==> read (memory :> bytes128
                            (word_add stackpointer
                              (word(1824 + 96 * (4 - m) + 32 * g)))) s =
                          c448s_idxv u m /\
                          read (memory :> bytes128
                            (word_add stackpointer
                              (word(1824 + 96 * (4 - m) + 32 * g + 16)))) s =
                          (if g = 1 then word 0 else c448s_mskv u m)))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 1824),
                                      480)])`;;

(* ========================================================================= *)
(* The representation of a selected entry in the buffer (all three           *)
(* coordinates with limbs <= 2 * (2^56 - 1), in Niels form modulo p_448) and *)
(* the statement of the selection theorem for the table data datadef         *)
(* (|- data = [...]), relating the parts selected by the loop (from the      *)
(* records of c448s_idxv, c448s_mskv) to the comb digits.                    *)
(* ========================================================================= *)

let c448s_selrep = define
 `c448s_selrep Q (sx,sy,sk) <=>
    r56_bounded 144115188075855870 sx /\
    r56_bounded 144115188075855870 sy /\
    r56_bounded 144115188075855870 sk /\
    c448_niels Q (r56_value sx,r56_value sy,r56_value sk)`;;

let c448s_table_sel_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `!u m i. m < 5 /\ i < 15
           ==> c448s_selrep
                (group_zpow edwards448_group F_448
                   (edwards448_comb_comb u m i))
                (c448s_part (num_of_bytelist data) (3 * (4 - m))
                            (c448s_idxv u m) (c448s_mskv u m) i,
                 c448s_part (num_of_bytelist data) (3 * (4 - m) + 1)
                            (c448s_idxv u m) (word 0) i,
                 c448s_part (num_of_bytelist data) (3 * (4 - m) + 2)
                            (c448s_idxv u m) (c448s_mskv u m) i)`;;

(* ========================================================================= *)
(* The records piece (.text offset 0x160, 340 instructions): from the        *)
(* recoded scalar u (8 words at sp + 1024) the index and mask records of the *)
(* 5 blocks at sp + 1824.                                                    *)
(*                                                                           *)
(* Method: every value computed by the code is abbreviated as a variable     *)
(* whose defining equation is hidden from the simulator                      *)
(* (c448s_records_hide); the carry-using sub of the sign spread is first     *)
(* rewritten into a carry-free form (C448S_SPREAD), and each stored pair is  *)
(* merged at once into a bytes128 fact. Each bit of a stored record is then  *)
(* computed, with caching, as an XOR normal form over the bits of the 8      *)
(* input words, and compared with the bit forms of c448s_idxv / c448s_mskv   *)
(* (C448S_IDXV_BIT, C448S_MSKV_BIT) turned into bits of the same words.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Bit-level form of the records.                                            *)
(* ------------------------------------------------------------------------- *)

(* bits of a 6-bit digit sum *)

let C448S_BITSUM_BIT = prove
 (`!P k. ODD(nsum (0..5) (\t. bitval(P t) * 2 EXP t) DIV 2 EXP k) <=>
         k <= 5 /\ P k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_BITS_OF_NUM] THEN
  REWRITE_TAC[bitval; COND_RAND; COND_RATOR; MULT_CLAUSES] THEN
  REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
  SIMP_TAC[BITS_OF_NUM_NSUM; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0]);;

let C448S_WINDOW_BIT = prove
 (`!u m i k. ODD(edwards448_comb_window u m i DIV 2 EXP k) <=>
             k <= 5 /\ ODD(u DIV 2 EXP (90 * m + 15 * k + i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[edwards448_comb_window; GSYM BITVAL_ODD; C448S_BITSUM_BIT]);;

(* bits of x MOD 2^n and of 31 - w *)

let C448S_BITS_MOD_EXP = prove
 (`!x n k. ODD((x MOD 2 EXP n) DIV 2 EXP k) <=> k < n /\ ODD(x DIV 2 EXP k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_BITS_OF_NUM] THEN
  REWRITE_TAC[BITS_OF_NUM_MOD; IN_ELIM_THM] THEN CONV_TAC TAUT);;

let C448S_BITS_31_SUB = prove
 (`!w k. w < 32
         ==> (ODD((31 - w) DIV 2 EXP k) <=> k < 5 /\ ~ODD(w DIV 2 EXP k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `31 - w = val(word_not(word w:5 word))` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_NOT; VAL_WORD; DIMINDEX_CONV `dimindex(:5)`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC;
    REWRITE_TAC[GSYM BIT_VAL; BIT_WORD_NOT; BIT_WORD;
                DIMINDEX_CONV `dimindex(:5)`] THEN
    CONV_TAC TAUT]);;

(* the negation flag is the complement of tooth 5 *)

let C448S_NEG_ODD = prove
 (`!u m i. edwards448_comb_neg u m i <=> ~ODD(u DIV 2 EXP (90 * m + 75 + i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_neg] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`; `5`] C448S_WINDOW_BIT) THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_WINDOW_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SPEC_TAC(`edwards448_comb_window u m i`,`w:num`) THEN GEN_TAC THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `w < 64` THEN SPEC_TAC(`w:num`,`w:num`) THEN
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV) THEN REWRITE_TAC[]);;

(* the bits of the index byte *)

let C448S_IDX_BIT = prove
 (`!u m i k.
     bit k (word(edwards448_comb_idx u m i):byte) <=>
     k < 5 /\
     (ODD(u DIV 2 EXP (90 * m + 75 + i)) <=>
      ODD(u DIV 2 EXP (90 * m + 15 * k + i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; edwards448_comb_idx] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] C448S_NEG_ODD) THEN
  REWRITE_TAC[edwards448_comb_neg] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_WINDOW_BOUND) THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`; `k:num`] C448S_WINDOW_BIT) THEN
  SPEC_TAC(`ODD(u DIV 2 EXP (90 * m + 15 * k + i))`,`bk:bool`) THEN
  SPEC_TAC(`ODD(u DIV 2 EXP (90 * m + 75 + i))`,`b5:bool`) THEN
  SPEC_TAC(`edwards448_comb_window u m i`,`w:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (TAUT `(p <=> ~q) ==> q = ~p`)) THEN
  ASM_CASES_TAC `w < 32` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[C448S_BITS_31_SUB];
    SUBGOAL_THEN `w - 32 = w MOD 2 EXP 5` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[C448S_BITS_MOD_EXP]]] THEN
  ASM_CASES_TAC `k < 5` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 5 ==> k < 8 /\ k <= 5`]);;

(* bits of the 16-byte joins *)

let C448S_BIT_BYTES16 = prove
 (`!f k. k < 128
         ==> (bit k (c448s_bytes16 f) <=> bit (k MOD 8) (f (k DIV 8):byte))`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[c448s_bytes16] THEN
  CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let C448S_BIT_BYTE_LT8 = prove
 (`!k. k MOD 8 < 8`,
  REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

let C448S_IDXV_BIT = prove
 (`!u m k.
     k < 128
     ==> (bit k (c448s_idxv u m) <=>
          k MOD 8 < 5 /\
          (k DIV 8 < 15
           ==> (ODD(u DIV 2 EXP (90 * m + 75 + k DIV 8)) <=>
                ODD(u DIV 2 EXP (90 * m + 15 * (k MOD 8) + k DIV 8)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[c448s_idxv; C448S_BIT_BYTES16] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[C448S_IDX_BIT] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN
  MP_TAC(SPEC `k:num` C448S_BIT_BYTE_LT8) THEN
  SPEC_TAC(`k MOD 8`,`j:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let C448S_MSKV_BIT = prove
 (`!u m k.
     k < 128
     ==> (bit k (c448s_mskv u m) <=>
          (k DIV 8 < 15 ==> ~ODD(u DIV 2 EXP (90 * m + 75 + k DIV 8))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[c448s_mskv; C448S_BIT_BYTES16] THEN
  REWRITE_TAC[C448S_NEG_ODD] THEN
  SUBGOAL_THEN `bit (k MOD 8) (word 255:byte)` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:num` C448S_BIT_BYTE_LT8) THEN
    SPEC_TAC(`k MOD 8`,`j:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BIT_WORD_0] THEN
    ASM_MESON_TAC[]]);;

(* bits of u as bits of its words *)

let C448S_WL_ODD = prove
 (`!(l:int64 list) q r.
     q < LENGTH l /\ r < 64
     ==> (ODD(bignum_of_wordlist l DIV 2 EXP (64 * q + r)) <=>
          bit r (EL q l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BIT_VAL] THEN
  MP_TAC(SPECL [`l:int64 list`; `q:num`] BIGDIGIT_BIGNUM_OF_WORDLIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[bigdigit; C448S_BITS_MOD_EXP; DIV_DIV; EXP_ADD]);;

(* ODD(bignum_of_wordlist [...] DIV 2 EXP p) for a numeral p, and for a      *)
(* closed arithmetic expression p (reduced first, keeping the 2 EXP)         *)

let C448S_WL_ODD_NUM_CONV tm =
  match tm with
    Comb(Const("ODD",_),
      Comb(Comb(Const("DIV",_),Comb(Const("bignum_of_wordlist",_),l)),
           Comb(Comb(Const("EXP",_),two),p))) when
      is_numeral p && two = `2` ->
      let pn = dest_small_numeral p in
      let qt = mk_small_numeral (pn / 64)
      and rt = mk_small_numeral (pn mod 64) in
      let th0 = SPECL [l; qt; rt] C448S_WL_ODD in
      let th1 = MP th0 (EQT_ELIM((DEPTH_CONV LENGTH_CONV THENC
                                  NUM_REDUCE_CONV) (lhand(concl th0)))) in
      let th2 = CONV_RULE(LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
                  NUM_REDUCE_CONV)))) th1 in
      CONV_RULE(RAND_CONV(RAND_CONV EL_CONV)) th2
  | _ -> failwith "C448S_WL_ODD_NUM_CONV";;

let C448S_WL_ODD_CONV tm =
  match tm with
    Comb(Const("ODD",_),
      Comb(Comb(Const("DIV",_),Comb(Const("bignum_of_wordlist",_),_)),
           Comb(Comb(Const("EXP",_),_),_))) ->
      (RAND_CONV(RAND_CONV(RAND_CONV NUM_REDUCE_CONV)) THENC
       C448S_WL_ODD_NUM_CONV) tm
  | _ -> failwith "C448S_WL_ODD_CONV";;

(* the carry-free form of the sign spread (sub of the code) *)

let C448S_SPREAD = prove
 (`!y:int64.
     word_sub (word_shl (word_and y (word 2314885530818453536)) 3)
              (word_ushr (word_and y (word 2314885530818453536)) 5) =
     word_or (word_ushr (word_and y (word 2314885530818453536)) 5)
      (word_or (word_ushr (word_and y (word 2314885530818453536)) 4)
       (word_or (word_ushr (word_and y (word 2314885530818453536)) 3)
        (word_or (word_ushr (word_and y (word 2314885530818453536)) 2)
         (word_or (word_ushr (word_and y (word 2314885530818453536)) 1)
          (word_or (word_and y (word 2314885530818453536))
           (word_or (word_shl (word_and y (word 2314885530818453536)) 1)
                    (word_shl (word_and y (word 2314885530818453536))
                     2)))))))`,
  BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hidden abbreviations: c448s_records_hide p <=> p keeps the defining       *)
(* equations of the abbreviated values away from the simulator's rewriting   *)
(* (it rewrites with the assumptions).                                       *)
(* ------------------------------------------------------------------------- *)

let c448s_records_hide = new_definition
 `c448s_records_hide (p:bool) <=> p`;;

let c448s_unhide th = EQ_MP (SPEC (rand(concl th)) c448s_records_hide) th;;

let c448s_is_read_eq tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),_) -> true
  | _ -> false;;

let c448s_read_comp tm = rand(rator(lhs tm));;

let c448s_is_hidden tm =
  match tm with Comb(Const("c448s_records_hide",_),_) -> true | _ -> false;;

let c448s_find_read c asl =
  snd(find (fun (_,th) -> let tm = concl th in
              c448s_is_read_eq tm && c448s_read_comp tm = c) asl);;

let c448s_value c (asl,w) = rhs(concl(c448s_find_read c asl));;

(* Abbreviate the value e0 of component c (after rewriting it to e by conv)  *)
(* as the fresh variable name: the fact read c s = e0 is replaced by         *)
(* read c s = v and the hidden c448s_records_hide (e = v) is added. Only     *)
(* that fact is touched (e is a new value, in no other assumption); the      *)
(* justification instantiates v := e and discharges both new assumptions.    *)

let C448S_ABBREV_HIDE_TAC c name (conv:conv) : tactic = fun (asl,w) ->
  let rth = c448s_find_read c asl in
  let e0 = rhs(concl rth) in
  let eth = conv e0 in
  let e = rhs(concl eth) in
  let v = mk_var(name,type_of e) in
  let heq = mk_comb(`c448s_records_hide`,mk_eq(e,v)) in
  let newr = mk_eq(lhs(concl rth),v) in
  let asl' = ("",ASSUME newr)::("",ASSUME heq)::
             filter (fun (_,th) -> not(th == rth)) asl in
  null_meta,[asl',w],
  fun i ths ->
    let th1 = INST [e,v] (hd ths) in
    let hrefl = EQ_MP (SYM(SPEC (mk_eq(e,e)) c448s_records_hide)) (REFL e) in
    PROVE_HYP (TRANS rth eth) (PROVE_HYP hrefl th1);;

let C448S_FILTER_ASM_TAC p : tactic = fun (asl,w) ->
  ALL_TAC (filter (fun (_,th) -> p (concl th)) asl,w);;

(* ------------------------------------------------------------------------- *)
(* XOR normal forms: (c, atoms) means c XOR a1 XOR ... XOR am, atoms sorted. *)
(* ------------------------------------------------------------------------- *)

let rec c448s_symdiff l1 l2 =
  match l1, l2 with
    [], l -> l
  | l, [] -> l
  | a::t1, b::t2 ->
      let c = compare a b in
      if c = 0 then c448s_symdiff t1 t2
      else if c < 0 then a :: c448s_symdiff t1 l2
      else b :: c448s_symdiff l1 t2;;

let rec c448s_xev tm =
  match tm with
    Const("T",_) -> (true,[])
  | Const("F",_) -> (false,[])
  | Comb(Const("~",_),p) -> let (c,a) = c448s_xev p in (not c,a)
  | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
      let (c1,a1) = c448s_xev p and (c2,a2) = c448s_xev q in
      (c1 = c2, c448s_symdiff a1 a2)
  | Comb(Comb(Const("/\\",_),p),q) ->
      let (c1,a1) = c448s_xev p and (c2,a2) = c448s_xev q in
      if a1 = [] then (if c1 then (c2,a2) else (false,[]))
      else if a2 = [] then (if c2 then (c1,a1) else (false,[]))
      else failwith "c448s_xev: nonlinear"
  | Comb(Comb(Const("\\/",_),p),q) ->
      let (c1,a1) = c448s_xev p and (c2,a2) = c448s_xev q in
      if a1 = [] then (if c1 then (true,[]) else (c2,a2))
      else if a2 = [] then (if c2 then (true,[]) else (c1,a1))
      else failwith "c448s_xev: nonlinear"
  | Comb(Comb(Const("==>",_),p),q) ->
      let (c1,a1) = c448s_xev p and (c2,a2) = c448s_xev q in
      if a1 = [] then (if c1 then (c2,a2) else (true,[]))
      else if a2 = [] then (if c2 then (true,[]) else (not c1,a1))
      else failwith "c448s_xev: nonlinear"
  | _ -> (false,[tm]);;

let c448s_xor_term (c,atoms) =
  match atoms with
    [] -> if c then `T` else `F`
  | a::rest ->
      let base = List.fold_left (fun x b -> mk_neg(mk_iff(x,b))) a rest in
      if c then mk_neg base else base;;

let C448S_XOR_CANON_CONV tm =
  let ct = c448s_xor_term (c448s_xev tm) in
  if ct = tm then REFL tm else TAUT (mk_iff(tm,ct));;

(* ------------------------------------------------------------------------- *)
(* Bit theorems |- bit i v <=> canon for the abbreviated values v, from      *)
(* their hidden definitions, cached. Constant-false parts are pruned before  *)
(* the bits of the operands are expanded.                                    *)
(* ------------------------------------------------------------------------- *)

let c448s_bit64 = `bit:num->int64->bool`;;

let c448s_defs = (Hashtbl.create 1000 : (term,thm) Hashtbl.t);;
let c448s_bitcache = (Hashtbl.create 10000 : (term * int,thm) Hashtbl.t);;

let c448s_load_defs asl =
  Hashtbl.reset c448s_defs; Hashtbl.reset c448s_bitcache;
  List.iter (fun (_,th) ->
    let tm = concl th in
    if c448s_is_hidden tm && is_eq (rand tm) then
      let v = rhs(rand tm) in
      if is_var v then Hashtbl.replace c448s_defs v
        (c448s_unhide(ASSUME tm))) asl;;

let C448S_PRUNE_CONV =
  PURE_REWRITE_CONV[AND_CLAUSES; OR_CLAUSES; NOT_CLAUSES; EQ_CLAUSES;
                    IMP_CLAUSES];;

(* bit i w = F for a 64-bit w and a numeral i >= 64 *)

let C448S_BIT_OOR_CONV =
  let pth = prove
   (`!w:int64 i. 64 <= i ==> (bit i w <=> F)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BIT_TRIVIAL THEN
    ASM_REWRITE_TAC[DIMINDEX_64]) in
  fun tm ->
    match tm with
      Comb(Comb(Const("bit",_),n),w) when is_numeral n &&
          type_of w = `:int64` && dest_small_numeral n >= 64 ->
        MP (SPECL [w; n] pth)
           (EQT_ELIM(NUM_LE_CONV
              (mk_comb(mk_comb(`(<=):num->num->bool`,`64`),n))))
    | _ -> failwith "C448S_BIT_OOR_CONV";;

let C448S_BIT_CONV = BIT_WORD_CONV ORELSEC C448S_BIT_OOR_CONV;;

let rec c448s_bit_thm v i =
  try Hashtbl.find c448s_bitcache (v,i) with Not_found ->
  let def = Hashtbl.find c448s_defs v in
  let btm = mk_comb(c448s_bit64,mk_small_numeral i) in
  let th0 = AP_TERM btm (SYM def) in
  let th1 = (TOP_DEPTH_CONV C448S_BIT_CONV THENC C448S_PRUNE_CONV)
              (rhs(concl th0)) in
  let th2 = ONCE_DEPTH_CONV c448s_atom_conv (rhs(concl th1)) in
  let th3 = C448S_XOR_CANON_CONV (rhs(concl th2)) in
  let th = TRANS th0 (TRANS th1 (TRANS th2 th3)) in
  Hashtbl.add c448s_bitcache (v,i) th; th
and c448s_atom_conv tm =
  match tm with
    Comb(Comb(Const("bit",_),n),(Var(_,_) as u)) when Hashtbl.mem
      c448s_defs u ->
      c448s_bit_thm u (dest_small_numeral n)
  | _ -> failwith "c448s_atom_conv";;

(* ------------------------------------------------------------------------- *)
(* The right-hand sides: bits of c448s_idxv u m / c448s_mskv u m as XOR      *)
(* forms over bits of the words u_0 .. u_7, given the assumption             *)
(* |- bignum_of_wordlist [u_0; ...; u_7] = u.                                *)
(* ------------------------------------------------------------------------- *)

let c448s_rhs_bit_thm bth lemma u m i =
  let ith = mk_small_numeral i in
  let th1 = SPECL [u; m; ith] lemma in
  let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
  CONV_RULE (RAND_CONV
    (PURE_REWRITE_CONV[GSYM bth] THENC
     ONCE_DEPTH_CONV C448S_WL_ODD_CONV THENC NUM_REDUCE_CONV THENC
     C448S_PRUNE_CONV THENC C448S_XOR_CANON_CONV)) th2;;

let c448s_lhs_bit_thm hi lo i =
  let jtm = mk_comb(mk_comb(`word_join:int64->int64->int128`,hi),lo) in
  let btm = mk_comb(mk_comb(`bit:num->int128->bool`,mk_small_numeral i),jtm) in
  let th1 = BIT_WORD_CONV btm in
  let th2 = ONCE_DEPTH_CONV c448s_atom_conv (rhs(concl th1)) in
  TRANS th1 th2;;

(* |- word_join hi lo = recc u m from the 128 bit theorems *)

let c448s_record_thm bth lemma recc u m hi lo =
  let jtm = mk_comb(mk_comb(`word_join:int64->int64->int128`,hi),lo) in
  let rtm = mk_comb(mk_comb(recc,u),m) in
  let eth = CONV_RULE (RAND_CONV(ONCE_DEPTH_CONV DIMINDEX_CONV))
              (ISPECL [jtm; rtm] WORD_EQ_BITS_ALT) in
  let cth = CONV_RULE (RAND_CONV NUM_REDUCE_CONV)
              (EXPAND_CASES_CONV (rhs(concl eth))) in
  let ths = map (fun i ->
    let lth = c448s_lhs_bit_thm hi lo i
    and rth = c448s_rhs_bit_thm bth lemma u m i in
    let l = rhs(concl lth) and r = rhs(concl rth) in
    let bridge = if l = r then REFL l else TAUT (mk_iff(l,r)) in
    TRANS lth (TRANS bridge (SYM rth))) (0--127) in
  let conj = end_itlist CONJ ths in
  let tth =
    if concl conj = rhs(concl cth) then conj
    else EQT_ELIM(PURE_REWRITE_CONV (ths @ [REFL_CLAUSE; AND_CLAUSES])
                    (rhs(concl cth))) in
  EQ_MP (SYM eth) (EQ_MP (SYM cth) tth);;

(* ------------------------------------------------------------------------- *)
(* Memory facts of the stack: reads at stackpointer + n.                     *)
(* ------------------------------------------------------------------------- *)

let c448s_read128_tmpl =
  `read (memory :> bytes128 (a:int64)) (s:armstate)`;;

let c448s_spaddr n =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral n));;

(* for read (memory :> bytesN (word_add stackpointer (word n))) s = x with   *)
(* N = sz (a string), the offset n                                           *)

let c448s_mem_offset sz tm =
  if not(c448s_is_read_eq tm) then failwith "c448s_mem_offset" else
  match c448s_read_comp tm with
    Comb(Comb(Const(":>",_),Const("memory",_)),
         Comb(Const(b,_),Comb(Comb(Const("word_add",_),sp),
                              Comb(Const("word",_),nt))))
      when b = sz && sp = `stackpointer:int64` && is_numeral nt ->
      dest_small_numeral nt
  | _ -> failwith "c448s_mem_offset";;

let c448s_is_mem64 tm = can (c448s_mem_offset "bytes64") tm;;

(* merge the bytes64 facts of the current state at stackpointer + n,         *)
(* stackpointer + n + 8 (n >= 1824, 16 | n: the stored pairs) into bytes128  *)
(* facts, dropping the bytes64 ones                                          *)

let C448S_MERGE_STORES_TAC : tactic = fun (asl,w as gl) ->
  let st = rand(lhs(concl(c448s_find_read `PC` asl))) in
  let facts = filter (fun th -> let c = concl th in
      try c448s_mem_offset "bytes64" c >= 1824 && rand(lhs c) = st
      with Failure _ -> false) (map snd asl) in
  if facts = [] then ALL_TAC gl else
  let ns = map (c448s_mem_offset "bytes64" o concl) facts in
  let lows = filter (fun n -> n mod 16 = 0 && mem (n + 8) ns) ns in
  let merged = flat (map (fun n -> [n; n + 8]) lows) in
  let mk n =
    let rtm = vsubst [c448s_spaddr n,`a:int64`; st,`s:armstate`]
                c448s_read128_tmpl in
    CONV_RULE (RAND_CONV(PURE_REWRITE_CONV facts))
              (READ_MEMORY_MERGE_CONV 1 rtm) in
  (MAP_EVERY (ASSUME_TAC o mk) lows THEN
   C448S_FILTER_ASM_TAC (fun tm ->
     not(try mem (c448s_mem_offset "bytes64" tm) merged && rand(lhs tm) = st
         with Failure _ -> false))) gl;;

(* ------------------------------------------------------------------------- *)
(* Simulation: after each step, a new value of a register X4 .. X16 is       *)
(* rewritten carry-free (C448S_SPREAD) and abbreviated (hidden), except      *)
(* variables, numerals and the two intermediate sign-spread forms (kept so   *)
(* that the sub matches C448S_SPREAD); a stored pair is merged into a        *)
(* bytes128 fact. The simulator runs with the hidden assumptions set aside.  *)
(* ------------------------------------------------------------------------- *)

let c448s_swar_regs =
  [`X4`;`X5`;`X6`;`X7`;`X8`;`X9`;`X10`;`X11`;`X12`;`X13`;`X14`;`X15`;`X16`];;

let c448s_is_word_numeral e =
  match e with Comb(Const("word",_),n) -> is_numeral n | _ -> false;;

let c448s_signmask = `word 2314885530818453536:int64`;;

let c448s_skip_form e =
  match e with
    Comb(Comb(Const("word_and",_),_),m) -> m = c448s_signmask
  | Comb(Comb(Const("word_shl",_),Comb(Comb(Const("word_and",_),_),m)),_) ->
      m = c448s_signmask
  | _ -> false;;

let c448s_swar_values gl =
  map (fun r -> try Some(c448s_value r gl) with Failure _ -> None)
      c448s_swar_regs;;

(* run tac with the hidden assumptions set aside (they are state-free and    *)
(* not needed by the simulator); they are put back in the subgoals           *)

let C448S_HIDDEN_ASIDE_TAC (tac:tactic) : tactic = fun (asl,w) ->
  let aside, rest = partition (fun (_,th) -> c448s_is_hidden(concl th)) asl in
  let (mv,gls,just) = tac (rest,w) in
  (mv, map (fun (asl',w') -> (asl' @ aside,w')) gls, just);;

let C448S_SWAR_STEP_TAC execth k : tactic = fun gl ->
  let before = c448s_swar_values gl in
  (C448S_HIDDEN_ASIDE_TAC (ARM_STEPS_TAC execth [k]) THEN
   (fun gl' ->
      let after = c448s_swar_values gl' in
      let cands = map fst (filter (fun (r,(b,a)) ->
         match a with
           Some e -> b <> a && not(is_var e) &&
                     not(c448s_is_word_numeral e) && not(c448s_skip_form e)
         | None -> false) (zip c448s_swar_regs (zip before after))) in
      MAP_EVERY (fun r ->
         C448S_ABBREV_HIDE_TAC r
           ("v" ^ string_of_int k ^ "_" ^ fst(dest_const r))
           (TRY_CONV(ONCE_DEPTH_CONV(REWR_CONV C448S_SPREAD))))
        cands gl') THEN
   C448S_MERGE_STORES_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* The end: the record equations of the 5 blocks from the stored pairs (the  *)
(* bytes128 facts, word_join hi lo), the facts rewritten with them, and the  *)
(* hidden definitions and the input words' facts dropped.                    *)
(* ------------------------------------------------------------------------- *)

let C448S_RECORDS_FINISH_TAC : tactic = fun (asl,w as gl) ->
  c448s_load_defs asl;
  let bth = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && rhs c = `u:num` &&
     (try fst(dest_const(rator(lhs c))) = "bignum_of_wordlist"
      with Failure _ -> false)) asl) in
  let st = rand(lhs(concl(c448s_find_read `PC` asl))) in
  let m128 = filter (fun th -> let c = concl th in
     can (c448s_mem_offset "bytes128") c && rand(lhs c) = st) (map snd asl) in
  let rd128 n =
    match rhs(concl(find (fun th ->
             c448s_mem_offset "bytes128" (concl th) = n) m128)) with
      Comb(Comb(Const("word_join",_),hi),lo) -> hi,lo
    | _ -> failwith "C448S_RECORDS_FINISH_TAC: stored pair" in
  let recths = flat (map (fun r ->
    let b = 1824 + 96 * r and mt = mk_small_numeral (4 - r) in
    let hi,lo = rd128 b and hi',lo' = rd128 (b + 16) in
    [c448s_record_thm bth C448S_IDXV_BIT `c448s_idxv` `u:num` mt hi lo;
     c448s_record_thm bth C448S_MSKV_BIT `c448s_mskv` `u:num` mt hi' lo'])
    (0--4)) in
  let ths = map (CONV_RULE (RAND_CONV(PURE_REWRITE_CONV recths THENC
                                      WORD_REDUCE_CONV))) m128 in
  (C448S_FILTER_ASM_TAC (fun tm ->
     not(c448s_is_hidden tm) && not(c448s_is_mem64 tm) &&
     not(can (c448s_mem_offset "bytes128") tm)) THEN
   MAP_EVERY ASSUME_TAC ths) gl;;

(* ------------------------------------------------------------------------- *)
(* The whole piece.                                                          *)
(* ------------------------------------------------------------------------- *)

let C448S_RECORDS_TAC execth : tactic =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "u_"
   `bignum_from_memory (word_add stackpointer (word 1024),8) s0` THEN
  ARM_STEPS_TAC execth (1--10) THEN
  MAP_EVERY (C448S_SWAR_STEP_TAC execth) (11--340) THEN
  C448S_RECORDS_FINISH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

(* ========================================================================= *)
(* The TBL loop-body piece (.text offset 0x6e0, 562 instructions: the record *)
(* load, 4 sections of 140 instructions, add x3, x3, #64).                   *)
(*                                                                           *)
(* Method: one symbolic simulation of the whole piece with hooks run after   *)
(* each instruction (C448S_TB_HOOK_TAC):                                     *)
(*  - tbl: the 16-byte result is put as c448s_tblsel (c448s_plane q k) ix    *)
(*    (both sides brought to the same join tree of bytes);                   *)
(*  - eor: written word_xor (c448s_tblsel ...) mk;                           *)
(*  - before the zip network the 16 plane values are abbreviated (hidden) as *)
(*    pl<16c+r>; the zip1/zip2 and add results are kept as join trees of     *)
(*    bytes word_subword pl<k> (8L,8) (subwords simplified at each step);    *)
(*  - str: the stored value is rewritten to c448s_chunk q ix mk c i by       *)
(*    expanding c448s_chunk and folding the plane equations.                 *)
(* The table precondition is kept as one fact c448s_tb_tabat tp q s0 and     *)
(* the 32 chunk facts of a section are derived from it at the section start  *)
(* (C448S_TB_TABAT_FRAME, via the MAYCHANGE from s0); used chunk facts,      *)
(* plane equations and dead Q register facts are dropped as soon as          *)
(* possible. The step itself is the standard one with a cached MAYCHANGE     *)
(* update, and for the vector instructions a direct simplification of the    *)
(* new register fact.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Hidden abbreviations (c448s_tb_hide p <=> p keeps equations away from the *)
(* simulator's rewriting) and the table precondition as one fact about a     *)
(* state (it contains no read, so the stepping neither moves nor discards    *)
(* it; C448S_TB_TABAT_FRAME brings it to a later state).                     *)
(* ------------------------------------------------------------------------- *)

let c448s_tb_hide = new_definition
 `c448s_tb_hide (p:bool) <=> p`;;

let c448s_tb_tabat = new_definition
 `c448s_tb_tabat (tp:int64) (q:num->int128) (s:armstate) <=>
    !k. k < 128
        ==> read (memory :> bytes128 (word_add tp (word(16 * k)))) s = q k`;;

(* ------------------------------------------------------------------------- *)
(* The table facts survive the frame of the piece.                           *)
(* ------------------------------------------------------------------------- *)

let C448S_TB_CONTAINED_OFFSET = prove
 (`!(b:int64) m l n. m + l <= n ==> contained (word_add b (word m),l) (b,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `m + i:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]]);;

let C448S_TB_ORTH_TB = prove
 (`!tp:int64 bp:int64 k n.
        nonoverlapping (tp,2048) (bp,13504) /\ k < 128 /\ n + 64 <= 13504
        ==> orthogonal_components
             (memory :> bytes128 (word_add tp (word(16 * k))))
             (memory :> bytes(word_add bp (word n),64))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (tp:int64) (word(16 * k)),16)
                   (word_add (bp:int64) (word n),64)`
  MP_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`tp:int64`; `2048`; `bp:int64`; `13504`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC C448S_TB_CONTAINED_OFFSET THEN ASM_ARITH_TAC;
    REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN DISCH_TAC] THEN
  REWRITE_TAC[bytes128] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN
  CONJ_TAC THENL [CONV_TAC VALID_COMPONENT_CONV; ALL_TAC] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
  ASM_REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; DIMINDEX_64]);;

let C448S_TB_ORTH_TB0 = prove
 (`!tp:int64 bp:int64 k.
        nonoverlapping (tp,2048) (bp,13504) /\ k < 128
        ==> orthogonal_components
             (memory :> bytes128 (word_add tp (word(16 * k))))
             (memory :> bytes(bp,64))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`tp:int64`; `bp:int64`; `k:num`; `0`] C448S_TB_ORTH_TB) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let C448S_TB_MC_PRESERVE = prove
 (`!(cs:((S,B)component)list) s s'.
     MAYCHANGE cs s s'
     ==> !c:(S,A)component. ALL (orthogonal_components c) cs
                            ==> read c s' = read c s`,
  MESON_TAC[MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT]);;

(* the frame of the piece statement, as a function of bp *)

let c448s_tb_frame_tm =
  let tm = c448s_tblbody_goal `mc:byte list` in
  let _,bod = strip_forall tm in
  rand(rand bod);;

let C448S_TB_ORTH_TAC =
  FIRST [MATCH_MP_TAC C448S_TB_ORTH_TB0 THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         MATCH_MP_TAC C448S_TB_ORTH_TB THEN ASM_REWRITE_TAC[] THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         ORTHOGONAL_COMPONENTS_TAC];;

let C448S_TB_TABAT_FRAME =
  let tm = list_mk_forall([`tp:int64`; `bp:int64`; `q:num->int128`;
                           `s0:armstate`; `s1:armstate`],
    mk_imp(list_mk_conj[`nonoverlapping (tp:int64,2048) (bp:int64,13504)`;
                        list_mk_comb(c448s_tb_frame_tm,
                                     [`s0:armstate`; `s1:armstate`]);
                        `c448s_tb_tabat tp q s0`],
           `c448s_tb_tabat tp q s1`)) in
  let ctm = `memory :> bytes128 (word_add tp (word(16 * k)))` in
  prove(tm,
  REPEAT GEN_TAC THEN REWRITE_TAC[c448s_tb_tabat; seq] THEN STRIP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT(FIRST_X_ASSUM
          (MP_TAC o ISPEC ctm o MATCH_MP C448S_TB_MC_PRESERVE)) THEN
  REWRITE_TAC[ALL] THEN
  REPEAT(ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN C448S_TB_ORTH_TAC; DISCH_TAC]) THEN
  ASM_REWRITE_TAC[]);;

(* the constant of section 3 is that of section 0 (both in Q28) *)

let C448S_TB_KV3 = prove
 (`c448s_kv 3 = c448s_kv 0`,
  REWRITE_TAC[c448s_kv; c448s_kw] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Assumption utilities.                                                     *)
(* ------------------------------------------------------------------------- *)

let c448s_tb_unhide th = EQ_MP (SPEC (rand(concl th)) c448s_tb_hide) th;;

let c448s_tb_is_read_eq tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),_) -> true
  | _ -> false;;

let c448s_tb_read_comp tm = rand(rator(lhs tm));;

let c448s_tb_is_hidden tm =
  match tm with Comb(Const("c448s_tb_hide",_),_) -> true | _ -> false;;

let c448s_tb_is_memfact tm =
  c448s_tb_is_read_eq tm &&
  (match c448s_tb_read_comp tm with
     Comb(Comb(Const(":>",_),Const("memory",_)),_) -> true
   | _ -> false);;

let c448s_tb_is_qfact tm =
  c448s_tb_is_read_eq tm &&
  (match c448s_tb_read_comp tm with
     Const(n,_) -> String.length n >= 2 && n.[0] = 'Q' &&
       (try let k = int_of_string(String.sub n 1 (String.length n - 1)) in
            k <= 24 with Failure _ -> false)
   | _ -> false);;

let c448s_tb_head_is name tm =
  try fst(dest_const(fst(strip_comb tm))) = name with Failure _ -> false;;

let c448s_tb_find_read c asl =
  snd(find (fun (_,th) -> let tm = concl th in
              c448s_tb_is_read_eq tm && c448s_tb_read_comp tm = c) asl);;

let c448s_tb_value c asl = rhs(concl(c448s_tb_find_read c asl));;

let c448s_tb_hidden_eqs asl =
  map (fun (_,th) -> c448s_tb_unhide th)
      (filter (fun (_,th) -> c448s_tb_is_hidden(concl th)) asl);;

let c448s_tb_qreg n = mk_const("Q" ^ string_of_int n,[]);;

(* keep only the assumptions satisfying p *)

let C448S_TB_FILTER_ASM_TAC p : tactic = fun (asl,w) ->
  ALL_TAC (filter (fun (_,th) -> p (concl th)) asl,w);;

(* replace the assumption th0 by th *)

let C448S_TB_REPLACE_TAC th0 th : tactic =
  C448S_TB_FILTER_ASM_TAC (fun tm -> tm <> concl th0) THEN ASSUME_TAC th;;

(* abbreviate the value of component c as the variable name, hidden *)

let C448S_TB_ABBREV_HIDE_TAC c name : tactic = fun (asl,w as gl) ->
  let e = c448s_tb_value c asl in
  let v = mk_var(name,type_of e) in
  (ABBREV_TAC (mk_eq(v,e)) THEN
   RULE_ASSUM_TAC(fun th -> let tm = concl th in
     if is_eq tm && rhs tm = v && not(c448s_tb_is_read_eq tm)
     then EQ_MP (SYM (SPEC tm c448s_tb_hide)) th else th)) gl;;

(* the PC offset of the current state and the instruction there *)

let c448s_tb_pc_ofs asl =
  match c448s_tb_value `PC` asl with
    Comb(Const("word",_),Comb(Comb(Const("+",_),_),n)) -> dest_small_numeral n
  | Comb(Const("word",_),Var(_,_)) -> 0
  | _ -> failwith "c448s_tb_pc_ofs";;

let c448s_tb_ins_at execth ofs =
  match (snd execth).(ofs) with
    Some th -> rand(snd(dest_imp(snd(strip_forall(concl th)))))
  | None -> failwith "c448s_tb_ins_at";;

let c448s_tb_ins_name ins = fst(dest_const(fst(strip_comb ins)));;

(* ------------------------------------------------------------------------- *)
(* Normal forms: subwords of joins and of subwords simplified.               *)
(* ------------------------------------------------------------------------- *)

let C448S_TB_SUBWORD_CONV = TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV;;

(* c448s_tblsel (c448s_plane q k) ix as the simulator's TBL result *)

let C448S_TB_TBL_EXPAND_CONV =
  REWRITE_CONV[c448s_tblsel; c448s_plane] THENC NUM_REDUCE_CONV THENC
  REWRITE_CONV[usimd16; usimd8; usimd4; usimd2] THENC
  DEPTH_CONV BETA_CONV THENC DEPTH_CONV DIMINDEX_CONV THENC
  NUM_REDUCE_CONV THENC C448S_TB_SUBWORD_CONV;;

(* c448s_chunk q ix mk c i as the stored value, given the plane equations    *)
(* word_xor (c448s_tblsel (c448s_plane q k) ix) mk = pl<k> (or without the   *)
(* xor for r = 7, 15)                                                        *)

let C448S_TB_CHUNK_CONV eqs =
  REWRITE_CONV[c448s_chunk; c448s_selv; c448s_bytes16; C448S_TB_KV3] THENC
  DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC REWRITE_CONV[] THENC
  PURE_REWRITE_CONV eqs THENC
  REWRITE_CONV[simd2] THENC DEPTH_CONV DIMINDEX_CONV THENC
  C448S_TB_SUBWORD_CONV;;

(* ------------------------------------------------------------------------- *)
(* The hooks run after each instruction.                                     *)
(* ------------------------------------------------------------------------- *)

(* tbl vd, {va, vb}, v26: vd = c448s_tblsel (c448s_plane q k) ix, where va   *)
(* holds q(2k)                                                               *)

let C448S_TB_TBL_TAC rd ra : tactic = fun (asl,w as gl) ->
  let fth = c448s_tb_find_read rd asl in
  let qa = c448s_tb_value ra asl in
  let n = dest_small_numeral(rand qa) in
  let target = mk_comb(mk_comb(`c448s_tblsel`,
                 mk_comb(mk_comb(`c448s_plane`,rator qa),
                         mk_small_numeral(n / 2))),
                 c448s_tb_value `Q26` asl) in
  let eth = C448S_TB_TBL_EXPAND_CONV target in
  let nth = CONV_RULE (RAND_CONV C448S_TB_SUBWORD_CONV) fth in
  if rhs(concl nth) <> rhs(concl eth) then failwith "C448S_TB_TBL_TAC" else
  C448S_TB_REPLACE_TAC fth (TRANS nth (SYM eth)) gl;;

(* eor vd, vd, v27: put the mask second *)

let C448S_TB_EOR_TAC rd : tactic = fun (asl,w as gl) ->
  let fth = c448s_tb_find_read rd asl in
  let r = rhs(concl fth) in
  C448S_TB_REPLACE_TAC fth
    (TRANS fth (ISPECL [lhand r; rand r] WORD_XOR_SYM)) gl;;

(* ldp qa, qb, [x1], #32: drop the two table chunk facts just used *)

let C448S_TB_LDP_TAC ra rb : tactic = fun (asl,w as gl) ->
  let va = c448s_tb_value ra asl and vb = c448s_tb_value rb asl in
  C448S_TB_FILTER_ASM_TAC (fun tm ->
    not(c448s_tb_is_memfact tm && (rhs tm = va || rhs tm = vb))) gl;;

(* str qd, [x3, #off]: the stored value as c448s_chunk q ix mk c i (with     *)
(* off = 960 * (14 - i) + 16 * c); qd is dead afterwards                     *)

let C448S_TB_STR_TAC rd off : tactic = fun (asl,w as gl) ->
  let bp = c448s_tb_value `X3` asl in
  let addr = if off = 0 then bp else
    mk_comb(mk_comb(`word_add:int64->int64->int64`,bp),
            mk_comb(`word:num->int64`,mk_small_numeral off)) in
  let fth = snd(find (fun (_,th) -> let tm = concl th in
              c448s_tb_is_memfact tm &&
              (match c448s_tb_read_comp tm with
                 Comb(_,Comb(Const("bytes128",_),a)) -> a = addr
               | _ -> false)) asl) in
  let tth = snd(find (fun (_,th) ->
                 c448s_tb_head_is "c448s_tb_tabat" (concl th)) asl) in
  let qv = el 1 (snd(strip_comb(concl tth))) in
  let c = (off mod 960) / 16 and l = 14 - off / 960 in
  let target = list_mk_comb(`c448s_chunk`,
                 [qv; c448s_tb_value `Q26` asl; c448s_tb_value `Q27` asl;
                  mk_small_numeral c; mk_small_numeral l]) in
  let eth = C448S_TB_CHUNK_CONV (c448s_tb_hidden_eqs asl) target in
  let nth = CONV_RULE (RAND_CONV C448S_TB_SUBWORD_CONV) fth in
  if rhs(concl nth) <> rhs(concl eth) then failwith "C448S_TB_STR_TAC" else
  (C448S_TB_FILTER_ASM_TAC (fun tm -> tm <> concl fth &&
     not(c448s_tb_is_read_eq tm && c448s_tb_read_comp tm = rd)) THEN
   ASSUME_TAC (TRANS nth (SYM eth))) gl;;

let C448S_TB_HOOK_TAC ins : tactic =
  let nm = c448s_tb_ins_name ins and args = snd(strip_comb ins) in
  match nm with
    "arm_TBL2" -> C448S_TB_TBL_TAC (hd args) (el 1 args)
  | "arm_EOR_VEC" -> C448S_TB_EOR_TAC (hd args)
  | "arm_LDP" ->
      if el 2 args = `X1` then C448S_TB_LDP_TAC (hd args) (el 1 args)
      else ALL_TAC
  | "arm_STR" -> C448S_TB_STR_TAC (hd args)
                   (dest_small_numeral(rand(rand(el 2 args))))
  | _ -> ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The step. The MAYCHANGE assumption is kept equal to the frame F of the    *)
(* goal (after C448S_TB_COMPACT_MAYCHANGE_TAC): a write to c is absorbed by  *)
(* a cached |- MAYCHANGE [c] subsumed F and |- F ,, F = F. For the vector    *)
(* instructions the new register fact is simplified only by rewriting with   *)
(* the operand facts and C448S_TB_SUBWORD_CONV (not by                       *)
(* ASSEMBLER_SIMPLIFY_TAC, which is slow on the unsimplified zip results).   *)
(* ------------------------------------------------------------------------- *)

let C448S_TB_SUBSUMED_STEP = prove
 (`!(R:A->A->bool) C s0 s1.
     R ,, R = R /\ C subsumed R /\ (R ,, C) s0 s1 ==> R s0 s1`,
  REWRITE_TAC[FUN_EQ_THM; seq; subsumed] THEN MESON_TAC[]);;

let c448s_tb_mc_frame = ref `T`;;
let c448s_tb_mc_idem = ref TRUTH;;
let c448s_tb_mc_tbl = (Hashtbl.create 128 : (term, thm) Hashtbl.t);;

let c448s_tb_mc_set_frame f =
  if f = !c448s_tb_mc_frame then () else begin
    let ff = mk_icomb(mk_icomb(`(,,):(A->A->bool)->(A->A->bool)->(A->A->bool)`,
                               f), f) in
    c448s_tb_mc_idem := prove(mk_eq(ff, f), MAYCHANGE_IDEMPOT_TAC);
    Hashtbl.clear c448s_tb_mc_tbl;
    c448s_tb_mc_frame := f
  end;;

let c448s_tb_mc_sub mc =
  try Hashtbl.find c448s_tb_mc_tbl mc with Not_found ->
    let tm = mk_icomb(mk_icomb(`(subsumed):(A->A->bool)->(A->A->bool)->bool`,
                               mc), !c448s_tb_mc_frame) in
    let th = prove(tm, SUBSUMED_MAYCHANGE_TAC) in
    Hashtbl.add c448s_tb_mc_tbl mc th; th;;

let C448S_TB_MAYCHANGE_UPDATE_RULE uth th =
  let f = rator(rator(concl th)) in
  if f <> !c448s_tb_mc_frame then MAYCHANGE_UPDATE_RULE uth th else
  let rec basic tm =
    match tm with
      Comb(Comb(Comb(Const("write",_),c),y),s) ->
        let th1 = basic s in
        let th2 = ISPECL [c;y] (MATCH_MP MAYCHANGE_WRITE th1) in
        let s0 = rand(rator(concl th2)) and s1 = rand(concl th2) in
        let mc = rand(rator(rator(concl th2))) in
        MP (ISPECL [f; mc; s0; s1] C448S_TB_SUBSUMED_STEP)
           (CONJ !c448s_tb_mc_idem (CONJ (c448s_tb_mc_sub mc) th2))
    | _ -> th in
  let th' = basic (lhand(concl uth)) in
  EQ_MP (AP_TERM (rator(concl th')) uth) th';;

let C448S_TB_MAYCHANGE_STATE_UPDATE_TAC =
  DISCH_THEN(fun uth ->
    MP_TAC uth THEN
    FIRST_X_ASSUM(ASSUME_TAC o C448S_TB_MAYCHANGE_UPDATE_RULE uth o
           check(maychange_term o concl)));;

(* the standard step (as ARM_STEPS_TAC) with the cached MAYCHANGE update *)

let C448S_TB_ARM_STEP_TAC (mc_length_th,decode_ths) sname : tactic =
  ARM_BASIC_STEP_TAC decode_ths sname None THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  C448S_TB_MAYCHANGE_STATE_UPDATE_TAC THEN
  DISCH_THEN(fun th ->
    let thl = STATE_UPDATE_NEW_RULE th in
    if thl = [] then ALL_TAC else
    MP_TAC(end_itlist CONJ thl) THEN
    ASSEMBLER_SIMPLIFY_TAC THEN STRIP_TAC) THEN
  DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC;;

(* a vector register instruction with operand registers srcs *)

let C448S_TB_VEC_STEP_TAC (mc_length_th,decode_ths) srcs sname : tactic =
  fun (asl,w as gl) ->
  let sfacts = map (fun r -> c448s_tb_find_read r asl) srcs in
  (ARM_BASIC_STEP_TAC decode_ths sname None THEN
   NONSELFMODIFYING_STATE_UPDATE_TAC
     (MATCH_MP aligned_bytes_loaded_update mc_length_th) THEN
   ASSUMPTION_STATE_UPDATE_TAC THEN
   C448S_TB_MAYCHANGE_STATE_UPDATE_TAC THEN
   DISCH_THEN(fun th ->
     MAP_EVERY (fun th' -> ASSUME_TAC(CONV_RULE (RAND_CONV
                (PURE_REWRITE_CONV sfacts THENC C448S_TB_SUBWORD_CONV)) th'))
       (STATE_UPDATE_NEW_RULE th)) THEN
   DISCARD_OLDSTATE_TAC sname THEN CLARIFY_TAC) gl;;

let c448s_tb_vec_srcs ins =
  let nm = c448s_tb_ins_name ins and args = snd(strip_comb ins) in
  match nm with
    "arm_TBL2" -> Some [el 1 args; el 2 args; el 3 args]
  | "arm_EOR_VEC" | "arm_ZIP1" | "arm_ZIP2" | "arm_ADD_VEC" ->
       Some (setify [el 1 args; el 2 args])
  | _ -> None;;

let C448S_TB_STEP_TAC execth k : tactic = fun (asl,w as gl) ->
  let ins = c448s_tb_ins_at execth (c448s_tb_pc_ofs asl) in
  let sname = "s" ^ string_of_int k in
  let stac = match c448s_tb_vec_srcs ins with
      Some srcs -> C448S_TB_VEC_STEP_TAC execth srcs sname
    | None -> C448S_TB_ARM_STEP_TAC execth sname in
  (stac THEN C448S_TB_HOOK_TAC ins) gl;;

let C448S_TB_STEPS_TAC execth a b : tactic =
  MAP_EVERY (C448S_TB_STEP_TAC execth) (a--b);;

(* ------------------------------------------------------------------------- *)
(* Sections.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* the accumulated MAYCHANGE replaced by the goal's frame (and the frame of *)
(* the cached update set to it)                                              *)

let C448S_TB_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let f = rator(rator(find maychange_term (conjuncts bod))) in
  c448s_tb_mc_set_frame f;
  if rator(rator(concl mth)) = f then ALL_TAC gl else
  (SUBGOAL_THEN (mk_comb(mk_comb(f, s0), sn)) ASSUME_TAC THENL
    [MONOTONE_MAYCHANGE_TAC;
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl mth))]) gl;;

(* the table chunk facts k = 32c .. 32c + 31 at the current state *)

let C448S_TB_SECTION_START_TAC c : tactic =
  C448S_TB_COMPACT_MAYCHANGE_TAC THEN
  (fun (asl,w as gl) ->
    let mth = snd(find (maychange_term o concl o snd) asl) in
    let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
    let tth = snd(find (fun (_,th) -> let tm = concl th in
                 c448s_tb_head_is "c448s_tb_tabat" tm && rand tm = s0) asl) in
    let tp = hd(snd(strip_comb(concl tth)))
    and q = el 1 (snd(strip_comb(concl tth))) in
    let nth = snd(find (fun (_,th) -> let tm = concl th in
                 c448s_tb_head_is "nonoverlapping" tm &&
                 fst(dest_pair(hd(snd(strip_comb tm)))) = tp) asl) in
    let bp = fst(dest_pair(el 1 (snd(strip_comb(concl nth))))) in
    let fth = MP (SPECL [tp; bp; q; s0; sn] C448S_TB_TABAT_FRAME)
                 (CONJ nth (CONJ mth tth)) in
    let ath = REWRITE_RULE[c448s_tb_tabat] fth in
    let facts = map (fun k ->
      let th1 = SPEC (mk_small_numeral k) ath in
      let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
      let th3 = CONV_RULE (ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
      if k = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3)
      ((32 * c)--(32 * c + 31)) in
    MAP_EVERY ASSUME_TAC facts gl);;

(* section c (140 instructions from step k0): 16 ldp/tbl(/eor), the 16       *)
(* plane values abbreviated (hidden) as pl<16c+r>, 64 zip1/zip2, 15          *)
(* add/str; then the plane equations and the dead Q facts are dropped        *)

let C448S_TB_SECTION_TAC execth c k0 : tactic =
  C448S_TB_SECTION_START_TAC c THEN
  C448S_TB_STEPS_TAC execth k0 (k0 + 45) THEN
  MAP_EVERY (fun r -> C448S_TB_ABBREV_HIDE_TAC (c448s_tb_qreg r)
                        ("pl" ^ string_of_int (16 * c + r))) (0--15) THEN
  C448S_TB_STEPS_TAC execth (k0 + 46) (k0 + 139) THEN
  C448S_TB_FILTER_ASM_TAC (fun tm ->
    not(c448s_tb_is_hidden tm) && not(c448s_tb_is_qfact tm));;

(* ------------------------------------------------------------------------- *)
(* The piece.                                                                *)
(* ------------------------------------------------------------------------- *)

let C448S_TBLBODY_TAC execth : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM c448s_tb_tabat] o
                check (is_forall o concl)) THEN
  C448S_TB_COMPACT_MAYCHANGE_TAC THEN
  C448S_TB_STEPS_TAC execth 1 1 THEN
  C448S_TB_FILTER_ASM_TAC (not o c448s_tb_is_memfact) THEN
  C448S_TB_SECTION_TAC execth 0 2 THEN
  C448S_TB_SECTION_TAC execth 1 142 THEN
  C448S_TB_SECTION_TAC execth 2 282 THEN
  C448S_TB_SECTION_TAC execth 3 422 THEN
  C448S_TB_STEPS_TAC execth 562 562 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(EXPAND_CASES_CONV THENC ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
           NUM_REDUCE_CONV THENC REWRITE_CONV[WORD_ADD_0]) THEN
  ASM_REWRITE_TAC[];;

(* ========================================================================= *)
(* The selection theorem for the table (c448s_table_sel_goal): the parts     *)
(* c448s_part selected by the loop of TBL lookups (with the records          *)
(* c448s_idxv, c448s_mskv) from the table represent, in Niels form with      *)
(* limbs <= 2 * (2^56 - 1), the signed comb digit point group_zpow           *)
(* edwards448_group F_448 (edwards448_comb_comb u m i).                      *)
(*                                                                           *)
(* Method. c448s_tsel_ptable is the table as a function of the entries:      *)
(* part t holds, for entry e, (v + 2^223) MOD p_448 (c448s_tsel_tabn t e)    *)
(* for the coordinate v = x, y, d * x * y mod p_448 (c448s_tsel_coord) of    *)
(* the affine point of entry e of block 4 - t DIV 3, as 8 radix-2^56 limbs   *)
(* in 64-bit words, stored as 64 byte planes of 32 bytes. Everything except  *)
(* the identity "data = c448s_tsel_ptable" is proved generically             *)
(* (C448S_TABLE_SEL_GEN: the TBL/XOR/add byte algebra, the digits, the       *)
(* negation algebra and the group facts); C448S_TABLE_SEL_TAC proves that    *)
(* identity by evaluating c448s_tsel_ptable to an explicit byte list in      *)
(* linear time (cached, so a second table constant with the same bytes,      *)
(* e.g. curve448_x448base_alt_table_data, costs only the comparison) and     *)
(* comparing it with the data definition.                                    *)
(*                                                                           *)
(* The affine entries are computed as in common/edwards448_signed_comb.ml    *)
(* (same doubling/addition schedule and theorem shapes as                    *)
(* EDWARDS448_COMB_ENTRY_THM), but each step is proved by                    *)
(* C448S_TSEL_DBL_RULE or C448S_TSEL_ADD_RULE from congruences between       *)
(* numerals below p_448 (using d_448 == -39081 and reducing the products     *)
(* x * y first), about ten times faster than EDWARDS448_COMB_ADD_RULE.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The table as a function of the entries.                                   *)
(* ------------------------------------------------------------------------- *)

let c448s_tsel_lconcat = define
 `c448s_tsel_lconcat ([]:(A list)list) = [] /\
  c448s_tsel_lconcat (CONS (h:A list) t) = APPEND h (c448s_tsel_lconcat t)`;;

(* coordinate g (x, y, k = d * x * y mod p_448 for g = 0, 1, 2) of the       *)
(* affine point of entry e of block m                                        *)

let c448s_tsel_coord = new_definition
 `c448s_tsel_coord m e g =
    num_of_int
     (if g = 0
      then FST(group_zpow edwards448_group F_448 (edwards448_comb_entry m e))
      else if g = 1
      then SND(group_zpow edwards448_group F_448 (edwards448_comb_entry m e))
      else (&d_448 *
            FST(group_zpow edwards448_group F_448
                  (edwards448_comb_entry m e)) *
            SND(group_zpow edwards448_group F_448
                  (edwards448_comb_entry m e))) rem &p_448)`;;

(* the stored value (v + 2^223 mod p_448) of entry e of part t *)

let c448s_tsel_tabn = new_definition
 `c448s_tsel_tabn t e =
    (c448s_tsel_coord (4 - t DIV 3) e (t MOD 3) + 2 EXP 223) MOD p_448`;;

(* the 8 radix-2^56 limbs of n *)

let c448s_tsel_limbs = new_definition
 `c448s_tsel_limbs n =
    MAP (\j. (n DIV 2 EXP (56 * j)) MOD 2 EXP 56) (list_of_seq (\j. j) 8)`;;

(* the 64 byte planes of a list of limb lists: plane p is byte p MOD 8 of    *)
(* limb p DIV 8 of the elements, in order                                    *)

let c448s_tsel_bplanes = new_definition
 `c448s_tsel_bplanes (l:(num list)list) =
    c448s_tsel_lconcat
     (MAP (\p. MAP (\c. word((EL (p DIV 8) c DIV 2 EXP (8 * (p MOD 8)))
                             MOD 256):byte) l)
          (list_of_seq (\p. p) 64))`;;

(* the whole table: 15 parts of 64 planes of 32 bytes *)

let c448s_tsel_ptable = new_definition
 `c448s_tsel_ptable =
    c448s_tsel_lconcat
     (MAP (\t. c448s_tsel_bplanes
                (MAP (\e. c448s_tsel_limbs (c448s_tsel_tabn t e))
                     (list_of_seq (\e. e) 32)))
          (list_of_seq (\t. t) 15))`;;

(* byte p (p < 64) of the stored radix-2^56 form of n: byte p MOD 8 of       *)
(* the 64-bit word holding limb p DIV 8                                      *)

let c448s_tsel_r56byte = new_definition
 `c448s_tsel_r56byte n p =
    ((n DIV 2 EXP (56 * (p DIV 8))) MOD 2 EXP 56 DIV 2 EXP (8 * (p MOD 8)))
    MOD 256`;;

(* limb j of the selected coordinate (negated if nb) plus the constant *)

let c448s_tsel_sdig = new_definition
 `c448s_tsel_sdig nb n j =
    (if nb then 2 EXP 56 - 1 - (n DIV 2 EXP (56 * j)) MOD 2 EXP 56
     else (n DIV 2 EXP (56 * j)) MOD 2 EXP 56) + c448s_kw j`;;
(* ------------------------------------------------------------------------- *)
(* Generic list lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (c448s_tsel_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[c448s_tsel_lconcat; ALL; LENGTH; LENGTH_APPEND;
              MULT_CLAUSES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let C448S_TSEL_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (c448s_tsel_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; c448s_tsel_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let C448S_TSEL_LENGTH_BPLANES = prove
 (`!l. LENGTH (c448s_tsel_bplanes l) = 64 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[c448s_tsel_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:(num list)list)`;
                                rand(rand(lhand w))]
                          C448S_TSEL_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ARITH_TAC]);;

let C448S_TSEL_EL_BPLANES = prove
 (`!l p e. p < 64 /\ e < LENGTH l
           ==> EL (LENGTH l * p + e) (c448s_tsel_bplanes l) =
               word((EL (p DIV 8) (EL e l) DIV 2 EXP (8 * (p MOD 8)))
                    MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_tsel_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:(num list)list)`;
                                rand(rand(lhand w));
                                `p:num`; `e:num`] C448S_TSEL_EL_LCONCAT)) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let C448S_TSEL_LENGTH_LIMBS = prove
 (`!n. LENGTH(c448s_tsel_limbs n) = 8`,
  REWRITE_TAC[c448s_tsel_limbs; LENGTH_MAP; LENGTH_LIST_OF_SEQ]);;

let C448S_TSEL_EL_LIMBS = prove
 (`!n j. j < 8
         ==> EL j (c448s_tsel_limbs n) = (n DIV 2 EXP (56 * j)) MOD 2 EXP 56`,
  SIMP_TAC[c448s_tsel_limbs; EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let C448S_TSEL_LENGTH_PTABLE = prove
 (`LENGTH c448s_tsel_ptable = 30720`,
  REWRITE_TAC[c448s_tsel_ptable] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`2048`; rand(rand(lhand w))]
                          C448S_TSEL_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[C448S_TSEL_LENGTH_BPLANES; LENGTH_MAP;
                    LENGTH_LIST_OF_SEQ] THEN
    ARITH_TAC;
    ARITH_TAC]);;

let C448S_TSEL_EL_PTABLE = prove
 (`!t p e. t < 15 /\ p < 64 /\ e < 32
           ==> EL (2048 * t + 32 * p + e) c448s_tsel_ptable =
               word(c448s_tsel_r56byte (c448s_tsel_tabn t e) p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_tsel_ptable] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`2048`; rand(rand(lhand w));
                                `t:num`; `32 * p + e`]
                               C448S_TSEL_EL_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[C448S_TSEL_LENGTH_BPLANES; LENGTH_MAP;
                      LENGTH_LIST_OF_SEQ] THEN
      ARITH_TAC;
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ] THEN
  MP_TAC(ISPECL [`MAP (\e. c448s_tsel_limbs (c448s_tsel_tabn t e))
                      (list_of_seq (\e. e) 32)`; `p:num`; `e:num`]
         C448S_TSEL_EL_BPLANES) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ] THEN
  REWRITE_TAC[c448s_tsel_r56byte] THEN
  SUBGOAL_THEN `p DIV 8 < 8` (fun th -> SIMP_TAC[th; C448S_TSEL_EL_LIMBS]) THEN
  ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC);;

let C448S_TSEL_NUM_OF_BYTELIST_BYTE = prove
 (`!l i. i < LENGTH l
         ==> (num_of_bytelist l DIV 2 EXP (8 * i)) MOD 256 = val(EL i l:byte)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[num_of_bytelist; EL; HD; TL; LT_SUC] THEN
  DISCH_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `num_of_bytelist t` THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 + 8 * i`; EXP_ADD; GSYM DIV_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(h:byte)` THEN
    ASM_ARITH_TAC]);;

(* the bytes of a table equal to c448s_tsel_ptable *)

let C448S_TSEL_PTABLE_BYTE = prove
 (`!data. data = c448s_tsel_ptable
          ==> !t p e. t < 15 /\ p < 64 /\ e < 32
                      ==> (num_of_bytelist data DIV
                           2 EXP (8 * (2048 * t + 32 * p + e))) MOD 256 =
                          c448s_tsel_r56byte (c448s_tsel_tabn t e) p`,
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) C448S_TSEL_NUM_OF_BYTELIST_BYTE o
    lhand o snd) THEN
  REWRITE_TAC[C448S_TSEL_LENGTH_PTABLE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[C448S_TSEL_EL_PTABLE; VAL_WORD; DIMINDEX_8] THEN
  REWRITE_TAC[c448s_tsel_r56byte; ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]);;
(* ------------------------------------------------------------------------- *)
(* Word lemmas for the selection: bytes of the TBL results and lanes.        *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_SUBWORD_OUT = prove
 (`!(x:N word) pos len. dimindex(:N) <= pos
   ==> (word_subword x (pos,len):M word) = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_0] THEN
  ASM_MESON_TAC[BIT_TRIVIAL; ARITH_RULE `d <= p ==> d <= p + i:num`]);;

let C448S_TSEL_SUBWORD_OUT_CONV tm =
  let th = PART_MATCH (lhand o rand) C448S_TSEL_SUBWORD_OUT tm in
  MP th (EQT_ELIM ((DEPTH_CONV DIMINDEX_CONV THENC
                    NUM_REDUCE_CONV) (lhand(concl th))));;

let C448S_TSEL_SUBWORD_CONV =
  TOP_DEPTH_CONV
   (WORD_SIMPLE_SUBWORD_CONV ORELSEC C448S_TSEL_SUBWORD_OUT_CONV);;

let C448S_TSEL_BYTES16_BYTE = prove
 (`!f j. j < 16 ==> word_subword (c448s_bytes16 f) (8 * j,8):byte = f j`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[c448s_bytes16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC C448S_TSEL_SUBWORD_CONV THEN REWRITE_TAC[]);;

let C448S_TSEL_USIMD16_BYTE = prove
 (`!(f:byte->byte) ix j. j < 16
       ==> word_subword (usimd16 f ix) (8 * j,8):byte =
           f (word_subword ix (8 * j,8))`,
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[usimd16; usimd8; usimd4; usimd2] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC C448S_TSEL_SUBWORD_CONV THEN REWRITE_TAC[]);;

let C448S_TSEL_PLANE_SUBWORD = prove
 (`!q r e. e < 32
       ==> word_subword (c448s_plane q r) (8 * e,8):byte =
           word_subword (q(2 * r + e DIV 16):int128) (8 * (e MOD 16),8)`,
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[c448s_plane] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC C448S_TSEL_SUBWORD_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;

let C448S_TSEL_MOD_DIV_BYTE = prove
 (`!x a r. 8 * r + 8 <= a
           ==> ((x MOD 2 EXP a) DIV 2 EXP (8 * r)) MOD 256 =
               (x DIV 2 EXP (8 * r)) MOD 256`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`] THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  ASM_SIMP_TAC[ARITH_RULE `b <= a ==> MIN a b = b`]);;

let C448S_TSEL_TQ_BYTE = prove
 (`!tb t k r. r < 16
     ==> word_subword (c448s_tq tb t k) (8 * r,8):byte =
         word((tb DIV 2 EXP (8 * (2048 * t + 16 * k + r))) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_tq] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_8;
              DIMINDEX_128; ARITH_RULE `MIN 8 8 = 8`;
              ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[C448S_TSEL_MOD_DIV_BYTE;
               ARITH_RULE `r < 16 ==> 8 * r + 8 <= 128`] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB; ADD_ASSOC]);;

let C448S_TSEL_TQ_PLANE_BYTE = prove
 (`!tb t p e. e < 32
     ==> word_subword (c448s_plane (c448s_tq tb t) p) (8 * e,8):byte =
         word((tb DIV 2 EXP (8 * (2048 * t + 32 * p + e))) MOD 256)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[C448S_TSEL_PLANE_SUBWORD] THEN
  SIMP_TAC[C448S_TSEL_TQ_BYTE; MOD_LT_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN `2048 * t + 16 * (2 * p + e DIV 16) + e MOD 16 =
                2048 * t + 32 * p + e` SUBST1_TAC THENL
   [MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN ARITH_TAC; REFL_TAC]);;

(* byte r of section c of round i, the index lane being word e *)

let C448S_TSEL_SELV_BYTE = prove
 (`!tb t ix mk c i r e.
     i < 16 /\ r < 16 /\ e < 32 /\ word_subword ix (8 * i,8) = (word e:byte)
     ==> word_subword (c448s_selv (c448s_tq tb t) ix mk c i) (8 * r,8):byte =
         (if r MOD 8 = 7
          then word((tb DIV 2 EXP (8 * (2048 * t + 32 * (16 * c + r) + e)))
                    MOD 256)
          else word_xor
                (word((tb DIV 2 EXP (8 * (2048 * t + 32 * (16 * c + r) + e)))
                      MOD 256))
                (word_subword mk (8 * i,8)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_selv] THEN
  ASM_SIMP_TAC[C448S_TSEL_BYTES16_BYTE] THEN
  SUBGOAL_THEN `val(word e:byte) = e` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `e < 32` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[WORD_SUBWORD_XOR] THEN
  REWRITE_TAC[c448s_tblsel] THEN ASM_SIMP_TAC[C448S_TSEL_USIMD16_BYTE] THEN
  ASM_SIMP_TAC[C448S_TSEL_TQ_PLANE_BYTE]);;

let C448S_TSEL_XOR_255 = prove
 (`!x:byte. word_xor x (word 255) = word_not x`,
  CONV_TAC BITBLAST_RULE);;

let C448S_TSEL_VAL_MASKED = prove
 (`!b nb. val(word_xor (word(b MOD 256):byte)
                       (if nb then word 255 else word 0)) =
          if nb then 255 - b MOD 256 else b MOD 256`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[WORD_XOR_0; C448S_TSEL_XOR_255; VAL_WORD_NOT; VAL_WORD;
              DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL] THEN
  ARITH_TAC);;

let C448S_TSEL_DIGITS_BASE = prove
 (`!b n c. nsum(0..n) (\r. 2 EXP (b * r) * (c DIV 2 EXP (b * r)) MOD 2 EXP b) =
           c MOD 2 EXP (b * (n + 1))`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
  ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EXP; DIV_1]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `b * (SUC n + 1) = b * (n + 1) + b`; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; ARITH_RULE `SUC n = n + 1`] THEN ARITH_TAC);;

let C448S_TSEL_VAL_LANE = prove
 (`!(w:int128) j. j < 2
     ==> val(word_subword w (64 * j,64):int64) =
         nsum(0..7) (\s. 2 EXP (8 * s) *
                         val(word_subword w (8 * (8 * j + s),8):byte))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8; DIMINDEX_64;
              ARITH_RULE `MIN 8 8 = 8`; ARITH_RULE `MIN 64 64 = 64`] THEN
  REWRITE_TAC[ARITH_RULE `8 * (8 * j + s) = 64 * j + 8 * s`; EXP_ADD;
              GSYM DIV_DIV] THEN
  REWRITE_TAC[C448S_TSEL_DIGITS_BASE; ARITH_RULE `8 * (7 + 1) = 64`]);;

let C448S_TSEL_CHUNK_LANE = prove
 (`!q ix mk c i j. j < 2
     ==> word_subword (c448s_chunk q ix mk c i) (64 * j,64):int64 =
         word_add (word_subword (c448s_selv q ix mk c i) (64 * j,64))
                  (word(c448s_kw(2 * c + j)))`,
  MAP_EVERY X_GEN_TAC [`q:num->int128`; `ix:int128`; `mk:int128`;
                       `c:num`; `i:num`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[c448s_chunk; c448s_kv; simd2] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC C448S_TSEL_SUBWORD_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;
(* ------------------------------------------------------------------------- *)
(* Digits and the lane values.                                               *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_DIGITS_NOT_LEMMA = prove
 (`!b n c. nsum(0..n) (\r. 2 EXP (b * r) *
                           (2 EXP b - 1 - (c DIV 2 EXP (b * r)) MOD 2 EXP b)) +
           c MOD 2 EXP (b * (n + 1)) =
           nsum(0..n) (\r. 2 EXP (b * r) * (2 EXP b - 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM C448S_TSEL_DIGITS_BASE] THEN
  REWRITE_TAC[GSYM NSUM_ADD_NUMSEG; GSYM LEFT_ADD_DISTRIB] THEN
  MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `x < e ==> e - 1 - x + x = e - 1`) THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

(* the 7 low bytes of a 56-bit limb, plain or complemented, and its top byte *)

let C448S_TSEL_LIMB_BYTES = prove
 (`!L. L < 2 EXP 56
       ==> nsum(0..6) (\s. 2 EXP (8 * s) * (L DIV 2 EXP (8 * s)) MOD 256) =
           L /\
           nsum(0..6) (\s. 2 EXP (8 * s) *
                           (255 - (L DIV 2 EXP (8 * s)) MOD 256)) =
           2 EXP 56 - 1 - L /\
           (L DIV 2 EXP (8 * 7)) MOD 256 = 0`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; C448S_TSEL_DIGITS_BASE] THEN
    ASM_SIMP_TAC[ARITH_RULE `8 * (6 + 1) = 56`; MOD_LT];
    MATCH_MP_TAC(ARITH_RULE `a + b = c ==> a = c - b`) THEN
    MP_TAC(SPECL [`8`; `6`; `L:num`] C448S_TSEL_DIGITS_NOT_LEMMA) THEN
    ASM_SIMP_TAC[ARITH_RULE `8 * (6 + 1) = 56`; MOD_LT] THEN
    CONV_TAC(LAND_CONV(RAND_CONV EXPAND_NSUM_CONV)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
    ASM_SIMP_TAC[ARITH_RULE `8 * 7 = 56`; DIV_LT; MOD_0]]);;

let C448S_TSEL_KW_BOUND = prove
 (`!j. c448s_kw j < 2 EXP 56`,
  GEN_TAC THEN REWRITE_TAC[c448s_kw] THEN REPEAT COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

let C448S_TSEL_SDIG_BOUND = prove
 (`!nb n j. c448s_tsel_sdig nb n j <= 144115188075855870`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c448s_tsel_sdig] THEN
  MP_TAC(SPEC `j:num` C448S_TSEL_KW_BOUND) THEN
  MP_TAC(SPECL [`n DIV 2 EXP (56 * j)`; `2 EXP 56`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let C448S_TSEL_NSUM_ONES56 = prove
 (`nsum(0..7) (\r. 2 EXP (56 * r) * (2 EXP 56 - 1)) = 2 EXP 448 - 1`,
  CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let C448S_TSEL_SDIG_NSUM = prove
 (`!nb n. n < 2 EXP 448
          ==> nsum(0..7) (\j. 2 EXP (56 * j) * c448s_tsel_sdig nb n j) =
              (if nb then 2 EXP 448 - 1 - n else n) + (p_448 - 2 EXP 223)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[c448s_tsel_sdig; LEFT_ADD_DISTRIB; NSUM_ADD_NUMSEG] THEN
  BINOP_TAC THENL
   [ALL_TAC;
    CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
    REWRITE_TAC[c448s_kw; ARITH_EQ; p_448] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(ARITH_RULE `a + b = c ==> a = c - b`) THEN
    MP_TAC(SPECL [`56`; `7`; `n:num`] C448S_TSEL_DIGITS_NOT_LEMMA) THEN
    REWRITE_TAC[ARITH_RULE `56 * (7 + 1) = 448`; C448S_TSEL_NSUM_ONES56] THEN
    ASM_SIMP_TAC[MOD_LT];
    REWRITE_TAC[C448S_TSEL_DIGITS_BASE] THEN
    ASM_SIMP_TAC[ARITH_RULE `56 * (7 + 1) = 448`; MOD_LT]]);;
(* ------------------------------------------------------------------------- *)
(* The digits (64-bit words) of a selected part.                             *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_LIMB_NSUM = prove
 (`!L nb. L < 2 EXP 56
     ==> nsum(0..7) (\s. 2 EXP (8 * s) *
                       (if s = 7 then (L DIV 2 EXP (8 * s)) MOD 256
                        else if nb then 255 - (L DIV 2 EXP (8 * s)) MOD 256
                        else (L DIV 2 EXP (8 * s)) MOD 256)) =
         (if nb then 2 EXP 56 - 1 - L else L)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP C448S_TSEL_LIMB_BYTES) THEN
  W(fun (_,w) -> MP_TAC(ISPECL [rand(lhand w); `0`; `7`]
                                NSUM_CLAUSES_RIGHT)) THEN
  REWRITE_TAC[ARITH_RULE `0 < 7 /\ 0 <= 7 /\ 7 - 1 = 6`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
  SUBGOAL_THEN
   `nsum(0..6) (\s. 2 EXP (8 * s) *
                    (if s = 7 then (L DIV 2 EXP (8 * s)) MOD 256
                     else if nb then 255 - (L DIV 2 EXP (8 * s)) MOD 256
                     else (L DIV 2 EXP (8 * s)) MOD 256)) =
    nsum(0..6) (\s. 2 EXP (8 * s) *
                    (if nb then 255 - (L DIV 2 EXP (8 * s)) MOD 256
                     else (L DIV 2 EXP (8 * s)) MOD 256))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= 6 ==> ~(i = 7)`];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let C448S_TSEL_CHUNK_LANE_VAL = prove
 (`!tb t ix mk i e nb n c j.
     i < 16 /\ e < 32 /\ c < 4 /\ j < 2 /\
     word_subword ix (8 * i,8) = (word e:byte) /\
     word_subword mk (8 * i,8) = (if nb then word 255 else word 0:byte) /\
     (!p. p < 64
          ==> (tb DIV 2 EXP (8 * (2048 * t + 32 * p + e))) MOD 256 =
              c448s_tsel_r56byte n p)
     ==> val(word_subword (c448s_chunk (c448s_tq tb t) ix mk c i)
                          (64 * j,64):int64) =
         c448s_tsel_sdig nb n (2 * c + j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[C448S_TSEL_CHUNK_LANE; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[C448S_TSEL_VAL_LANE] THEN
  ABBREV_TAC `L = (n DIV 2 EXP (56 * (2 * c + j))) MOD 2 EXP 56` THEN
  SUBGOAL_THEN `L < 2 EXP 56` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s < 8
        ==> val(word_subword (c448s_selv (c448s_tq tb t) ix mk c i)
                             (8 * (8 * j + s),8):byte) =
            (if s = 7 then (L DIV 2 EXP (8 * s)) MOD 256
             else if nb then 255 - (L DIV 2 EXP (8 * s)) MOD 256
             else (L DIV 2 EXP (8 * s)) MOD 256)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) C448S_TSEL_SELV_BYTE o
      rand o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(8 * j + s) MOD 8 = s` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `j:num` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `16 * c + 8 * j + s`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[c448s_tsel_r56byte] THEN
    SUBGOAL_THEN `(16 * c + 8 * j + s) DIV 8 = 2 * c + j /\
                  (16 * c + 8 * j + s) MOD 8 = s`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `s:num`;
        MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2 * c + j`] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `s = 7` THEN
    ASM_REWRITE_TAC[C448S_TSEL_VAL_MASKED] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`;
                MOD_MOD_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum(0..7) (\s. 2 EXP (8 * s) *
       val(word_subword (c448s_selv (c448s_tq tb t) ix mk c i)
                        (8 * (8 * j + s),8):byte)) =
    nsum(0..7) (\s. 2 EXP (8 * s) *
       (if s = 7 then (L DIV 2 EXP (8 * s)) MOD 256
        else if nb then 255 - (L DIV 2 EXP (8 * s)) MOD 256
        else (L DIV 2 EXP (8 * s)) MOD 256))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `nb:bool`] C448S_TSEL_LIMB_NSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[c448s_tsel_sdig] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `2 * c + j` C448S_TSEL_KW_BOUND) THEN
  UNDISCH_TAC `L < 2 EXP 56` THEN
  SPEC_TAC(`c448s_kw (2 * c + j)`,`k:num`) THEN
  SPEC_TAC(`L:num`,`L:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* the 128-bit value split into two 64-bit lanes *)

let C448S_TSEL_VAL_INT128_SPLIT = prove
 (`!w:int128. val w = val(word_subword w (0,64):int64) +
                      2 EXP 64 * val(word_subword w (64,64):int64)`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_64; ARITH_RULE `MIN 64 64 = 64`;
              EXP; DIV_1] THEN
  MP_TAC(ISPEC `w:int128` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_128] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(w:int128) DIV 2 EXP 64 < 2 EXP 64` ASSUME_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ; GSYM EXP_ADD] THEN
    ASM_REWRITE_TAC[ARITH_RULE `64 + 64 = 128`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  MP_TAC(SPECL [`val(w:int128)`; `2 EXP 64`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let C448S_TSEL_BIGDIGIT_4X128 = prove
 (`!(w0:int128) (w1:int128) (w2:int128) (w3:int128) j.
     j < 8
     ==> bigdigit (val w0 + 2 EXP 128 * val w1 + 2 EXP 256 * val w2 +
                   2 EXP 384 * val w3) j =
         val(word_subword (EL (j DIV 2) [w0;w1;w2;w3])
                          (64 * (j MOD 2),64):int64)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `val(w0:int128) + 2 EXP 128 * val(w1:int128) +
    2 EXP 256 * val(w2:int128) + 2 EXP 384 * val(w3:int128) =
    bignum_of_wordlist
     [word_subword w0 (0,64):int64; word_subword w0 (64,64);
      word_subword w1 (0,64); word_subword w1 (64,64);
      word_subword w2 (0,64); word_subword w2 (64,64);
      word_subword w3 (0,64); word_subword w3 (64,64)]`
  SUBST1_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; DIMINDEX_64] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [C448S_TSEL_VAL_INT128_SPLIT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`j:num`,`j:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN REWRITE_TAC[]);;

let C448S_TSEL_BIGDIGIT_PART = prove
 (`!tb t ix mk i j.
     j < 8
     ==> bigdigit (c448s_part tb t ix mk i) j =
         val(word_subword (c448s_chunk (c448s_tq tb t) ix mk (j DIV 2) i)
                          (64 * (j MOD 2),64):int64)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[c448s_part] THEN
  ASM_SIMP_TAC[C448S_TSEL_BIGDIGIT_4X128] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `j DIV 2 < 4` MP_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`j DIV 2`,`k:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let C448S_TSEL_PART_BIGDIGIT = prove
 (`!tb t ix mk i e nb n.
     i < 16 /\ e < 32 /\
     word_subword ix (8 * i,8) = (word e:byte) /\
     word_subword mk (8 * i,8) = (if nb then word 255 else word 0:byte) /\
     (!p. p < 64
          ==> (tb DIV 2 EXP (8 * (2048 * t + 32 * p + e))) MOD 256 =
              c448s_tsel_r56byte n p)
     ==> !j. j < 8 ==> bigdigit (c448s_part tb t ix mk i) j =
                       c448s_tsel_sdig nb n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[C448S_TSEL_BIGDIGIT_PART] THEN
  MP_TAC(SPECL [`tb:num`; `t:num`; `ix:int128`; `mk:int128`; `i:num`;
                `e:num`; `nb:bool`; `n:num`; `j DIV 2`; `j MOD 2`]
         C448S_TSEL_CHUNK_LANE_VAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[MOD_LT_EQ; ARITH_EQ; RDIV_LT_EQ] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MP_TAC(SPECL [`j:num`; `2`] DIVISION) THEN ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* The selection records.                                                    *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_IDXV_BYTE = prove
 (`!u m i. i < 15
           ==> word_subword (c448s_idxv u m) (8 * i,8):byte =
               word(edwards448_comb_idx u m i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_idxv] THEN
  ASM_SIMP_TAC[C448S_TSEL_BYTES16_BYTE; ARITH_RULE `i < 15 ==> i < 16`]);;

let C448S_TSEL_MSKV_BYTE = prove
 (`!u m i. i < 15
           ==> word_subword (c448s_mskv u m) (8 * i,8):byte =
               (if edwards448_comb_neg u m i then word 255 else word 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_mskv] THEN
  ASM_SIMP_TAC[C448S_TSEL_BYTES16_BYTE; ARITH_RULE `i < 15 ==> i < 16`;
               COND_SWAP]);;

let C448S_TSEL_ZERO_BYTE = prove
 (`!i. word_subword (word 0:int128) (8 * i,8):byte =
       (if F then word 255 else word 0)`,
  REWRITE_TAC[WORD_SUBWORD_0]);;

(* ------------------------------------------------------------------------- *)
(* The value of a selected coordinate modulo p_448.                          *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_R56_VALUE_NSUM = prove
 (`!s. r56_value s = nsum(0..7) (\j. 2 EXP (56 * j) * bigdigit s j)`,
  GEN_TAC THEN REWRITE_TAC[r56_value] THEN
  CONV_TAC(RAND_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let C448S_TSEL_R56_BOUNDED_ALL = prove
 (`!k s. r56_bounded k s <=> !j. j < 8 ==> bigdigit s j <= k`,
  REWRITE_TAC[r56_bounded] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[]);;

let C448S_TSEL_R56_SDIG = prove
 (`!s nb n. n < 2 EXP 448 /\
            (!j. j < 8 ==> bigdigit s j = c448s_tsel_sdig nb n j)
            ==> r56_bounded 144115188075855870 s /\
                r56_value s =
                (if nb then 2 EXP 448 - 1 - n else n) + (p_448 - 2 EXP 223)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C448S_TSEL_R56_BOUNDED_ALL; C448S_TSEL_R56_VALUE_NSUM] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[C448S_TSEL_SDIG_BOUND];
    ASM_SIMP_TAC[GSYM C448S_TSEL_SDIG_NSUM] THEN
    MATCH_MP_TAC NSUM_EQ_NUMSEG THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= 7 ==> j < 8`]]);;

let C448S_TSEL_STORED_CONG = prove
 (`!x. (&((x + 2 EXP 223) MOD p_448 + (p_448 - 2 EXP 223)):int == &x)
       (mod &p_448) /\
       (&((2 EXP 448 - 1 - (x + 2 EXP 223) MOD p_448) +
          (p_448 - 2 EXP 223)) + &x:int == &0) (mod &p_448)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x + 2 EXP 223`; `p_448`] DIVISION) THEN
  REWRITE_TAC[C448_P448_NZ] THEN
  SPEC_TAC(`(x + 2 EXP 223) DIV p_448`,`q:num`) THEN
  SPEC_TAC(`(x + 2 EXP 223) MOD p_448`,`r:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(r + (p_448 - 2 EXP 223)) + 2 EXP 223 = r + p_448 /\
    ((2 EXP 448 - 1 - r) + (p_448 - 2 EXP 223)) + r = 2 * p_448 + 2 EXP 223`
  MP_TAC THENL
   [UNDISCH_TAC `r < p_448` THEN REWRITE_TAC[p_448] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`(2 EXP 448 - 1 - r) + (p_448 - 2 EXP 223)`,`b:num`) THEN
  SPEC_TAC(`r + (p_448 - 2 EXP 223)`,`a:num`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN(MP_TAC o AP_TERM `(&):num->int`)) THEN
  UNDISCH_TAC `x + 2 EXP 223 = q * p_448 + r` THEN
  DISCH_THEN(MP_TAC o AP_TERM `(&):num->int`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[int_congruent] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1 - &q:int`; EXISTS_TAC `&2 + &q:int`] THEN
  ASM_INT_ARITH_TAC);;

let C448S_TSEL_INT_CONG_REFL = prove
 (`!x n:int. (x == x) (mod n)`,
  INTEGER_TAC);;

let C448S_TSEL_NIELS_CONG = prove
 (`!P x y k x' y' k'.
     c448_niels P (x,y,k) /\
     (&x':int == &x) (mod &p_448) /\ (&y':int == &y) (mod &p_448) /\
     (&k':int == &k) (mod &p_448)
     ==> c448_niels P (x',y',k')`,
  REWRITE_TAC[c448_niels] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_REM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
  CONV_TAC INTEGER_RULE);;

let C448S_TSEL_NIELS_CARRIER = prove
 (`!P. P IN group_carrier edwards448_group
       ==> c448_niels P (num_of_int(FST P),num_of_int(SND P),
                         num_of_int((&d_448 * FST P * SND P) rem &p_448))`,
  REWRITE_TAC[FORALL_PAIR_THM; EDWARDS448_COMB_CURVE] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[c448_niels; FST; SND] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; C448_P448_NZ] THEN
  ASM_SIMP_TAC[INT_REM_LT; PAIR_EQ] THEN
  REWRITE_TAC[INT_CONG_LREM; C448S_TSEL_INT_CONG_REFL]);;

let C448S_TSEL_NIELS_SEL = prove
 (`!P nb. P IN group_carrier edwards448_group
          ==> c448_niels (if nb then group_inv edwards448_group P else P)
               ((if nb then 2 EXP 448 - 1 -
                            (num_of_int(FST P) + 2 EXP 223) MOD p_448
                 else (num_of_int(FST P) + 2 EXP 223) MOD p_448) +
                (p_448 - 2 EXP 223),
                (num_of_int(SND P) + 2 EXP 223) MOD p_448 +
                (p_448 - 2 EXP 223),
                (if nb then 2 EXP 448 - 1 -
                            (num_of_int((&d_448 * FST P * SND P) rem &p_448) +
                             2 EXP 223) MOD p_448
                 else (num_of_int((&d_448 * FST P * SND P) rem &p_448) +
                       2 EXP 223) MOD p_448) +
                (p_448 - 2 EXP 223))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP C448S_TSEL_NIELS_CARRIER) THEN
  ASM_CASES_TAC `nb:bool` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC C448_NIELS_NEG THEN
    MAP_EVERY EXISTS_TAC
     [`num_of_int(FST(P:int#int))`;
      `num_of_int((&d_448 * FST P * SND P) rem &p_448)`] THEN
    REWRITE_TAC[C448S_TSEL_STORED_CONG] THEN
    MATCH_MP_TAC C448S_TSEL_NIELS_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`num_of_int(FST(P:int#int))`; `num_of_int(SND(P:int#int))`;
      `num_of_int((&d_448 * FST P * SND P) rem &p_448)`] THEN
    ASM_REWRITE_TAC[C448S_TSEL_STORED_CONG; C448S_TSEL_INT_CONG_REFL];
    MATCH_MP_TAC C448S_TSEL_NIELS_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`num_of_int(FST(P:int#int))`; `num_of_int(SND(P:int#int))`;
      `num_of_int((&d_448 * FST P * SND P) rem &p_448)`] THEN
    ASM_REWRITE_TAC[C448S_TSEL_STORED_CONG]]);;

let C448S_TSEL_SELREP_ASSEMBLE = prove
 (`!P nb sx sy sk.
     P IN group_carrier edwards448_group /\
     (!j. j < 8
          ==> bigdigit sx j =
              c448s_tsel_sdig nb
               ((num_of_int(FST P) + 2 EXP 223) MOD p_448) j) /\
     (!j. j < 8
          ==> bigdigit sy j =
              c448s_tsel_sdig F
               ((num_of_int(SND P) + 2 EXP 223) MOD p_448) j) /\
     (!j. j < 8
          ==> bigdigit sk j =
              c448s_tsel_sdig nb
               ((num_of_int((&d_448 * FST P * SND P) rem &p_448) +
                 2 EXP 223) MOD p_448) j)
     ==> c448s_selrep (if nb then group_inv edwards448_group P else P)
                      (sx,sy,sk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x MOD p_448 < 2 EXP 448` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p_448` THEN
    REWRITE_TAC[MOD_LT_EQ; C448_P448_NZ] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sx:num`; `nb:bool`;
                 `(num_of_int(FST(P:int#int)) + 2 EXP 223) MOD p_448`]
         C448S_TSEL_R56_SDIG) THEN
  MP_TAC(ISPECL [`sy:num`; `F`;
                 `(num_of_int(SND(P:int#int)) + 2 EXP 223) MOD p_448`]
         C448S_TSEL_R56_SDIG) THEN
  MP_TAC(ISPECL [`sk:num`; `nb:bool`;
                 `(num_of_int((&d_448 * FST P * SND P) rem &p_448) +
                   2 EXP 223) MOD p_448`]
         C448S_TSEL_R56_SDIG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[c448s_selrep] THEN
  ASM_SIMP_TAC[C448S_TSEL_NIELS_SEL]);;
(* ------------------------------------------------------------------------- *)
(* The selection theorem for any table equal to c448s_tsel_ptable.           *)
(* ------------------------------------------------------------------------- *)

let C448S_TABLE_PART_BYTES = prove
 (`!data. data = c448s_tsel_ptable
          ==> !m e g. m < 5 /\ e < 32 /\ g < 3
                      ==> !p. p < 64
                              ==> (num_of_bytelist data DIV
                                   2 EXP (8 * (2048 * (3 * (4 - m) + g) +
                                               32 * p + e))) MOD 256 =
                                  c448s_tsel_r56byte
                                   ((c448s_tsel_coord m e g + 2 EXP 223) MOD
                                    p_448)
                                   p`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP C448S_TSEL_PTABLE_BYTE) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH_RULE
   `m < 5 /\ g < 3 ==> 3 * (4 - m) + g < 15`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[c448s_tsel_tabn] THEN
  SUBGOAL_THEN `(3 * (4 - m) + g) DIV 3 = 4 - m /\
                (3 * (4 - m) + g) MOD 3 = g`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `g:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `4 - m`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `4 - (4 - m) = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let C448S_TSEL_COORD_CLAUSES = prove
 (`!m e. c448s_tsel_coord m e 0 =
         num_of_int(FST(group_zpow edwards448_group F_448
                          (edwards448_comb_entry m e))) /\
         c448s_tsel_coord m e 1 =
         num_of_int(SND(group_zpow edwards448_group F_448
                          (edwards448_comb_entry m e))) /\
         c448s_tsel_coord m e 2 =
         num_of_int((&d_448 *
                     FST(group_zpow edwards448_group F_448
                           (edwards448_comb_entry m e)) *
                     SND(group_zpow edwards448_group F_448
                           (edwards448_comb_entry m e))) rem &p_448)`,
  REWRITE_TAC[c448s_tsel_coord; ARITH_EQ]);;

let C448S_TABLE_SEL_GEN = prove
 (mk_forall(`data:byte list`,
   mk_imp(`data = c448s_tsel_ptable`,
          c448s_table_sel_goal (REFL `data:byte list`))),
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP C448S_TABLE_PART_BYTES) THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `m:num`; `i:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[EDWARDS448_COMB_COMB_GROUP] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_IDX_BOUND) THEN
  ABBREV_TAC `e = edwards448_comb_idx u m i` THEN DISCH_TAC THEN
  ABBREV_TAC `nb = edwards448_comb_neg u m i` THEN
  MATCH_MP_TAC C448S_TSEL_SELREP_ASSEMBLE THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448];
    MATCH_MP_TAC C448S_TSEL_PART_BIGDIGIT THEN EXISTS_TAC `e:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `e:num`; `0`]);
    MATCH_MP_TAC C448S_TSEL_PART_BIGDIGIT THEN EXISTS_TAC `e:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `e:num`; `1`]);
    MATCH_MP_TAC C448S_TSEL_PART_BIGDIGIT THEN EXISTS_TAC `e:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `e:num`; `2`])] THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3 /\ 1 < 3 /\ 2 < 3`; ADD_CLAUSES;
                  C448S_TSEL_COORD_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[C448S_TSEL_IDXV_BYTE; C448S_TSEL_MSKV_BYTE;
               C448S_TSEL_ZERO_BYTE;
               ARITH_RULE `i < 15 ==> i < 16`]);;
(* ------------------------------------------------------------------------- *)
(* Faster computation of the affine table entries. Same values and the same  *)
(* theorem shapes as EDWARDS448_COMB_ENTRY_THM, but each addition is proved  *)
(* from congruences between reduced numerals (products of two numbers below  *)
(* p_448), with the witness quotients computed outside the logic.            *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_D_CONG = prove
 (`(&d_448:int == -- &39081) (mod &p_448)`,
  REWRITE_TAC[d_448; p_448; int_congruent] THEN EXISTS_TAC `&1:int` THEN
  CONV_TAC INT_REDUCE_CONV);;

(* Substitute away the variables a with a hypothesis x - a = p * k, for the  *)
(* given k (in order), and dd with dd - -- &39081 = p * k0.                  *)

let C448S_TSEL_CONG_ELIM_TAC =
  let pth = INT_ARITH `x - a:int = p * k ==> a = x - p * k`
  and dth = INT_ARITH `dd - -- &39081:int = p * k ==> dd = p * k - &39081` in
  fun ks ->
    MAP_EVERY (fun k ->
      FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP pth o
                    check (free_in k o concl))) ks THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP dth o
                  check (free_in `k0:int` o concl));;

let C448S_TSEL_ADD_CONG = prove
 (`!x1 y1 x2 y2 x3 y3 a1 a2 t:int.
     (x1 * y1 == a1) (mod &p_448) /\
     (x2 * y2 == a2) (mod &p_448) /\
     (-- &39081 * a1 * a2 == t) (mod &p_448) /\
     (x3 * (&1 + t) == x1 * y2 + y1 * x2) (mod &p_448) /\
     (y3 * (&1 - t) == y1 * y2 - x1 * x2) (mod &p_448)
     ==> (x3 * (&1 + &d_448 * x1 * y1 * x2 * y2) == x1 * y2 + y1 * x2)
         (mod &p_448) /\
         (y3 * (&1 - &d_448 * x1 * y1 * x2 * y2) == y1 * y2 - x1 * x2)
         (mod &p_448)`,
  REPEAT GEN_TAC THEN MP_TAC C448S_TSEL_D_CONG THEN
  SPEC_TAC(`&d_448:int`,`dd:int`) THEN SPEC_TAC(`&p_448:int`,`p:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `k0:int`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k1:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k2:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k3:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k4:int`)
                             (X_CHOOSE_TAC `k5:int`)) THEN
  C448S_TSEL_CONG_ELIM_TAC [`k3:int`; `k1:int`; `k2:int`] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(k4:int) + x3 * (k0 * x1 * y1 * x2 * y2 -
                           &39081 * (k1 * x2 * y2 + (x1 * y1 - p * k1) * k2) +
                           k3)` THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `k4:int` o concl));
    EXISTS_TAC `(k5:int) - y3 * (k0 * x1 * y1 * x2 * y2 -
                           &39081 * (k1 * x2 * y2 + (x1 * y1 - p * k1) * k2) +
                           k3)` THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `k5:int` o concl))] THEN
  MATCH_MP_TAC(INT_ARITH `a - b:int = c - d ==> c = d ==> a = b`) THEN
  CONV_TAC INT_RING);;

let C448S_TSEL_DBL_CONG = prove
 (`!x1 y1 x3 y3 a1 t:int.
     (x1 * y1 == a1) (mod &p_448) /\
     (-- &39081 * a1 * a1 == t) (mod &p_448) /\
     (x3 * (&1 + t) == &2 * a1) (mod &p_448) /\
     (y3 * (&1 - t) == (y1 - x1) * (y1 + x1)) (mod &p_448)
     ==> (x3 * (&1 + &d_448 * x1 * y1 * x1 * y1) == x1 * y1 + y1 * x1)
         (mod &p_448) /\
         (y3 * (&1 - &d_448 * x1 * y1 * x1 * y1) == y1 * y1 - x1 * x1)
         (mod &p_448)`,
  REPEAT GEN_TAC THEN MP_TAC C448S_TSEL_D_CONG THEN
  SPEC_TAC(`&d_448:int`,`dd:int`) THEN SPEC_TAC(`&p_448:int`,`p:int`) THEN
  REWRITE_TAC[int_congruent] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `k0:int`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k1:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k3:int`) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k4:int`)
                             (X_CHOOSE_TAC `k5:int`)) THEN
  C448S_TSEL_CONG_ELIM_TAC [`k3:int`; `k1:int`] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(k4:int) - &2 * k1 +
                x3 * (k0 * x1 * y1 * x1 * y1 -
                      &39081 * k1 * (x1 * y1 + (x1 * y1 - p * k1)) + k3)` THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `k4:int` o concl));
    EXISTS_TAC `(k5:int) - y3 * (k0 * x1 * y1 * x1 * y1 -
                           &39081 * k1 * (x1 * y1 + (x1 * y1 - p * k1)) +
                           k3)` THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `k5:int` o concl))] THEN
  MATCH_MP_TAC(INT_ARITH `a - b:int = c - d ==> c = d ==> a = b`) THEN
  CONV_TAC INT_RING);;

let C448S_TSEL_CONG_WITNESS = prove
 (`!a b q:int. a - b = &p_448 * q ==> (a == b) (mod &p_448)`,
  REWRITE_TAC[int_congruent] THEN MESON_TAC[]);;

(* (a == b) (mod &p_448) for closed integer terms a, b with known values *)

let c448s_tsel_cong_prove =
  let pth = SYM(REWRITE_CONV[p_448] `&p_448:int`) in
  let pltm = lhand(concl pth)
  and subtm = `(-):int->int->int` and multm = `( * ):int->int->int` in
  let wth = SPEC_ALL C448S_TSEL_CONG_WITNESS in
  let atv = `a:int` and btv = `b:int` and qtv = `q:int` in
  fun ant av bv ->
    let atm = lhand(rator ant) and btm = rand(rator ant) in
    let df = av -/ bv in
    let q = quo_num df edwards448_comb_p in
    if not (df =/ q */ edwards448_comb_p)
    then failwith "c448s_tsel_cong_prove" else
    let qtm = edwards448_comb_int_tm q in
    let tm = mk_eq(mk_binop subtm atm btm,mk_binop multm pltm qtm) in
    let th = EQT_ELIM(INT_REDUCE_CONV tm) in
    let th' = CONV_RULE(RAND_CONV(LAND_CONV(REWR_CONV pth))) th in
    MP (INST [atm,atv; btm,btv; qtm,qtv] wth) th';;

let c448s_tsel_m39081 = minus_num(num 39081);;

let C448S_TSEL_ADD_RULE th1 th2 =
  let a,x1,y1 = edwards448_comb_dest_pt th1
  and b,x2,y2 = edwards448_comb_dest_pt th2 in
  let md = edwards448_comb_mod and inv = edwards448_comb_inv in
  let a1 = md(x1 */ y1) and a2 = md(x2 */ y2) in
  let t = md(c448s_tsel_m39081 */ a1 */ a2) in
  let x3 = md((x1 */ y2 +/ y1 */ x2) */ inv(num 1 +/ t))
  and y3 = md((y1 */ y2 -/ x1 */ x2) */ inv(num 1 -/ t)) in
  let ti = edwards448_comb_mk_num in
  let th0 = SPECL [ti x1; ti y1; ti x2; ti y2; ti x3; ti y3;
                   ti a1; ti a2; ti t] C448S_TSEL_ADD_CONG in
  let ants = conjuncts(lhand(concl th0)) in
  let vals = [x1 */ y1,a1; x2 */ y2,a2; c448s_tsel_m39081 */ a1 */ a2,t;
              x3 */ (num 1 +/ t),x1 */ y2 +/ y1 */ x2;
              y3 */ (num 1 -/ t),y1 */ y2 -/ x1 */ x2] in
  let cths =
    map2 (fun ant (av,bv) -> c448s_tsel_cong_prove ant av bv) ants vals in
  let cc = MP th0 (end_itlist CONJ cths) in
  let th = MP (SPECL [a; b; mk_numeral x1; mk_numeral y1; mk_numeral x2;
                      mk_numeral y2; mk_numeral x3; mk_numeral y3]
                     EDWARDS448_COMB_ADD)
              (end_itlist CONJ [th1; th2; edwards448_comb_lt_p x3;
                                edwards448_comb_lt_p y3; cc]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV)) th;;

let C448S_TSEL_DBL_RULE th1 =
  let a,x1,y1 = edwards448_comb_dest_pt th1 in
  let md = edwards448_comb_mod and inv = edwards448_comb_inv in
  let a1 = md(x1 */ y1) in
  let t = md(c448s_tsel_m39081 */ a1 */ a1) in
  let x3 = md((num 2 */ a1) */ inv(num 1 +/ t))
  and y3 = md((y1 */ y1 -/ x1 */ x1) */ inv(num 1 -/ t)) in
  let ti = edwards448_comb_mk_num in
  let th0 =
    SPECL [ti x1; ti y1; ti x3; ti y3; ti a1; ti t] C448S_TSEL_DBL_CONG in
  let ants = conjuncts(lhand(concl th0)) in
  let vals = [x1 */ y1,a1; c448s_tsel_m39081 */ a1 */ a1,t;
              x3 */ (num 1 +/ t),num 2 */ a1;
              y3 */ (num 1 -/ t),(y1 -/ x1) */ (y1 +/ x1)] in
  let cths =
    map2 (fun ant (av,bv) -> c448s_tsel_cong_prove ant av bv) ants vals in
  let cc = MP th0 (end_itlist CONJ cths) in
  let th = MP (SPECL [a; a; mk_numeral x1; mk_numeral y1; mk_numeral x1;
                      mk_numeral y1; mk_numeral x3; mk_numeral y3]
                     EDWARDS448_COMB_ADD)
              (end_itlist CONJ [th1; th1; edwards448_comb_lt_p x3;
                                edwards448_comb_lt_p y3; cc]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV)) th;;

(* zpow (&2 pow k), by doubling *)

let c448s_tsel_pow2 =
  let arr = Array.make 450 EDWARDS448_COMB_F_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 449 then failwith "c448s_tsel_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- C448S_TSEL_DBL_RULE arr.(!n - 1);
       n := !n + 1
     done;
     arr.(k));;

(* Row m, built exactly as edwards448_comb_row *)

let c448s_tsel_row =
  let cache = Array.make 5 [||] in
  fun m ->
    if m < 0 || m > 4 then failwith "c448s_tsel_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = 90 * m in
    let e0 = itlist
     (fun t th ->
        C448S_TSEL_ADD_RULE th
         (EDWARDS448_COMB_NEG_RULE (c448s_tsel_pow2 (b + 15 * t))))
     (rev(0--4)) (c448s_tsel_pow2 (b + 75)) in
    let arr = Array.make 32 e0 in
    for idx = 1 to 31 do
      let t0 = edwards448_comb_lowbit idx in
      arr.(idx) <- C448S_TSEL_ADD_RULE arr.(idx - 1 lsl t0)
                                  (c448s_tsel_pow2 (b + 15 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

(* |- group_zpow edwards448_group F_448 (edwards448_comb_entry m idx) =      *)
(*    (&x,&y), as EDWARDS448_COMB_ENTRY_THM m idx                            *)

let C448S_TSEL_ENTRY_THM =
  let cache = Hashtbl.create 200 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 4 || idx < 0 || idx >= 32
    then failwith "C448S_TSEL_ENTRY_THM: out of range" else
    let th = (c448s_tsel_row m).(idx) in
    let eth = EDWARDS448_COMB_ENTRY_EVAL_CONV
     (list_mk_comb(`edwards448_comb_entry`,
                   [mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;
(* ------------------------------------------------------------------------- *)
(* Evaluation of c448s_tsel_ptable to an explicit list of 30720 bytes, in    *)
(* linear time (no EL on long lists, no numeral for the whole table).        *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let C448S_TSEL_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let C448S_TSEL_LCONCAT_CONV : conv =
  let pth0 = CONJUNCT1 c448s_tsel_lconcat
  and pth1 = CONJUNCT2 c448s_tsel_lconcat in
  let conv0 =
    GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC C448S_TSEL_APPEND_CONV)) tm in
  conv;;

(* c448s_tsel_tabn t e for numerals t, e, from C448S_TSEL_ENTRY_THM *)

let C448S_TSEL_TABN_EVAL = prove
 (`!t e m x y.
     4 - t DIV 3 = m /\
     group_zpow edwards448_group F_448 (edwards448_comb_entry m e) = (&x,&y)
     ==> (t MOD 3 = 0 ==> c448s_tsel_tabn t e = (x + 2 EXP 223) MOD p_448) /\
         (t MOD 3 = 1 ==> c448s_tsel_tabn t e = (y + 2 EXP 223) MOD p_448) /\
         (t MOD 3 = 2
          ==> c448s_tsel_tabn t e =
              ((d_448 * x * y) MOD p_448 + 2 EXP 223) MOD p_448)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[c448s_tsel_tabn; c448s_tsel_coord; ARITH_EQ; FST; SND] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_MUL; INT_OF_NUM_REM]);;

let C448S_TSEL_TABN_CONV =
  let pths =
    let th = REWRITE_RULE[IMP_CONJ]
              (SPEC_ALL(REWRITE_RULE[d_448; p_448] C448S_TSEL_TABN_EVAL)) in
    map UNDISCH (CONJUNCTS(UNDISCH(UNDISCH th))) in
  fun tm ->
    match tm with
      Comb(Comb(Const("c448s_tsel_tabn",_),ttm),etm) ->
        let t = dest_small_numeral ttm and e = dest_small_numeral etm in
        let m = 4 - t / 3 and g = t mod 3 in
        let eth = C448S_TSEL_ENTRY_THM m e in
        let x = rand(lhand(rand(concl eth)))
        and y = rand(rand(rand(concl eth))) in
        let ilist = [ttm,`t:num`; etm,`e:num`; mk_small_numeral m,`m:num`;
                     x,`x:num`; y,`y:num`] in
        let th0 = INST ilist (el g pths) in
        let hs = hyp th0 in
        let th1 = itlist
          (fun h th ->
             if h = concl eth then PROVE_HYP eth th
             else PROVE_HYP (EQT_ELIM(NUM_REDUCE_CONV h)) th) hs th0 in
        CONV_RULE(RAND_CONV NUM_REDUCE_CONV) th1
    | _ -> failwith "C448S_TSEL_TABN_CONV";;

(* c448s_tsel_limbs n for a numeral n *)

let C448S_TSEL_LIMBS_CONV =
  let pth = prove
   (`!n. c448s_tsel_limbs n =
         [(n DIV 2 EXP (56 * 0)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 1)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 2)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 3)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 4)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 5)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 6)) MOD 2 EXP 56;
          (n DIV 2 EXP (56 * 7)) MOD 2 EXP 56]`,
    GEN_TAC THEN REWRITE_TAC[c448s_tsel_limbs] THEN
    CONV_TAC(LAND_CONV(RAND_CONV LIST_OF_SEQ_CONV)) THEN
    REWRITE_TAC[MAP]) in
  let pth' = CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)
               (SPEC `n:num` pth) in
  fun tm ->
    match tm with
      Comb(Const("c448s_tsel_limbs",_),ntm) ->
        CONV_RULE(RAND_CONV NUM_REDUCE_CONV) (INST [ntm,`n:num`] pth')
    | _ -> failwith "C448S_TSEL_LIMBS_CONV";;

(* c448s_tsel_bplanes l for an explicit list l of explicit limb lists *)

let C448S_TSEL_BPLANES_CONV =
  let planeconv = RATOR_CONV(RAND_CONV(ABS_CONV(RAND_CONV NUM_REDUCE_CONV)))
  and byteconv =
    RAND_CONV(LAND_CONV(LAND_CONV EL_CONV) THENC NUM_REDUCE_CONV) in
  REWR_CONV c448s_tsel_bplanes THENC
  RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC
            C448S_TSEL_MAP_CONV(BETA_CONV THENC planeconv THENC
                           C448S_TSEL_MAP_CONV(BETA_CONV THENC byteconv)))
  THENC
  C448S_TSEL_LCONCAT_CONV;;

let C448S_TSEL_PTABLE_CONV =
  REWR_CONV c448s_tsel_ptable THENC
  RAND_CONV
   (RAND_CONV LIST_OF_SEQ_CONV THENC
    C448S_TSEL_MAP_CONV
     (BETA_CONV THENC
      RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC
                C448S_TSEL_MAP_CONV(BETA_CONV THENC
                                    RAND_CONV C448S_TSEL_TABN_CONV THENC
                                    C448S_TSEL_LIMBS_CONV)) THENC
      C448S_TSEL_BPLANES_CONV)) THENC
  C448S_TSEL_LCONCAT_CONV;;
(* ------------------------------------------------------------------------- *)
(* The tactic: evaluate c448s_tsel_ptable (once; cached), check it against *)
(* data definition and instantiate C448S_TABLE_SEL_GEN.                      *)
(* ------------------------------------------------------------------------- *)

let C448S_TSEL_PTABLE_EVAL =
  let cache = ref None in
  fun () ->
    match !cache with
      Some th -> th
    | None -> let th = C448S_TSEL_PTABLE_CONV `c448s_tsel_ptable` in
              (cache := Some th; th);;

let C448S_TABLE_SEL_TAC datadef (asl,w) =
  let eth = C448S_TSEL_PTABLE_EVAL () in
  let tth = try TRANS datadef (SYM eth) with Failure _ ->
    failwith "C448S_TABLE_SEL_TAC: the data is not the expected table" in
  ACCEPT_TAC(MP (SPEC (lhs(concl datadef)) C448S_TABLE_SEL_GEN) tth) (asl,w);;

(* ========================================================================= *)
(* The proof hints emitted by the code generator for the first accumulator,  *)
(* the mixed addition and the doubling (the same code in both functions).    *)
(* ========================================================================= *)

let c448s_initacc_hints = [
  ("LC", 3, ["X6"; "X4"], [], "");
  ("LC", 6, ["X5"; "X4"], [], "");
  ("LC", 10, ["X7"; "X4"], [], "");
  ("LC", 13, ["X8"; "X4"], [], "");
  ("LC", 18, ["X7"; "X4"], [], "");
  ("LC", 21, ["X8"; "X4"], [], "");
  ("LC", 25, ["X9"; "X4"], [], "");
  ("LC", 28, ["X10"; "X4"], [], "");
  ("LEND", 33, [], [0; 0], "X");
  ("LC", 36, ["X6"; "X4"], [], "");
  ("LC", 39, ["X5"; "X4"], [], "");
  ("LC", 43, ["X7"; "X4"], [], "");
  ("LC", 46, ["X8"; "X4"], [], "");
  ("LC", 51, ["X7"; "X4"], [], "");
  ("LC", 54, ["X8"; "X4"], [], "");
  ("LC", 58, ["X9"; "X4"], [], "");
  ("LC", 61, ["X10"; "X4"], [], "");
  ("LEND", 66, [], [0; 64], "Y");
  ("MBEG", 72, [], [0; 2; 0; 2; 64; 0; 192], "T=SX*SY");
  ("MCOL", 141, ["X8"; "X5"], [0], "");
  ("MCOL", 143, ["X6"; "X4"], [4], "");
  ("MCOL", 207, ["X11"; "X5"], [1], "");
  ("MCOL", 211, ["X9"; "X4"], [5], "");
  ("MCOL", 275, ["X13"; "X5"], [2], "");
  ("MCOL", 279, ["X10"; "X4"], [6], "");
  ("MCOL", 341, ["X12"; "X5"], [3], "");
  ("MCOL", 346, ["X12"; "X4"], [7], "");
  ("MFIN", 356, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 358, [], [0; 192], "T")
];;

let c448s_madd_hints = [
  ("NM", 2, ["X0"], [0], "");
  ("NM", 3, ["X0"], [64], "");
  ("NH", 8, ["Q3"], [1; 0], "LOAD");
  ("NH", 12, ["Q1"], [1; 1], "LOAD");
  ("NM", 12, ["X0"], [16], "");
  ("NM", 13, ["X0"], [80], "");
  ("NH", 18, ["Q5"], [1; 2], "LOAD");
  ("NH", 22, ["Q2"], [1; 3], "LOAD");
  ("NM", 22, ["X0"], [32], "");
  ("NM", 23, ["X0"], [96], "");
  ("NH", 32, ["Q7"], [1; 4], "LOAD");
  ("NH", 43, ["Q4"], [1; 5], "LOAD");
  ("NM", 45, ["X0"], [48], "");
  ("NM", 47, ["X0"], [112], "");
  ("LEND", 57, [], [1; 320], "T3");
  ("NH", 59, ["Q9"], [1; 6], "LOAD");
  ("NH", 69, ["Q6"], [1; 7], "LOAD");
  ("NLD", 69, [], [1; 0; 0; 0; 64], "X,Y");
  ("NM", 71, ["X1"], [0], "");
  ("NM", 73, ["X1"], [64], "");
  ("NH", 85, ["Q11"], [2; 0], "LOAD");
  ("LEND", 89, [], [1; 384], "T4");
  ("MBEG", 91, [], [0; 0; 192; 2; 128; 1; 256], "T2=T*SK");
  ("NH", 95, ["Q8"], [2; 1], "LOAD");
  ("NM", 97, ["X1"], [16], "");
  ("NM", 99, ["X1"], [80], "");
  ("NH", 111, ["Q13"], [2; 2], "LOAD");
  ("NH", 121, ["Q10"], [2; 3], "LOAD");
  ("NM", 123, ["X1"], [32], "");
  ("NM", 125, ["X1"], [96], "");
  ("NH", 137, ["Q15"], [2; 4], "LOAD");
  ("NH", 147, ["Q12"], [2; 5], "LOAD");
  ("NM", 149, ["X1"], [48], "");
  ("NM", 151, ["X1"], [112], "");
  ("NH", 163, ["Q17"], [2; 6], "LOAD");
  ("NH", 173, ["Q0"], [2; 7], "LOAD");
  ("NLD", 173, [], [2; 2; 0; 2; 64], "SX,SY");
  ("NS", 199, ["X11"], [-112; -96], "");
  ("NS", 202, ["X11"], [-80; -64], "");
  ("MCOL", 203, ["X6"; "X3"], [0], "");
  ("NS", 205, ["X11"], [-48; -32], "");
  ("MCOL", 206, ["X4"; "X2"], [4], "");
  ("NS", 207, ["X11"], [-16; 0], "");
  ("NS", 210, ["X11"], [32; 48], "");
  ("NS", 212, ["X11"], [64; 80], "");
  ("NS", 215, ["X11"], [112; 128], "");
  ("NS", 218, ["X11"], [144; 160], "");
  ("NBEG", 219, [], [1; 2; 0], "");
  ("NM", 219, ["X11"], [-112], "");
  ("NM", 240, ["X11"], [-48], "");
  ("NM", 264, ["X11"], [0], "");
  ("NM", 287, ["X11"], [80], "");
  ("NM", 308, ["X11"], [-16], "");
  ("MCOL", 310, ["X9"; "X3"], [1], "");
  ("MCOL", 316, ["X7"; "X2"], [5], "");
  ("NM", 331, ["X11"], [64], "");
  ("NM", 347, ["X11"], [-32], "");
  ("NM", 371, ["X11"], [48], "");
  ("NM", 381, ["X11"], [32], "");
  ("NM", 386, ["X11"], [-96], "");
  ("NM", 402, ["X11"], [-80], "");
  ("NM", 412, ["X11"], [-64], "");
  ("NCOL", 418, ["Q0"], [0], "");
  ("MCOL", 420, ["X12"; "X3"], [2], "");
  ("NCOL", 421, ["Q13"], [2], "");
  ("NCOL", 424, ["Q14"], [4], "");
  ("NCOL", 426, ["Q15"], [6], "");
  ("MCOL", 427, ["X8"; "X2"], [6], "");
  ("NM", 428, ["X11"], [32], "");
  ("NM", 459, ["X11"], [160], "");
  ("NM", 480, ["X11"], [144], "");
  ("NM", 496, ["X11"], [128], "");
  ("NM", 506, ["X11"], [112], "");
  ("NM", 511, ["X11"], [48], "");
  ("MCOL", 527, ["X10"; "X3"], [3], "");
  ("NM", 527, ["X11"], [64], "");
  ("MCOL", 535, ["X10"; "X2"], [7], "");
  ("NM", 537, ["X11"], [80], "");
  ("NCOL", 544, ["Q8"], [8], "");
  ("NCOL", 546, ["Q10"], [10], "");
  ("NCOL", 549, ["Q11"], [12], "");
  ("NCOL", 551, ["Q12"], [14], "");
  ("MFIN", 552, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("NM", 553, ["X11"], [-104], "");
  ("MEND", 555, [], [1; 256], "T2");
  ("MBEG", 556, [], [0; 1; 320; 1; 384; 1; 448], "T5=T3*T4");
  ("NM", 574, ["X11"], [-40], "");
  ("NM", 597, ["X11"], [-120], "");
  ("NM", 610, ["X11"], [-56], "");
  ("NM", 626, ["X11"], [8], "");
  ("NM", 639, ["X11"], [88], "");
  ("NM", 650, ["X11"], [-8], "");
  ("MCOL", 668, ["X6"; "X3"], [0], "");
  ("MCOL", 672, ["X4"; "X2"], [4], "");
  ("NM", 673, ["X11"], [72], "");
  ("NM", 689, ["X11"], [-24], "");
  ("NM", 712, ["X11"], [56], "");
  ("NM", 723, ["X11"], [40], "");
  ("NM", 728, ["X11"], [-88], "");
  ("NM", 743, ["X11"], [-72], "");
  ("NCOL", 755, ["Q1"], [1], "");
  ("NCOL", 757, ["Q2"], [3], "");
  ("NCOL", 760, ["Q3"], [5], "");
  ("NCOL", 763, ["Q4"], [7], "");
  ("NM", 764, ["X11"], [40], "");
  ("MCOL", 775, ["X9"; "X3"], [1], "");
  ("MCOL", 782, ["X7"; "X2"], [5], "");
  ("NM", 785, ["X11"], [24], "");
  ("NM", 798, ["X11"], [168], "");
  ("NM", 809, ["X11"], [152], "");
  ("NM", 824, ["X11"], [136], "");
  ("NM", 835, ["X11"], [120], "");
  ("NM", 840, ["X11"], [56], "");
  ("NM", 856, ["X11"], [72], "");
  ("NM", 866, ["X11"], [88], "");
  ("NCOL", 872, ["Q5"], [9], "");
  ("NCOL", 875, ["Q6"], [11], "");
  ("NCOL", 877, ["Q7"], [13], "");
  ("NCOL", 880, ["Q9"], [15], "");
  ("MCOL", 886, ["X11"; "X3"], [2], "");
  ("NCR", 891, ["Q0"], [0], "");
  ("MCOL", 892, ["X8"; "X2"], [6], "");
  ("NCR", 896, ["Q8"], [8], "");
  ("NCR", 901, ["Q1"], [1], "");
  ("NCR", 906, ["Q5"], [9], "");
  ("NCR", 911, ["Q13"], [2], "");
  ("NCR", 917, ["Q10"], [10], "");
  ("NCR", 922, ["Q2"], [3], "");
  ("NCR", 927, ["Q6"], [11], "");
  ("NCR", 932, ["Q14"], [4], "");
  ("NCR", 937, ["Q11"], [12], "");
  ("NCR", 943, ["Q3"], [5], "");
  ("NCR", 948, ["Q7"], [13], "");
  ("NCR", 953, ["Q15"], [6], "");
  ("NCR", 958, ["Q12"], [14], "");
  ("NCR", 969, ["Q4"], [7], "");
  ("NCR", 971, ["Q9"], [15], "");
  ("NCR", 977, ["Q0"], [0], "");
  ("NCR", 982, ["Q8"], [8], "");
  ("NEND", 982, ["Q0"; "Q1"; "Q13"; "Q2"; "Q14"; "Q3"; "Q15"; "Q4"; "Q8";
                 "Q5"; "Q10"; "Q6"; "Q11"; "Q7"; "Q12"; "Q9"], [3], "");
  ("MCOL", 993, ["X10"; "X3"], [3], "");
  ("MCOL", 1001, ["X10"; "X2"], [7], "");
  ("NS", 1016, ["SP"], [128; 144], "");
  ("MFIN", 1017, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("NS", 1018, ["SP"], [160; 176], "");
  ("NOUT", 1018, [], [3; 0; 1; 128], "T0");
  ("MEND", 1020, [], [1; 448], "T5");
  ("NS", 1031, ["SP"], [192; 208], "");
  ("NS", 1034, ["SP"], [224; 240], "");
  ("NOUT", 1034, [], [3; 1; 1; 192], "T1");
  ("LEND", 1070, [], [1; 320], "T3");
  ("LEND", 1070, [], [1; 384], "T4");
  ("LEND", 1098, [], [0; 448], "T6");
  ("LC", 1114, ["X6"; "X4"], [], "");
  ("LC", 1120, ["X5"; "X4"], [], "");
  ("LC", 1129, ["X7"; "X4"], [], "");
  ("LC", 1135, ["X8"; "X4"], [], "");
  ("LC", 1145, ["X4"; "X3"], [], "");
  ("LC", 1151, ["X7"; "X3"], [], "");
  ("LC", 1160, ["X8"; "X3"], [], "");
  ("LC", 1166, ["X3"; "X2"], [], "");
  ("NM", 1169, ["SP"], [256], "");
  ("NM", 1170, ["SP"], [384], "");
  ("NH", 1175, ["Q3"], [4; 0], "LOAD");
  ("NH", 1179, ["Q1"], [4; 1], "LOAD");
  ("NM", 1179, ["SP"], [272], "");
  ("NM", 1180, ["SP"], [400], "");
  ("NH", 1185, ["Q5"], [4; 2], "LOAD");
  ("NH", 1189, ["Q2"], [4; 3], "LOAD");
  ("LEND", 1191, [], [1; 256], "E");
  ("NM", 1191, ["SP"], [288], "");
  ("NM", 1192, ["SP"], [416], "");
  ("NH", 1197, ["Q7"], [4; 4], "LOAD");
  ("NH", 1201, ["Q4"], [4; 5], "LOAD");
  ("NM", 1201, ["SP"], [304], "");
  ("NM", 1202, ["SP"], [432], "");
  ("NH", 1207, ["Q9"], [4; 6], "LOAD");
  ("NH", 1211, ["Q6"], [4; 7], "LOAD");
  ("NLD", 1211, [], [4; 1; 256; 1; 384], "T2,T4");
  ("NM", 1211, ["SP"], [320], "");
  ("NM", 1212, ["X0"], [448], "");
  ("NH", 1217, ["Q11"], [5; 0], "LOAD");
  ("NH", 1221, ["Q8"], [5; 1], "LOAD");
  ("NM", 1221, ["SP"], [336], "");
  ("NM", 1222, ["X0"], [464], "");
  ("NH", 1227, ["Q13"], [5; 2], "LOAD");
  ("NH", 1231, ["Q10"], [5; 3], "LOAD");
  ("NM", 1231, ["SP"], [352], "");
  ("NM", 1232, ["X0"], [480], "");
  ("NH", 1237, ["Q15"], [5; 4], "LOAD");
  ("NH", 1241, ["Q12"], [5; 5], "LOAD");
  ("NM", 1241, ["SP"], [368], "");
  ("NM", 1242, ["X0"], [496], "");
  ("NH", 1247, ["Q17"], [5; 6], "LOAD");
  ("MBEG", 1250, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("NH", 1254, ["Q0"], [5; 7], "LOAD");
  ("NLD", 1254, [], [5; 1; 320; 0; 448], "T3,T6");
  ("NS", 1280, ["X10"], [-112; -96], "");
  ("NS", 1282, ["X10"], [-80; -64], "");
  ("NS", 1285, ["X10"], [-48; -32], "");
  ("NS", 1288, ["X10"], [-16; 0], "");
  ("NS", 1290, ["X10"], [32; 48], "");
  ("NS", 1293, ["X10"], [64; 80], "");
  ("NS", 1296, ["X10"], [112; 128], "");
  ("NS", 1298, ["X10"], [144; 160], "");
  ("NBEG", 1300, [], [4; 5; 0], "");
  ("NM", 1300, ["X10"], [-112], "");
  ("NM", 1321, ["X10"], [-48], "");
  ("NM", 1344, ["X10"], [0], "");
  ("MCOL", 1362, ["X6"; "X3"], [0], "");
  ("MCOL", 1365, ["X4"; "X2"], [4], "");
  ("NM", 1368, ["X10"], [80], "");
  ("NM", 1388, ["X10"], [-16], "");
  ("NM", 1412, ["X10"], [64], "");
  ("NM", 1428, ["X10"], [-32], "");
  ("NM", 1451, ["X10"], [48], "");
  ("NM", 1461, ["X10"], [32], "");
  ("NM", 1467, ["X10"], [-96], "");
  ("MCOL", 1469, ["X9"; "X3"], [1], "");
  ("MCOL", 1476, ["X7"; "X2"], [5], "");
  ("NM", 1482, ["X10"], [-80], "");
  ("NM", 1493, ["X10"], [-64], "");
  ("NCOL", 1499, ["Q0"], [0], "");
  ("NCOL", 1502, ["Q13"], [2], "");
  ("NCOL", 1504, ["Q14"], [4], "");
  ("NCOL", 1507, ["Q15"], [6], "");
  ("NM", 1508, ["X10"], [32], "");
  ("NM", 1540, ["X10"], [160], "");
  ("NM", 1561, ["X10"], [144], "");
  ("NM", 1576, ["X10"], [128], "");
  ("MCOL", 1579, ["X12"; "X3"], [2], "");
  ("MCOL", 1586, ["X8"; "X2"], [6], "");
  ("NM", 1587, ["X10"], [112], "");
  ("NM", 1592, ["X10"], [48], "");
  ("NM", 1607, ["X10"], [64], "");
  ("NM", 1618, ["X10"], [80], "");
  ("NCOL", 1624, ["Q8"], [8], "");
  ("NCOL", 1627, ["Q10"], [10], "");
  ("NCOL", 1629, ["Q11"], [12], "");
  ("NCOL", 1632, ["Q12"], [14], "");
  ("NM", 1634, ["X10"], [-104], "");
  ("NM", 1654, ["X10"], [-40], "");
  ("NM", 1678, ["X10"], [-120], "");
  ("MCOL", 1686, ["X11"; "X3"], [3], "");
  ("NM", 1691, ["X10"], [-56], "");
  ("MCOL", 1694, ["X11"; "X2"], [7], "");
  ("NM", 1707, ["X10"], [8], "");
  ("MFIN", 1711, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1714, [], [0; 128], "Z");
  ("MBEG", 1716, [], [0; 1; 256; 0; 448; 0; 192], "T=T2*T6");
  ("NM", 1720, ["X10"], [88], "");
  ("NM", 1730, ["X10"], [-8], "");
  ("NM", 1754, ["X10"], [72], "");
  ("NM", 1769, ["X10"], [-24], "");
  ("NM", 1793, ["X10"], [56], "");
  ("NM", 1803, ["X10"], [40], "");
  ("NM", 1808, ["X10"], [-88], "");
  ("NM", 1824, ["X10"], [-72], "");
  ("MCOL", 1827, ["X6"; "X3"], [0], "");
  ("MCOL", 1831, ["X4"; "X2"], [4], "");
  ("NCOL", 1835, ["Q1"], [1], "");
  ("NCOL", 1838, ["Q2"], [3], "");
  ("NCOL", 1841, ["Q3"], [5], "");
  ("NCOL", 1843, ["Q4"], [7], "");
  ("NM", 1845, ["X10"], [40], "");
  ("NM", 1866, ["X10"], [24], "");
  ("NM", 1879, ["X10"], [168], "");
  ("NM", 1889, ["X10"], [152], "");
  ("NM", 1905, ["X10"], [136], "");
  ("NM", 1915, ["X10"], [120], "");
  ("NM", 1920, ["X10"], [56], "");
  ("MCOL", 1935, ["X9"; "X3"], [1], "");
  ("NM", 1936, ["X10"], [72], "");
  ("MCOL", 1941, ["X7"; "X2"], [5], "");
  ("NM", 1947, ["X10"], [88], "");
  ("NCOL", 1953, ["Q5"], [9], "");
  ("NCOL", 1955, ["Q6"], [11], "");
  ("NCOL", 1958, ["Q7"], [13], "");
  ("NCOL", 1961, ["Q9"], [15], "");
  ("NCR", 1971, ["Q0"], [0], "");
  ("NCR", 1976, ["Q8"], [8], "");
  ("NCR", 1981, ["Q1"], [1], "");
  ("NCR", 1987, ["Q5"], [9], "");
  ("NCR", 1992, ["Q13"], [2], "");
  ("NCR", 1997, ["Q10"], [10], "");
  ("NCR", 2002, ["Q2"], [3], "");
  ("NCR", 2008, ["Q6"], [11], "");
  ("NCR", 2013, ["Q14"], [4], "");
  ("NCR", 2018, ["Q11"], [12], "");
  ("NCR", 2023, ["Q3"], [5], "");
  ("NCR", 2028, ["Q7"], [13], "");
  ("NCR", 2034, ["Q15"], [6], "");
  ("NCR", 2039, ["Q12"], [14], "");
  ("MCOL", 2045, ["X11"; "X3"], [2], "");
  ("NCR", 2049, ["Q4"], [7], "");
  ("MCOL", 2051, ["X8"; "X2"], [6], "");
  ("NCR", 2052, ["Q9"], [15], "");
  ("NCR", 2057, ["Q0"], [0], "");
  ("NCR", 2062, ["Q8"], [8], "");
  ("NEND", 2062, ["Q0"; "Q1"; "Q13"; "Q2"; "Q14"; "Q3"; "Q15"; "Q4"; "Q8";
                  "Q5"; "Q10"; "Q6"; "Q11"; "Q7"; "Q12"; "Q9"], [6], "");
  ("NS", 2096, ["X0"], [0; 16], "");
  ("NS", 2099, ["X0"], [32; 48], "");
  ("NOUT", 2099, [], [6; 0; 0; 0], "X");
  ("NS", 2112, ["X0"], [64; 80], "");
  ("NS", 2114, ["X0"], [96; 112], "");
  ("NOUT", 2114, [], [6; 1; 0; 64], "Y");
  ("MCOL", 2138, ["X10"; "X3"], [3], "");
  ("MCOL", 2143, ["X10"; "X2"], [7], "");
  ("MFIN", 2153, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 2155, [], [0; 192], "T")
];;

let c448s_dbl_hints = [
  ("NM", 2, ["X0"], [0], "");
  ("NM", 3, ["X0"], [64], "");
  ("NH", 9, ["Q3"], [7; 0], "LOAD");
  ("NH", 20, ["Q1"], [7; 1], "LOAD");
  ("NM", 22, ["X0"], [16], "");
  ("NM", 25, ["X0"], [80], "");
  ("NH", 37, ["Q5"], [7; 2], "LOAD");
  ("LEND", 38, [], [1; 320], "T3");
  ("MBEG", 40, [], [1; 0; 128; 0; 128; 1; 256], "T2=Z^2");
  ("NH", 48, ["Q2"], [7; 3], "LOAD");
  ("NM", 49, ["X0"], [32], "");
  ("NM", 52, ["X0"], [96], "");
  ("NH", 64, ["Q7"], [7; 4], "LOAD");
  ("NH", 75, ["Q4"], [7; 5], "LOAD");
  ("NM", 77, ["X0"], [48], "");
  ("NM", 79, ["X0"], [112], "");
  ("NH", 91, ["Q9"], [7; 6], "LOAD");
  ("NH", 102, ["Q0"], [7; 7], "LOAD");
  ("NLD", 102, [], [7; 0; 0; 0; 64], "X,Y");
  ("NBEG", 104, [], [7; 7; 1], "");
  ("MCOL", 142, ["X6"; "X3"], [0], "");
  ("MCOL", 145, ["X5"; "X2"], [4], "");
  ("MCOL", 208, ["X9"; "X3"], [1], "");
  ("MCOL", 214, ["X7"; "X2"], [5], "");
  ("MCOL", 291, ["X11"; "X3"], [2], "");
  ("MCOL", 297, ["X8"; "X2"], [6], "");
  ("MCOL", 348, ["X12"; "X3"], [3], "");
  ("NCOL", 355, ["Q12"], [0], "");
  ("NCOL", 355, ["Q13"], [8], "");
  ("NCOL", 355, ["Q14"], [2], "");
  ("NCOL", 355, ["Q15"], [10], "");
  ("NCOL", 355, ["Q16"], [4], "");
  ("NCOL", 355, ["Q17"], [12], "");
  ("NCOL", 355, ["Q19"], [6], "");
  ("NCOL", 355, ["Q18"], [14], "");
  ("MCOL", 356, ["X10"; "X2"], [7], "");
  ("MFIN", 371, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 375, [], [1; 256], "T2");
  ("MBEG", 376, [], [1; 1; 320; 1; 320; 1; 384], "T4=T3^2");
  ("MCOL", 478, ["X6"; "X3"], [0], "");
  ("MCOL", 481, ["X5"; "X2"], [4], "");
  ("MCOL", 544, ["X9"; "X3"], [1], "");
  ("MCOL", 551, ["X7"; "X2"], [5], "");
  ("NCOL", 586, ["Q0"], [1], "");
  ("NCOL", 586, ["Q1"], [9], "");
  ("NCOL", 586, ["Q2"], [3], "");
  ("NCOL", 586, ["Q3"], [11], "");
  ("NCOL", 586, ["Q4"], [5], "");
  ("NCOL", 586, ["Q5"], [13], "");
  ("NCOL", 586, ["Q7"], [7], "");
  ("NCOL", 586, ["Q6"], [15], "");
  ("NCR", 597, ["Q9"], [0], "");
  ("NCR", 603, ["Q10"], [8], "");
  ("NCR", 608, ["Q0"], [1], "");
  ("NCR", 614, ["Q1"], [9], "");
  ("NCR", 619, ["Q11"], [2], "");
  ("NCR", 624, ["Q12"], [10], "");
  ("MCOL", 628, ["X11"; "X3"], [2], "");
  ("NCR", 630, ["Q2"], [3], "");
  ("MCOL", 634, ["X8"; "X2"], [6], "");
  ("NCR", 635, ["Q3"], [11], "");
  ("NCR", 641, ["Q13"], [4], "");
  ("NCR", 646, ["Q14"], [12], "");
  ("NCR", 652, ["Q4"], [5], "");
  ("NCR", 657, ["Q5"], [13], "");
  ("NCR", 663, ["Q15"], [6], "");
  ("NCR", 668, ["Q16"], [14], "");
  ("NCR", 679, ["Q7"], [7], "");
  ("NCR", 682, ["Q6"], [15], "");
  ("MCOL", 684, ["X12"; "X3"], [3], "");
  ("NCR", 688, ["Q9"], [0], "");
  ("MCOL", 692, ["X10"; "X2"], [7], "");
  ("NCR", 693, ["Q8"], [8], "");
  ("NEND", 693, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8";
                 "Q1"; "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [8], "");
  ("MFIN", 708, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 711, [], [1; 384], "T4");
  ("NS", 720, ["SP"], [128; 144], "");
  ("NS", 722, ["SP"], [160; 176], "");
  ("NOUT", 722, [], [8; 0; 1; 128], "T0");
  ("NS", 727, ["SP"], [192; 208], "");
  ("NS", 748, ["SP"], [224; 240], "");
  ("NOUT", 748, [], [8; 1; 1; 192], "T1");
  ("LEND", 769, [], [1; 320], "T3");
  ("LEND", 769, [], [1; 448], "T5");
  ("LC", 785, ["X6"; "X4"], [], "");
  ("LC", 791, ["X5"; "X4"], [], "");
  ("LC", 800, ["X7"; "X4"], [], "");
  ("LC", 806, ["X8"; "X4"], [], "");
  ("LC", 816, ["X7"; "X4"], [], "");
  ("LC", 822, ["X8"; "X4"], [], "");
  ("LC", 831, ["X9"; "X4"], [], "");
  ("LC", 837, ["X10"; "X4"], [], "");
  ("NM", 840, ["X0"], [448], "");
  ("NM", 841, ["SP"], [320], "");
  ("NH", 846, ["Q3"], [9; 0], "LOAD");
  ("NH", 850, ["Q1"], [9; 1], "LOAD");
  ("NM", 850, ["X0"], [464], "");
  ("NM", 851, ["SP"], [336], "");
  ("NH", 856, ["Q5"], [9; 2], "LOAD");
  ("NH", 860, ["Q2"], [9; 3], "LOAD");
  ("LEND", 862, [], [0; 448], "E");
  ("NM", 862, ["X0"], [480], "");
  ("NM", 863, ["SP"], [352], "");
  ("NH", 868, ["Q7"], [9; 4], "LOAD");
  ("NH", 872, ["Q4"], [9; 5], "LOAD");
  ("NM", 872, ["X0"], [496], "");
  ("NM", 873, ["SP"], [368], "");
  ("NH", 878, ["Q9"], [9; 6], "LOAD");
  ("NH", 882, ["Q6"], [9; 7], "LOAD");
  ("NLD", 882, [], [9; 0; 448; 1; 320], "T6,T3");
  ("LC", 891, ["X6"; "X4"], [], "");
  ("LC", 898, ["X5"; "X4"], [], "");
  ("LC", 908, ["X7"; "X4"], [], "");
  ("LC", 915, ["X8"; "X4"], [], "");
  ("LC", 926, ["X4"; "X3"], [], "");
  ("LC", 933, ["X7"; "X3"], [], "");
  ("LC", 943, ["X8"; "X3"], [], "");
  ("LC", 950, ["X3"; "X2"], [], "");
  ("NM", 953, ["SP"], [384], "");
  ("NM", 954, ["SP"], [448], "");
  ("NH", 959, ["Q11"], [10; 0], "LOAD");
  ("NH", 963, ["Q8"], [10; 1], "LOAD");
  ("NM", 963, ["SP"], [400], "");
  ("NM", 964, ["SP"], [464], "");
  ("NH", 969, ["Q13"], [10; 2], "LOAD");
  ("NH", 973, ["Q10"], [10; 3], "LOAD");
  ("LEND", 975, [], [1; 384], "F");
  ("NM", 975, ["SP"], [416], "");
  ("NM", 976, ["SP"], [480], "");
  ("NH", 981, ["Q15"], [10; 4], "LOAD");
  ("NH", 985, ["Q12"], [10; 5], "LOAD");
  ("NM", 985, ["SP"], [432], "");
  ("NM", 986, ["SP"], [496], "");
  ("NH", 991, ["Q17"], [10; 6], "LOAD");
  ("NH", 995, ["Q0"], [10; 7], "LOAD");
  ("NLD", 995, [], [10; 1; 384; 1; 448], "T4,T5");
  ("MBEG", 1005, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("NS", 1007, ["X2"], [-112; -96], "");
  ("NS", 1010, ["X2"], [-80; -64], "");
  ("NS", 1012, ["X2"], [-48; -32], "");
  ("NS", 1015, ["X2"], [-16; 0], "");
  ("NS", 1018, ["X2"], [32; 48], "");
  ("NS", 1021, ["X2"], [64; 80], "");
  ("NS", 1023, ["X2"], [112; 128], "");
  ("NS", 1026, ["X2"], [144; 160], "");
  ("NBEG", 1028, [], [9; 10; 0], "");
  ("NM", 1028, ["X2"], [-112], "");
  ("NM", 1050, ["X2"], [-48], "");
  ("NM", 1075, ["X2"], [0], "");
  ("NM", 1099, ["X2"], [80], "");
  ("MCOL", 1113, ["X7"; "X4"], [0], "");
  ("MCOL", 1116, ["X5"; "X3"], [4], "");
  ("NM", 1121, ["X2"], [-16], "");
  ("NM", 1146, ["X2"], [64], "");
  ("NM", 1163, ["X2"], [-32], "");
  ("NM", 1187, ["X2"], [48], "");
  ("NM", 1198, ["X2"], [32], "");
  ("NM", 1204, ["X2"], [-96], "");
  ("MCOL", 1217, ["X10"; "X4"], [1], "");
  ("NM", 1220, ["X2"], [-80], "");
  ("MCOL", 1223, ["X8"; "X3"], [5], "");
  ("NM", 1231, ["X2"], [-64], "");
  ("NCOL", 1238, ["Q0"], [0], "");
  ("NCOL", 1240, ["Q13"], [2], "");
  ("NCOL", 1243, ["Q14"], [4], "");
  ("NCOL", 1246, ["Q15"], [6], "");
  ("NM", 1248, ["X2"], [32], "");
  ("NM", 1281, ["X2"], [160], "");
  ("NM", 1303, ["X2"], [144], "");
  ("NM", 1319, ["X2"], [128], "");
  ("MCOL", 1324, ["X12"; "X4"], [2], "");
  ("MCOL", 1330, ["X9"; "X3"], [6], "");
  ("NM", 1330, ["X2"], [112], "");
  ("NM", 1336, ["X2"], [48], "");
  ("NM", 1352, ["X2"], [64], "");
  ("NM", 1363, ["X2"], [80], "");
  ("NCOL", 1370, ["Q8"], [8], "");
  ("NCOL", 1372, ["Q10"], [10], "");
  ("NCOL", 1375, ["Q11"], [12], "");
  ("NCOL", 1378, ["Q12"], [14], "");
  ("NM", 1380, ["X2"], [-104], "");
  ("NM", 1402, ["X2"], [-40], "");
  ("NM", 1426, ["X2"], [-120], "");
  ("MCOL", 1428, ["X11"; "X4"], [3], "");
  ("MCOL", 1435, ["X11"; "X3"], [7], "");
  ("NM", 1440, ["X2"], [-56], "");
  ("MFIN", 1451, ["X6"; "X3"; "X5"; "X4"], [], "");
  ("MEND", 1454, [], [0; 128], "Z");
  ("MBEG", 1456, [], [0; 0; 448; 1; 448; 0; 192], "T=T6*T5");
  ("NM", 1456, ["X2"], [8], "");
  ("NM", 1470, ["X2"], [88], "");
  ("NM", 1481, ["X2"], [-8], "");
  ("NM", 1506, ["X2"], [72], "");
  ("NM", 1522, ["X2"], [-24], "");
  ("NM", 1547, ["X2"], [56], "");
  ("NM", 1558, ["X2"], [40], "");
  ("MCOL", 1564, ["X7"; "X4"], [0], "");
  ("NM", 1564, ["X2"], [-88], "");
  ("MCOL", 1568, ["X5"; "X3"], [4], "");
  ("NM", 1580, ["X2"], [-72], "");
  ("NCOL", 1592, ["Q1"], [1], "");
  ("NCOL", 1595, ["Q2"], [3], "");
  ("NCOL", 1598, ["Q3"], [5], "");
  ("NCOL", 1600, ["Q4"], [7], "");
  ("NM", 1602, ["X2"], [40], "");
  ("NM", 1624, ["X2"], [24], "");
  ("NM", 1638, ["X2"], [168], "");
  ("NM", 1649, ["X2"], [152], "");
  ("NM", 1665, ["X2"], [136], "");
  ("MCOL", 1668, ["X10"; "X4"], [1], "");
  ("MCOL", 1674, ["X8"; "X3"], [5], "");
  ("NM", 1676, ["X2"], [120], "");
  ("NM", 1682, ["X2"], [56], "");
  ("NM", 1698, ["X2"], [72], "");
  ("NM", 1709, ["X2"], [88], "");
  ("NCOL", 1716, ["Q5"], [9], "");
  ("NCOL", 1718, ["Q6"], [11], "");
  ("NCOL", 1721, ["Q7"], [13], "");
  ("NCOL", 1724, ["Q9"], [15], "");
  ("NCR", 1735, ["Q0"], [0], "");
  ("NCR", 1740, ["Q8"], [8], "");
  ("NCR", 1746, ["Q1"], [1], "");
  ("NCR", 1751, ["Q5"], [9], "");
  ("NCR", 1757, ["Q13"], [2], "");
  ("NCR", 1762, ["Q10"], [10], "");
  ("NCR", 1768, ["Q2"], [3], "");
  ("NCR", 1773, ["Q6"], [11], "");
  ("MCOL", 1775, ["X11"; "X2"], [2], "");
  ("NCR", 1779, ["Q14"], [4], "");
  ("MCOL", 1781, ["X6"; "X3"], [6], "");
  ("NCR", 1784, ["Q11"], [12], "");
  ("NCR", 1790, ["Q3"], [5], "");
  ("NCR", 1795, ["Q7"], [13], "");
  ("NCR", 1801, ["Q15"], [6], "");
  ("NCR", 1806, ["Q12"], [14], "");
  ("NCR", 1817, ["Q4"], [7], "");
  ("NCR", 1820, ["Q9"], [15], "");
  ("NCR", 1826, ["Q0"], [0], "");
  ("NCR", 1831, ["Q8"], [8], "");
  ("NEND", 1831, ["Q0"; "Q1"; "Q13"; "Q2"; "Q14"; "Q3"; "Q15"; "Q4"; "Q8";
                  "Q5"; "Q10"; "Q6"; "Q11"; "Q7"; "Q12"; "Q9"], [11], "");
  ("NS", 1867, ["X0"], [0; 16], "");
  ("NS", 1870, ["X0"], [32; 48], "");
  ("NOUT", 1870, [], [11; 0; 0; 0], "X");
  ("MCOL", 1879, ["X9"; "X2"], [3], "");
  ("NS", 1883, ["X0"], [64; 80], "");
  ("NS", 1886, ["X0"], [96; 112], "");
  ("NOUT", 1886, [], [11; 1; 0; 64], "Y");
  ("MCOL", 1887, ["X9"; "X3"], [7], "");
  ("MFIN", 1897, ["X5"; "X3"; "X4"; "X2"], [], "");
  ("MEND", 1899, [], [0; 192], "T")
];;

(* ========================================================================= *)
(* The point-operation pieces: the first accumulator (inline), the mixed     *)
(* addition and the doubling (local subroutines). ACC (X, Y, Z, T) at X0 =   *)
(* st; the selected entry (SX, SY, SK, all limbs <= 2 * (2^56 - 1)) at X1 =  *)
(* ep; temporaries in the 512 bytes at SP and the NEON R-buffers at SP +     *)
(* 1184 (640 bytes); the doubling also uses st + 448 (64 bytes).             *)
(* ========================================================================= *)

let c448s_initacc_goal mc = vsubst [mc,`mc:byte list`]
 `!st ep stackpointer sx sy pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1432) (stackpointer,512) /\
     nonoverlapping (word pc,1432) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512) /\
     nonoverlapping (ep,128) (stackpointer,512) /\
     nonoverlapping (ep,128) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = ep /\ read SP s = stackpointer /\
               bignum_from_memory (ep,8) s = sx /\
               bignum_from_memory (word_add ep (word 64),8) s = sy /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 144115188075855870 sy)
          (\s. read PC s = word(pc + 1432) /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               bignum_from_memory (word_add st (word 128),8) s = 1 /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                &(r56_value sx)) (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                &(r56_value sy)) (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                &(r56_value sx) * &(r56_value sy)) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,256)])`;;

let c448s_madd_goal mc = vsubst [mc,`mc:byte list`]
 `!st ep stackpointer x y z t sx sy sk pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,8624) (stackpointer,512) /\
     nonoverlapping (word pc,8624) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (word pc,8624) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (ep,192) (stackpointer,512) /\
     nonoverlapping (ep,192) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (ep,192) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = ep /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               bignum_from_memory (ep,8) s = sx /\
               bignum_from_memory (word_add ep (word 64),8) s = sy /\
               bignum_from_memory (word_add ep (word 128),8) s = sk /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z /\
               r56_bounded 72058693549555711 t /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 144115188075855870 sy /\
               r56_bounded 144115188075855870 sk)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)) *
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(word_add stackpointer (word 1184),640);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

let c448s_dbl_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,7600) (stackpointer,512) /\
     nonoverlapping (word pc,7600) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (word pc,7600) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),640)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&(r56_value y) pow 2 - &(r56_value x) pow 2))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
                (&(r56_value y) pow 2 - &(r56_value x) pow 2))
               (mod &p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(word_add stackpointer (word 1184),640);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

(* The setup: digitize the inputs (name, field name, base, offset), expand   *)
(* the bounds and reset the hint state.                                      *)

let C448S_INTRO_TAC names =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,_,b,off) ->
    let bt = mk_var(b,`:int64`) in
    let tm = if off = 0 then
      subst [bt,`b:int64`] `bignum_from_memory (b,8) s0` else
      subst [bt,`b:int64`; mk_small_numeral off,`k:num`]
       `bignum_from_memory (word_add b (word k),8) s0` in
    BIGNUM_LDIGITIZE_TAC (v^"_") tm) names THEN
  MAP_EVERY (fun (v,_,_,_) ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = mk_var(v,`:num`))))
    names THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := map (fun (v,n,_,_) -> (n, c448_r56_atoms (v^"_"))) names;
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g);;

let C448S_INITACC_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let is_one c = is_eq c && rhs c = `1` in
  let ones = filter is_one (conjuncts w) in
  (SUBGOAL_THEN (list_mk_conj ones) ASSUME_TAC THENL
    [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
     ASM_REWRITE_TAC[bignum_of_wordlist] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
     ASM_REWRITE_TAC[] THEN R56_FINISH_TAC]) gl;;

let C448S_INITACC_TAC execth hints =
  C448S_INTRO_TAC ["sx","SX","ep",0; "sy","SY","ep",64] THEN
  R56N_HINTS_TAC execth 0 hints THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C448S_INITACC_FINISH_TAC;;

let C448S_MADD_TAC execth hints =
  C448S_INTRO_TAC
   ["x","X","st",0; "y","Y","st",64; "z","Z","st",128; "t","T","st",192;
    "sx","SX","ep",0; "sy","SY","ep",64; "sk","SK","ep",128] THEN
  R56N_HINTS_TAC execth 0 hints THEN
  N28_STEPS_TAC execth [2156] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

let C448S_DBL_TAC execth hints =
  C448S_INTRO_TAC ["x","X","st",0; "y","Y","st",64; "z","Z","st",128] THEN
  R56N_HINTS_TAC execth 0 hints THEN
  N28_STEPS_TAC execth [1900] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

(* ========================================================================= *)
(* Lemmas for the main code.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Memory reads: sub-ranges of a read, the table chunks and the 64-byte      *)
(* coordinates assembled from four 16-byte chunks.                           *)
(* ------------------------------------------------------------------------- *)

let C448S_READ_SUB = prove
 (`!a n k l s.
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         (read (memory :> bytes(a,n)) s DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) l = l` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let C448S_READ_BYTES128_WORD = prove
 (`!a s. read (memory :> bytes128 a) s = word(read (memory :> bytes(a,16)) s)`,
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read]);;

let C448S_WORD_MOD_128 = prove
 (`!x. (word(x MOD 2 EXP 128):int128) = word x`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_128; MOD_MOD_REFL]);;

let C448S_TABLE_READ_TQ = prove
 (`!tab s tb.
     read (memory :> bytes(tab,30720)) s = tb
     ==> !t k. t < 15 /\ k < 128
               ==> read (memory :> bytes128
                          (word_add tab (word(2048 * t + 16 * k)))) s =
                   c448s_tq tb t k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[C448S_READ_BYTES128_WORD; c448s_tq] THEN
  MP_TAC(ISPECL [`tab:int64`; `30720`; `2048 * t + 16 * k`; `16`;
                 `s:armstate`] C448S_READ_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 16 = 128`; C448S_WORD_MOD_128]);;

(* four 16-byte reads as one 64-byte read *)

let C448S_READ_BYTES64_128 = prove
 (`!a s. read (memory :> bytes(a,64)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  MP_TAC(ISPECL [`a:int64`; `16`; `48`;
                 `read memory s`] READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add a (word 16):int64`; `16`; `32`; `read memory s`]
                READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add a (word 32):int64`; `16`; `16`; `read memory s`]
                READ_BYTES_COMBINE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_RULE `word_add (word_add a (word 16)) (word 16):int64 =
                         word_add a (word 32)`;
              WORD_RULE `word_add (word_add a (word 32)) (word 16):int64 =
                         word_add a (word 48)`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The selected entries in the buffer: round i, block m at                   *)
(* 960 * (14 - i) + 192 * (4 - m), coordinates x, y, k at +0, +64, +128.     *)
(* ------------------------------------------------------------------------- *)

let c448s_sub = new_definition
 `c448s_sub b k = (b DIV 2 EXP (8 * k)) MOD 2 EXP 512`;;

let c448s_bufok = new_definition
 `c448s_bufok u b <=>
    !m i. m < 5 /\ i < 15
          ==> c448s_selrep
               (group_zpow edwards448_group F_448 (edwards448_comb_comb u m i))
               (c448s_sub b (960 * (14 - i) + 192 * (4 - m)),
                c448s_sub b (960 * (14 - i) + 192 * (4 - m) + 64),
                c448s_sub b (960 * (14 - i) + 192 * (4 - m) + 128))`;;

let C448S_BUF_READ = prove
 (`!a s k. k + 64 <= 14400
           ==> read (memory :> bytes(word_add a (word k),64)) s =
               c448s_sub (read (memory :> bytes(a,14400)) s) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448s_sub] THEN
  ASM_SIMP_TAC[C448S_READ_SUB; ARITH_RULE `8 * 64 = 512`]);;

(* ------------------------------------------------------------------------- *)
(* The comb steps with the selected-entry representation c448s_selrep.       *)
(* ------------------------------------------------------------------------- *)

let C448S_ACCREP_MADD = prove
 (`!P Q x y z t sx sy sk x3 y3 z3 t3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     c448_accrep P (x,y,z,t) /\ c448s_selrep Q (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep (group_mul edwards448_group P Q) (x3,y3,z3,t3)`,
  REWRITE_TAC[c448_accrep; c448s_selrep; c448_maddpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `r56_value t`;
    `r56_value sx`; `r56_value sy`; `r56_value sk`] THEN
  ASM_REWRITE_TAC[]);;

let C448S_ACCREP_FIRST = prove
 (`!Q sx sy sk x y z t.
     c448s_selrep Q (sx,sy,sk) /\ c448_firstpost (sx,sy) (x,y,z,t)
     ==> c448_accrep Q (x,y,z,t)`,
  REWRITE_TAC[c448_accrep; c448s_selrep; c448_firstpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[C448_R56_ONE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC C448_FIRST_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value sx`; `r56_value sy`; `r56_value sk`] THEN
  ASM_REWRITE_TAC[]);;

let C448S_FIRST_STEP = prove
 (`!u sx sy sk x y z t.
     c448s_selrep
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 14))
      (sx,sy,sk) /\
     c448_firstpost (sx,sy) (x,y,z,t)
     ==> c448_accrep
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u 14 4))
          (x,y,z,t)`,
  REWRITE_TAC[EDWARDS448_COMB_ACC_FIRST_GROUP] THEN
  MESON_TAC[C448S_ACCREP_FIRST]);;

let C448S_ADD_STEP = prove
 (`!u i m x y z t sx sy sk x3 y3 z3 t3.
     i < 15 /\ m < 4 /\
     c448_accrep
      (group_zpow edwards448_group F_448 (edwards448_comb_acc u i (m + 1)))
      (x,y,z,t) /\
     c448s_selrep
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u m i))
      (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u i m))
          (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] EDWARDS448_COMB_ACC_STEP_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C448S_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN]);;

let C448S_ADD_TOP = prove
 (`!u i x y z t sx sy sk x3 y3 z3 t3.
     i < 14 /\
     c448_accrep
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (i + 1) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (i + 1) 0)))
      (x,y,z,t) /\
     c448s_selrep
      (group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 i))
      (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448 (edwards448_comb_acc u i 4))
          (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`] EDWARDS448_COMB_ACC_DOUBLE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C448S_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN] THEN
  MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[C448_ZPOW_IN]);;

(* ------------------------------------------------------------------------- *)
(* The buffer after the gather: from the selection theorem of the table and  *)
(* the 225 selected coordinates in the buffer, c448s_bufok.                  *)
(* ------------------------------------------------------------------------- *)

let C448S_DIVMOD3 = prove
 (`!a g. g < 3 ==> (3 * a + g) DIV 3 = a /\ (3 * a + g) MOD 3 = g`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; ARITH_EQ; DIV_LT; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let C448S_BUFOK_LEMMA = prove
 (`!u b tb.
     (!u m i. m < 5 /\ i < 15
        ==> c448s_selrep
             (group_zpow edwards448_group F_448 (edwards448_comb_comb u m i))
             (c448s_part tb (3 * (4 - m)) (c448s_idxv u m) (c448s_mskv u m) i,
              c448s_part tb (3 * (4 - m) + 1) (c448s_idxv u m) (word 0) i,
              c448s_part tb (3 * (4 - m) + 2) (c448s_idxv u m)
                         (c448s_mskv u m) i)) /\
     (!t i. t < 15 /\ i < 15
        ==> c448s_sub b (960 * (14 - i) + 64 * t) =
            c448s_part tb t (c448s_idxv u (4 - t DIV 3))
              (if t MOD 3 = 1 then word 0 else c448s_mskv u (4 - t DIV 3)) i)
     ==> c448s_bufok u b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c448s_bufok] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `i:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `m:num`; `i:num`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`3 * (4 - m) + 0`; `i:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`3 * (4 - m) + 1`; `i:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`3 * (4 - m) + 2`; `i:num`])] THEN
  SIMP_TAC[C448S_DIVMOD3; ARITH_RULE `0 < 3 /\ 1 < 3 /\ 2 < 3`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[ARITH_RULE `m < 5 ==> 4 - (4 - m) = m`;
               ARITH_RULE `m < 5 ==> 3 * (4 - m) + 2 < 15 /\
                                     3 * (4 - m) + 1 < 15 /\
                                     3 * (4 - m) + 0 < 15`] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The constants held in Q28, Q29, Q30 for the gather.                       *)
(* ------------------------------------------------------------------------- *)

let C448S_KV_VALUES = prove
 (`c448s_kv 0 = word 1329227995784915854529120580608720895 /\
   c448s_kv 1 = word 664613997892457918077217050468548607 /\
   c448s_kv 2 = word 1329227995784915854529120580608720894`,
  REWRITE_TAC[c448s_kv; c448s_kw] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The 64-byte selected coordinates written by one gather iteration (part t  *)
(* of all 15 rounds) from the 16-byte chunks of the body's postcondition.    *)
(* ------------------------------------------------------------------------- *)

let C448S_TBL_PARTS = prove
 (`!sp N s tb t ix mk.
     (!i c. i < 15 /\ c < 4
            ==> read (memory :> bytes128
                       (word_add sp (word(N + 960 * (14 - i) + 16 * c)))) s =
                c448s_chunk (c448s_tq tb t) ix mk c i)
     ==> !i. i < 15
             ==> read (memory :> bytes(word_add sp (word(N + 960 * (14 - i))),
                                      64)) s =
                 c448s_part tb t ix mk i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[C448S_READ_BYTES64_128; c448s_part] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun c -> MP_TAC(SPECL [`i:num`; c] th))
      [`0`; `1`; `2`; `3`]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 4 /\ 1 < 4 /\ 2 < 4 /\ 3 < 4`] THEN
  REWRITE_TAC[ARITH_RULE
   `16 * 0 = 0 /\ 16 * 1 = 16 /\ 16 * 2 = 32 /\ 16 * 3 = 48`;
   ADD_CLAUSES] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* An entry coordinate in the buffer (at stackpointer + 2608) by its address *)
(* and, conversely, a buffer sub-range as a memory read.                     *)
(* ------------------------------------------------------------------------- *)

let C448S_BUF_READ8 = prove
 (`!sp s a k.
     a = word_add sp (word(2608 + k)) /\ k + 64 <= 14400
     ==> read (memory :> bytes(a,8 * 8)) s =
         c448s_sub (read (memory :> bytes(word_add sp (word 2608),14400)) s)
                   k`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[WORD_RULE
   `word_add sp (word(2608 + k)):int64 =
    word_add (word_add sp (word 2608)) (word k)`] THEN
  ASM_SIMP_TAC[C448S_BUF_READ]);;

let C448S_BUF_READ_SYM = prove
 (`!a s k.
     k + 64 <= 14400
     ==> c448s_sub (read (memory :> bytes(a,14400)) s) k =
         read (memory :> bytes(word_add a (word k),64)) s`,
  SIMP_TAC[C448S_BUF_READ]);;

(* ------------------------------------------------------------------------- *)
(* The comb steps indexed as in the loop: iteration j does round             *)
(* 14 - (j + 1) after the doubling of the accumulator of round 14 - j.       *)
(* ------------------------------------------------------------------------- *)

let C448S_ADD_STEP_J = prove
 (`!u jj m x y z t sx sy sk x3 y3 z3 t3.
     jj <= 14 /\ m < 4 /\
     c448_accrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_acc u (14 - jj) (m + 1))) (x,y,z,t) /\
     c448s_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb u m (14 - jj))) (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - jj) m))
          (x3,y3,z3,t3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C448S_ADD_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let C448S_ADD_TOP_J = prove
 (`!u j x y z t sx sy sk x3 y3 z3 t3.
     j < 14 /\
     c448_accrep
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0)))
      (x,y,z,t) /\
     c448s_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb u 4 (14 - (j + 1)))) (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - (j + 1)) 4)) (x3,y3,z3,t3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C448S_ADD_TOP THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  SUBGOAL_THEN `14 - (j + 1) + 1 = 14 - j` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  ARITH_TAC);;

(* ========================================================================= *)
(* The main code, from pc + 0x30 to the epilogue, with SP = stackpointer +   *)
(* 304 (the inverse uses the 304 bytes below it). Frame, relative to         *)
(* stackpointer: SP area 304..816 (scratch), x0 = 816: ACC X, Y, Z, T at     *)
(* 816, 880, 944, 1008, T6 at 1264, u at 1328, res at 1400, the entry        *)
(* pointer at 1408, the round counter at 1416, the 7-word Z (X for x448) and *)
(* its inverse at 1424, the NEON R-buffers at 1488 (640), the records at     *)
(* 2128 (480) and the selected entries at 2608 (14400; round i at 2608 + 960 *)
(* * (14 - i), block m at + 192 * (4 - m) in it).                            *)
(*                                                                           *)
(* Offsets are those of edwards448_scalarmulbase_alt; for                    *)
(* curve448_x448base_alt the code from the end of the recode on is 8 bytes   *)
(* later (c448s_sh).                                                         *)
(* ========================================================================= *)

type c448s_config =
  { c448s_cmc : thm;                      (* SPECL [pc; tables] mc *)
    c448s_cexec : thm * thm option array;
    c448s_xv : bool;
    c448s_sh : int;
    c448s_data : term;                    (* the table data constant *)
    c448s_recode : thm * thm;
    c448s_records : thm * thm;
    c448s_tblbody : thm * thm;
    c448s_initacc : thm * thm;
    c448s_madd : thm * thm;
    c448s_dbl : thm * thm;
    c448s_tablesel : thm;
    c448s_subs : int * int;               (* madd, dbl *)
    c448s_ecfg : c448_config };;          (* for the old exit tactics *)

let c448s_o cfg k = if k >= 0x160 then k + cfg.c448s_sh else k;;

let c448s_pco cfg k = c448_pcp (c448s_o cfg k);;

let c448s_tbt cfg = mk_comb(`num_of_bytelist:byte list->num`,cfg.c448s_data);;

let c448s_table_fact cfg =
  mk_eq(`read (memory :> bytes(word tables,30720)) s`,c448s_tbt cfg);;

let c448s_common =
  [`read SP s = word_add stackpointer (word 304)`;
   `read (memory :> bytes64 (word_add stackpointer (word 1400))) s = res`];;

(* The mid conditions: after the recode (u), after the records, after the    *)
(* gather (the buffer), and in the point arithmetic (with the entry pointer *)
(* at 1408, in the loop the counter at 1416, and the accumulator).           *)

let c448s_mid_u cfg =
  mk_abs(`s:armstate`,list_mk_conj(c448s_common @
   [c448s_table_fact cfg;
    `read (memory :> bytes(word_add stackpointer (word 1328),8 * 8)) s =
     u`]));;

let c448s_records_fact =
 `!m g. m < 5 /\ g < 3
        ==> read (memory :> bytes128
              (word_add stackpointer
                (word(2128 + 96 * (4 - m) + 32 * g)))) s =
            c448s_idxv u m /\
            read (memory :> bytes128
              (word_add stackpointer
                (word(2128 + 96 * (4 - m) + 32 * g + 16)))) s =
            (if g = 1 then word 0 else c448s_mskv u m)`;;

let c448s_mid_rec cfg =
  mk_abs(`s:armstate`,list_mk_conj(c448s_common @
   [c448s_table_fact cfg; c448s_records_fact]));;

let c448s_buf_tm =
  `read (memory :> bytes(word_add stackpointer (word 2608),14400)) s`;;

let c448s_bufok_tm = mk_comb(`c448s_bufok u`,c448s_buf_tm);;

let c448s_mid_buf =
  mk_abs(`s:armstate`,list_mk_conj(c448s_common @ [c448s_bufok_tm]));;

let c448s_ptr_fact p =
  mk_eq(`read (memory :> bytes64 (word_add stackpointer (word 1408))) s`,p);;

let c448s_cnt_fact =
  `read (memory :> bytes64 (word_add stackpointer (word 1416))) s =
   word_sub (word 13) (word j)`;;

let c448s_mid loop ptr acc =
  mk_abs(`s:armstate`,list_mk_conj(c448s_common @
   [`read X0 s = word_add stackpointer (word 816)`; c448s_bufok_tm;
    c448s_ptr_fact ptr] @
   (if loop then [c448s_cnt_fact] else []) @
   (match acc with Some a -> [c448_accfact a] | None -> [])));;

(* the entry pointer: before the loop and in iteration j *)

let c448s_ptr14 n =
  subst [mk_small_numeral n,`n:num`] `word_add stackpointer (word n):int64`;;

let c448s_ptrj n =
  subst [mk_small_numeral n,`n:num`]
   `word_add stackpointer (word(n + 960 * (j + 1))):int64`;;

(* the buffer offset of an entry coordinate: n bytes into round 14, or into  *)
(* the round 14 - (j + 1) of iteration j                                     *)

let c448s_kf14 n = mk_small_numeral n;;

let c448s_kfj n =
  if n = 0 then `960 * (j + 1)`
  else mk_binop `(+):num->num->num` `960 * (j + 1)` (mk_small_numeral n);;

(* the loop invariant: iteration j does round 14 - (j + 1) *)

let c448s_pq =
  list_mk_abs([`j:num`; `s:armstate`],
   mk_conj(list_mk_conj(c448s_common @
     [`read X0 s = word_add stackpointer (word 816)`;
      c448s_bufok_tm;
      c448s_ptr_fact (c448s_ptrj 2608);
      c448s_cnt_fact;
      c448_accfact (c448_zpow (c448_accv `j:num` 0))]),
    `read CF s <=> ~(j = 14)`));;

(* ------------------------------------------------------------------------- *)
(* Generic tactics.                                                          *)
(* ------------------------------------------------------------------------- *)

(* the buffer read of state sv as bv *)

let C448S_BUF_ABBREV_TAC sv =
  ABBREV_TAC (mk_eq(`bv:num`,vsubst [sv,`s:armstate`] c448s_buf_tm));;

(* an equation between two addresses stackpointer + offset *)

let C448S_ADDR_EQ_TAC =
  (AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC) ORELSE CONV_TAC WORD_RULE;;

let C448S_ARITH_TAC = ARITH_TAC ORELSE ASM_ARITH_TAC;;

(* The selected entry of round itm (a term) and block m, at buffer offset    *)
(* kf(192 * (4 - m)): its representation (from c448s_bufok u bv) with the    *)
(* coordinates abbreviated as xt, yt, kt, and their reads at state sv from   *)
(* the address in X1 (in the forms that the subroutine simulation gives).    *)

let C448S_ENTRY_TAC sv itm m kf : tactic = fun (asl,w as gl) ->
  let mt = mk_small_numeral m in
  let okth = snd(find (fun (_,th) ->
    can (term_match [] `c448s_bufok u bv`) (concl th)) asl) in
  let base = 192 * (4 - m) in
  let ks = map (fun g -> kf (base + 64 * g)) [0;1;2] in
  let subs = map (fun k -> list_mk_comb(`c448s_sub`,[`bv:num`; k])) ks in
  let selt = list_mk_comb(`c448s_selrep`,
   [c448_zpow(list_mk_comb(`edwards448_comb_comb`,[`u:num`; mt; itm]));
    c448_tuple subs]) in
  let x1t = vsubst [sv,`s:armstate`] `read X1 s` in
  let v = rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhs(concl th) = x1t) asl))) in
  let norm t =
    try rand(concl(NORMALIZE_RELATIVE_ADDRESS_CONV t)) with Failure _ -> t in
  let addr g =
    if g = 0 then norm v else
    norm (subst [v,`v:int64`; mk_small_numeral(64 * g),`n:num`]
           `word_add v (word n):int64`) in
  let names = ["xt"; "yt"; "kt"] in
  let readt g =
    subst [addr g,`a:int64`; sv,`s:armstate`;
           mk_var(el g names,`:num`),`x:num`]
     `read (memory :> bytes(a,8 * 8)) s = x` in
  let READ_TAC g =
    MP_TAC(SPECL [`stackpointer:int64`; sv; addr g; el g ks]
                 C448S_BUF_READ8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [C448S_ADDR_EQ_TAC; C448S_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] in
  (SUBGOAL_THEN selt ASSUME_TAC THENL
    [MP_TAC(SPECL [mt; itm] (GEN_REWRITE_RULE I [c448s_bufok] okth)) THEN
     ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN C448S_ARITH_TAC;
                     ALL_TAC] THEN
     MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
     REPEAT CONJ_TAC THEN AP_TERM_TAC THEN C448S_ARITH_TAC;
     ALL_TAC] THEN
   MAP_EVERY (fun (n,t) -> ABBREV_TAC (mk_eq(mk_var(n,`:num`),t)))
    (zip names subs) THEN
   FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [c448s_selrep] o
     check (fun th ->
       can (term_match [] `c448s_selrep P (xt:num,yt:num,kt:num)`)
           (concl th))) THEN
   MAP_EVERY (fun g -> SUBGOAL_THEN (readt g) ASSUME_TAC THENL
                        [READ_TAC g; ALL_TAC]) [0;1;2]) gl;;

(* ------------------------------------------------------------------------- *)
(* Segment A: the res save and the recode.                                   *)
(* ------------------------------------------------------------------------- *)

let C448S_INIT_TAC cfg =
  let mc,th = cfg.c448s_recode in
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC cfg.c448s_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,0x34,mc,th)
   [`read SP s`; `scalar:int64`; `n:num`; c448_pcp 0x34] 2 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Segment B: the records.                                                   *)
(* ------------------------------------------------------------------------- *)

let C448S_RECORDS_SEG_TAC cfg =
  let mc,th = cfg.c448s_records in
  ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,c448s_o cfg 0x160,mc,th)
   [`read SP s`; `u:num`; c448s_pco cfg 0x160] 1 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `304 + 1824 + x = 2128 + x`]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Segment C: the gather, 15 iterations of the TBL loop (unrolled), each     *)
(* giving the 15 selected coordinates of one table part.                     *)
(* ------------------------------------------------------------------------- *)

let C448S_RECORDS_EXPAND_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `c448s_idxv`)) (concl th) then
      STRIP_ASSUME_TAC(CONV_RULE
       (REWRITE_CONV[IMP_CONJ; RIGHT_FORALL_IMP_THM] THENC
        TOP_DEPTH_CONV EXPAND_CASES_CONV THENC
        NUM_REDUCE_CONV THENC REWRITE_CONV[]) th)
    else failwith "C448S_RECORDS_EXPAND_TAC");;

let C448S_KV_TAC : tactic =
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM C448S_KV_VALUES]);;

(* the table chunks of part t at state sv *)

let C448S_TQ_FACT_TAC sv t : tactic =
  let rd = vsubst [sv,`s:armstate`]
    `read (memory :> bytes(word tables,30720)) s` in
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhs c = rd then
      ASSUME_TAC(REWRITE_RULE[ADD_CLAUSES] (CONV_RULE NUM_REDUCE_CONV
       (SPEC (mk_small_numeral t) (MATCH_MP C448S_TABLE_READ_TQ th))))
    else failwith "C448S_TQ_FACT_TAC");;

(* the 15 64-byte coordinates of the part just written *)

let C448S_PARTS_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `c448s_chunk`)) (concl th) then
      STRIP_ASSUME_TAC(CONV_RULE(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)
       (MATCH_MP C448S_TBL_PARTS th))
    else failwith "C448S_PARTS_TAC");;

let C448S_TBL_ITER_TAC cfg t =
  let mc,th = cfg.c448s_tblbody in
  let n = 13 + 3 * t in
  let sv = mk_var("s"^string_of_int(n-1),`:armstate`) in
  let m = 4 - t / 3 and g = t mod 3 in
  let mt = mk_small_numeral m in
  let ix = list_mk_comb(`c448s_idxv`,[`u:num`; mt]) in
  let mk = if g = 1 then `word 0:int128`
           else list_mk_comb(`c448s_mskv`,[`u:num`; mt]) in
  let q = list_mk_comb(`c448s_tq`,[c448s_tbt cfg; mk_small_numeral t]) in
  C448S_TQ_FACT_TAC sv t THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,c448s_o cfg 0x6e0,mc,th)
   [`read X1 s`; `read X2 s`; `read X3 s`; ix; mk; q;
    c448s_pco cfg 0x6e0] n THEN
  C448S_PARTS_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec [n+1; n+2];;

let C448S_BUFOK_FINISH_TAC cfg =
  MATCH_MP_TAC C448S_BUFOK_LEMMA THEN EXISTS_TAC (c448s_tbt cfg) THEN
  CONJ_TAC THENL [MATCH_ACCEPT_TAC cfg.c448s_tablesel; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SIMP_TAC[C448S_BUF_READ_SYM; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[];;

let C448S_GATHER_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448S_RECORDS_EXPAND_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec (1--2) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC cfg.c448s_cexec (3--12) THEN
  C448S_KV_TAC THEN
  MAP_EVERY (C448S_TBL_ITER_TAC cfg) (0--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C448S_BUFOK_FINISH_TAC cfg;;

(* ------------------------------------------------------------------------- *)
(* The point arithmetic segments.                                            *)
(* ------------------------------------------------------------------------- *)

(* the first accumulator from round 14, block 4 (at the buffer start) *)

let C448S_INITACC_SEG_TAC cfg =
  let mc,th = cfg.c448s_initacc in
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  ARM_STEPS_TAC cfg.c448s_cexec (1--2) THEN
  C448S_ENTRY_TAC `s2:armstate` `14` 4 c448s_kf14 THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,c448s_o cfg 0xfb8,mc,th)
   [`word_add stackpointer (word 816):int64`; `read X1 s`; `read SP s`;
    `xt:num`; `yt:num`; c448s_pco cfg 0xfb8] 3 THEN
  C448_ABBREV_READS_TAC `s3:armstate` ["xb",816; "yb",880; "wb",1008] THEN
  SUBGOAL_THEN `c448_firstpost (xt,yt) (xb,yb,1,wb)` ASSUME_TAC THENL
   [REWRITE_TAC[c448_firstpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `xt:num`; `yt:num`; `kt:num`;
                `xb:num`; `yb:num`; `1`; `wb:num`] C448S_FIRST_STEP) THEN
  C448_ANTS_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec (4--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* A mixed addition segment: ldr x1 (the entry pointer); add x2, x1, #192;   *)
(* str x2; bl madd, adding the entry of round itm, block m.                  *)

let C448S_MADD_SEG_TAC cfg itm m kf addth =
  let moff,_ = cfg.c448s_subs and mc,th = cfg.c448s_madd in
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C448_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec (1--4) THEN
  C448S_ENTRY_TAC `s4:armstate` itm m kf THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,moff,mc,th)
   [`word_add stackpointer (word 816):int64`; `read X1 s`; `read SP s`;
    `xa:num`; `ya:num`; `za:num`; `wa:num`; `xt:num`; `yt:num`; `kt:num`;
    c448_pcp moff; `read X30 s`] 5 THEN
  C448_ABBREV_READS_TAC `s5:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c448_maddpost (xa,ya,za,wa) (xt,yt,kt) (xb,yb,zb,wb)`
  ASSUME_TAC THENL
   [REWRITE_TAC[c448_maddpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC addth THEN C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN C448S_ADDR_EQ_TAC;;

let c448s_addth14 m =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL ([`u:num`; `14`; mk_small_numeral m] @ c448_vars4 "a" @
           c448_vars3 "t" @ c448_vars4 "b") C448S_ADD_STEP);;

let c448s_addthj m =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL ([`u:num`; `j + 1`; mk_small_numeral m] @ c448_vars4 "a" @
           c448_vars3 "t" @ c448_vars4 "b") C448S_ADD_STEP_J);;

let c448s_topth =
  SPECL ([`u:num`; `j:num`] @ c448_vars4 "a" @ c448_vars3 "t" @
         c448_vars4 "b") C448S_ADD_TOP_J;;

(* The doubling at the head of the loop body. *)

let C448S_DBL_SEG_TAC cfg =
  let _,off = cfg.c448s_subs and mc,th = cfg.c448s_dbl in
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C448_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448s_cmc,cfg.c448s_cexec,off,mc,th)
   [`word_add stackpointer (word 816):int64`; `read SP s`;
    `xa:num`; `ya:num`; `za:num`; c448_pcp off; `read X30 s`] 2 THEN
  C448_ABBREV_READS_TAC `s2:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c448_dblpost (xa,ya,za) (xb,yb,zb,wb)` ASSUME_TAC THENL
   [REWRITE_TAC[c448_dblpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL ([c448_accv `j:num` 0] @ c448_vars4 "a" @ c448_vars4 "b")
                C448_DOUBLE_STEP_W) THEN
  C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* mov x2, #13; str x2, [sp, #1112] *)

let C448S_LOOPINIT_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  ARM_STEPS_TAC cfg.c448s_cexec (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[SUB_0; WORD_SUB_0; ARITH_RULE `2608 + 960 * (0 + 1) = 3568`] THEN
  ASM_REWRITE_TAC[];;

(* ldr x2, [sp, #1112]; subs x2, x2, #1; str x2, [sp, #1112] *)

let C448S_COUNTER_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  MP_TAC(SPEC `j:num` C448_COUNTER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC cfg.c448s_cexec (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_1] THEN
  REPEAT CONJ_TAC THEN (C448S_ADDR_EQ_TAC ORELSE ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Round 14 before the loop, the loop body and the back edge.                *)
(* ------------------------------------------------------------------------- *)

let C448S_ROUND14_TAC cfg =
  let zp m = c448_zpow
   (list_mk_comb(`edwards448_comb_acc`,[`u:num`; `14`; mk_small_numeral m])) in
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0x1558)
   (c448s_mid false (c448s_ptr14 2800) (Some(zp 4))) THEN
  CONJ_TAC THENL [C448S_INITACC_SEG_TAC cfg; ALL_TAC] THEN
  MAP_EVERY (fun (m,off,p) ->
    ENSURES_SEQUENCE_TAC (c448s_pco cfg (off + 16))
     (c448s_mid false (c448s_ptr14 (p + 192)) (Some(zp m))) THEN
    CONJ_TAC THENL
     [C448S_MADD_SEG_TAC cfg `14` m c448s_kf14 (c448s_addth14 m);
      ALL_TAC])
   [3,0x1558,2800; 2,0x1568,2992; 1,0x1578,3184; 0,0x1588,3376] THEN
  C448S_LOOPINIT_TAC cfg;;

let C448S_BODY_TAC cfg =
  let itm = `14 - (j + 1)` in
  let zp m = c448_zpow (c448_accv `j + 1` m) in
  let a = c448_zpow (c448_accv `j:num` 0) in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0x15a4)
   (c448s_mid true (c448s_ptrj 2608)
     (Some(list_mk_comb(`group_mul edwards448_group`,[a;a])))) THEN
  CONJ_TAC THENL [C448S_DBL_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0x15b4)
   (c448s_mid true (c448s_ptrj 2800) (Some(zp 4))) THEN
  CONJ_TAC THENL
   [C448S_MADD_SEG_TAC cfg itm 4 c448s_kfj c448s_topth; ALL_TAC] THEN
  MAP_EVERY (fun (m,off,p) ->
    ENSURES_SEQUENCE_TAC (c448s_pco cfg (off + 16))
     (c448s_mid true (c448s_ptrj (p + 192)) (Some(zp m))) THEN
    CONJ_TAC THENL
     [C448S_MADD_SEG_TAC cfg itm m c448s_kfj (c448s_addthj m); ALL_TAC])
   [3,0x15b4,2800; 2,0x15c4,2992; 1,0x15d4,3184; 0,0x15e4,3376] THEN
  C448S_COUNTER_TAC cfg;;

let C448S_BACKEDGE_TAC cfg =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  C448S_BUF_ABBREV_TAC `s0:armstate` THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  ARM_STEPS_TAC cfg.c448s_cexec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The whole main code.                                                      *)
(* ------------------------------------------------------------------------- *)

let C448S_PRE_TAC cfg =
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0x160) (c448s_mid_u cfg) THEN
  CONJ_TAC THENL [C448S_INIT_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0x6b0) (c448s_mid_rec cfg) THEN
  CONJ_TAC THENL [C448S_RECORDS_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448s_pco cfg 0xfb0) c448s_mid_buf THEN
  CONJ_TAC THENL [C448S_GATHER_TAC cfg; ALL_TAC] THEN
  C448S_ROUND14_TAC cfg;;

let C448S_DRIVER_TAC cfg bldth =
  C448_OPEN_TAC cfg.c448s_ecfg THEN
  REWRITE_TAC[bldth] THEN
  ENSURES_WHILE_PUP_TAC `14` (c448s_pco cfg 0x15a0) (c448s_pco cfg 0x1600)
   c448s_pq THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; C448S_PRE_TAC cfg; C448S_BODY_TAC cfg; C448S_BACKEDGE_TAC cfg;
    if cfg.c448s_xv then C448_XEXIT_TAC cfg.c448s_ecfg
    else C448_EXIT_TAC cfg.c448s_ecfg];;

(* ========================================================================= *)
(* The constant-time and memory safety proofs: the statements of the local   *)
(* subroutines madd and dbl, and the main proof for both functions,          *)
(* configured by c448s_safe_cfg.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The safety statements of the local subroutines madd and dbl (the frames   *)
(* are those of the correctness statements c448s_madd_goal and               *)
(* c448s_dbl_goal; the accesses: the scratch (stackpointer,512), the NEON    *)
(* buffers (stackpointer + 1184,640), the state st (512 bytes) and, for      *)
(* madd, the 192-byte entry ep, which is only read).                         *)
(* ------------------------------------------------------------------------- *)

let c448s_madd_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer ep pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,8624) (stackpointer,512) /\
     nonoverlapping (word pc,8624) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (word pc,8624) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X1 s = ep /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer ep pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; ep,192; stackpointer,512;
                     word_add stackpointer (word 1184),640]
                    [st,512; stackpointer,512;
                     word_add stackpointer (word 1184),640]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(word_add stackpointer (word 1184),640);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

let c448s_dbl_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,7600) (stackpointer,512) /\
     nonoverlapping (word pc,7600) (word_add stackpointer (word 1184),640) /\
     nonoverlapping (word pc,7600) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; stackpointer,512;
                     word_add stackpointer (word 1184),640]
                    [st,512; stackpointer,512;
                     word_add stackpointer (word 1184),640]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(word_add stackpointer (word 1184),640);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

(* ------------------------------------------------------------------------- *)
(* The main safety proof, shared by the two functions (with the              *)
(* configuration c448s_safe_cfg). The events: the code before the selection  *)
(* (TBL) loop, its 15 iterations, the code between the loops (first          *)
(* accumulator and the 4 additions of round 14), the 14 iterations of the    *)
(* main loop, and the code after it.                                         *)
(* ------------------------------------------------------------------------- *)

type c448s_safe_cfg =
  { c448s_smc : thm;      (* SPECL [`pc:num`; `tables:num`] of the mc *)
    c448s_sexec : thm * thm option array;
    c448s_sbld : thm;     (* the bytes_loaded lemma of the table data *)
    c448s_ssh : int;      (* 0 (ed) or 8 (x): shift of offsets >= 0x160 *)
    c448s_ssubs : int * int * int;   (* offsets of madd, dbl, inverse *)
    c448s_smadd : thm * thm;   (* the piece madd, its safety theorem *)
    c448s_sdbl : thm * thm;    (* the piece dbl, its safety theorem *)
    c448s_srl : int;      (* instructions of the recode: 75 or 77 *)
    c448s_sfl : int };;   (* instructions of the final code: 716 or 584 *)

let c448s_spc k = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k);;

let c448s_so cfg k = if k >= 0x160 then k + cfg.c448s_ssh else k;;

let c448s_spco cfg k = c448s_spc (c448s_so cfg k);;

let C448S_COUNTER_LEMMA = prove
 (`!j. j < 14
       ==> val(word_sub (word 13) (word j):int64) = 13 - j /\
           word_sub (word_sub (word 13) (word j)) (word 1):int64 =
           word_sub (word 13) (word(j + 1))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `j MOD 2 EXP 64 = j /\ 13 MOD 2 EXP 64 = 13`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

(* The PC after the b.ne closing the selection loop (counter in X4). *)

let C448S_LOOP_PC_TAC =
  let tm = `~(val (word_sub (word (15 - i)) (word 1):int64) = 0) <=>
            i + 1 < 15` in
  SUBGOAL_THEN tm SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
    W(fun (asl,w) ->
      let t = lhand(rand(lhand w)) in
      SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    REFL_TAC ORELSE (GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC)];;

(* The counter X4 = word(15 - i) after the subs. *)

let C448S_TBLCOUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

(* The conjuncts of an invariant before the events part. *)

let C448S_INVCONJ_TAC =
  let tac =
    FIRST [REFL_TAC; CONV_TAC WORD_RULE; C448S_TBLCOUNTER_TAC;
           CONV_TAC NUM_REDUCE_CONV] in
  REPEAT(W(fun (asl,w) ->
    if is_conj w && not(is_exists(lhand w))
    then CONJ_TAC THENL [tac; ALL_TAC] else NO_TAC));;

(* The invariants. *)

let c448s_tbl_inv =
 `\i s. read SP s = word_add stackpointer (word 304) /\
        read X1 s = word_add (word tables) (word(2048 * i)) /\
        read X2 s = word_add stackpointer (word(2128 + 32 * i)) /\
        read X3 s = word_add stackpointer (word(2608 + 64 * i)) /\
        read X4 s = word(15 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word 1400))) s =
        res`;;

let c448s_main_inv =
 `\i s. read SP s = word_add stackpointer (word 304) /\
        read X0 s = word_add stackpointer (word 816) /\
        read (memory :> bytes64 (word_add stackpointer (word 1400))) s =
        res /\
        read (memory :> bytes64 (word_add stackpointer (word 1408))) s =
        word_add stackpointer (word(3568 + 960 * i)) /\
        read (memory :> bytes64 (word_add stackpointer (word 1416))) s =
        word_sub (word 13) (word i)`;;

let c448s_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
   APPEND (f_ev_post scalar res tables pc stackpointer)
    (APPEND (ENUMERATEL 14 (f_ev_body scalar res tables pc stackpointer))
     (APPEND (f_ev_mid scalar res tables pc stackpointer)
      (APPEND (ENUMERATEL 15 (f_ev_tbl scalar res tables pc stackpointer))
       (f_ev_pre scalar res tables pc stackpointer))))
   :(uarch_event)list`;;

let c448s_safe_allowed = ref
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_post:int64->int64->num->num->int64->(uarch_event)list`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`;
   `f_ev_mid:int64->int64->num->num->int64->(uarch_event)list`;
   `f_ev_tbl:int64->int64->num->num->int64->num->(uarch_event)list`;
   `f_ev_pre:int64->int64->num->num->int64->(uarch_event)list`];;

(* Simulation of a call through the callee's safety theorem (labelled). With *)
(* a symbolic loop index, the precondition can leave word equations (e.g.    *)
(* for X1 = the entry address) before the events part.                       *)

let C448S_SAFETY_SIM_TAC (mc,execth) off submc insts asmname n =
  REMOVE_THEN asmname (fun safety_th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (mc,execth,off,submc,safety_th)
        (`e:(uarch_event)list` :: insts) n THENL
     [REPEAT(CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC]) THEN
      EXISTS_E2_TAC(ref (!c448s_safe_allowed));
      LABEL_TAC asmname safety_th]);;

let C448S_MADD_SAFETY_TAC cfg =
  let off,_,_ = cfg.c448s_ssubs in
  C448S_SAFETY_SIM_TAC (cfg.c448s_smc,cfg.c448s_sexec) off
   (fst cfg.c448s_smadd)
   [`read X0 s`; `read SP s`; `read X1 s`; c448s_spc off; `read X30 s`]
   "H_MADD";;

let C448S_DBL_SAFETY_TAC cfg =
  let _,off,_ = cfg.c448s_ssubs in
  C448S_SAFETY_SIM_TAC (cfg.c448s_smc,cfg.c448s_sexec) off
   (fst cfg.c448s_sdbl)
   [`read X0 s`; `read SP s`; c448s_spc off; `read X30 s`] "H_DBL";;

let C448S_INV_SAFETY_TAC cfg =
  let _,_,off = cfg.c448s_ssubs in
  C448S_SAFETY_SIM_TAC (cfg.c448s_smc,cfg.c448s_sexec) off
   bignum_inv_p448_mc
   [`read X0 s`; `read X1 s`; c448s_spc off; `read SP s`; `read X30 s`]
   "H_INV";;

(* Before the selection loop: str x0, the recode, the records, the adrp and  *)
(* the loop setup.                                                           *)

let C448S_SAFE_PRE_TAC cfg =
  let ex = cfg.c448s_sexec and k = cfg.c448s_srl + 341 in
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--k) THEN
  ARM_STEPS_TAC ex ((k+1)--(k+2)) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC ex ((k+3)--(k+12)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; SUB_0] THEN
  C448S_INVCONJ_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of the selection loop (562 + 2 instructions). *)

let C448S_SAFE_TBL_TAC cfg =
  let ex = cfg.c448s_sexec in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex (1--564) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [C448S_LOOP_PC_TAC; ALL_TAC] THEN
  C448S_INVCONJ_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Between the loops: the first accumulator and the 4 madds of round 14. *)

let C448S_SAFE_MID_TAC cfg =
  let ex = cfg.c448s_sexec in
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex (1--366) THEN C448S_MADD_SAFETY_TAC cfg 367 THEN
  ARM_STEPS_TAC ex (368--371) THEN C448S_MADD_SAFETY_TAC cfg 372 THEN
  ARM_STEPS_TAC ex (373--376) THEN C448S_MADD_SAFETY_TAC cfg 377 THEN
  ARM_STEPS_TAC ex (378--381) THEN C448S_MADD_SAFETY_TAC cfg 382 THEN
  ARM_STEPS_TAC ex (383--384) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0; WORD_SUB_0] THEN
  C448S_INVCONJ_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of the main loop: dbl and 5 madds. *)

let C448S_SAFE_BODY_TAC cfg =
  let ex = cfg.c448s_sexec in
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex [1] THEN C448S_DBL_SAFETY_TAC cfg 2 THEN
  ARM_STEPS_TAC ex (3--6) THEN C448S_MADD_SAFETY_TAC cfg 7 THEN
  ARM_STEPS_TAC ex (8--11) THEN C448S_MADD_SAFETY_TAC cfg 12 THEN
  ARM_STEPS_TAC ex (13--16) THEN C448S_MADD_SAFETY_TAC cfg 17 THEN
  ARM_STEPS_TAC ex (18--21) THEN C448S_MADD_SAFETY_TAC cfg 22 THEN
  ARM_STEPS_TAC ex (23--26) THEN C448S_MADD_SAFETY_TAC cfg 27 THEN
  MP_TAC(SPEC `i:num` C448S_COUNTER_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ARM_STEPS_TAC ex (28--31) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= 13 - i <=> i + 1 < 14`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  C448S_INVCONJ_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* After the main loop: tozinv, the inverse and the final code. *)

let C448S_SAFE_POST_TAC cfg =
  let ex = cfg.c448s_sexec and fl = cfg.c448s_sfl in
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex (1--47) THEN C448S_INV_SAFETY_TAC cfg 48 THEN
  ARM_STEPS_TAC ex (49--(49+fl)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The setup and the two loops. *)

let C448S_SAFE_SETUP_TAC cfg =
  ASSUME_CALLEE_SAFETY_TAILED_TAC (snd cfg.c448s_smadd) "H_MADD" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC (snd cfg.c448s_sdbl) "H_DBL" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC BIGNUM_INV_P448_SUBROUTINE_SAFE "H_INV" THEN
  CONCRETIZE_F_EVENTS_TAC c448s_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ALL; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.c448s_sbld] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `14` (c448s_spco cfg 0x15a0)
    (c448s_spco cfg 0x1604) c448s_main_inv THEN
  REPEAT CONJ_TAC;;

let C448S_SAFE_INIT_TAC cfg =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `15` (c448s_spco cfg 0x6e0)
    (c448s_spco cfg 0xfb0) c448s_tbl_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; C448S_SAFE_PRE_TAC cfg; C448S_SAFE_TBL_TAC cfg;
    C448S_SAFE_MID_TAC cfg];;

let C448S_SAFE_TAC cfg =
  C448S_SAFE_SETUP_TAC cfg THENL
   [ARITH_TAC; C448S_SAFE_INIT_TAC cfg; C448S_SAFE_BODY_TAC cfg;
    C448S_SAFE_POST_TAC cfg];;
