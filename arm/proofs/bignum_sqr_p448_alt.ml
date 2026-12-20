(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Squaring modulo p_448.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_sqr_p448_alt.o";;
 ****)

let bignum_sqr_p448_alt_mc = define_assert_from_elf "bignum_sqr_p448_alt_mc" "arm/curve448/bignum_sqr_p448_alt.o"
[
  0xa9bd53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &48))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401821;       (* arm_LDR X1 X1 (Immediate_Offset (word 48)) *)
  0x9b037c89;       (* arm_MUL X9 X4 X3 *)
  0x9bc37c8a;       (* arm_UMULH X10 X4 X3 *)
  0x9b037cab;       (* arm_MUL X11 X5 X3 *)
  0xab0a016a;       (* arm_ADDS X10 X11 X10 *)
  0x9bc37cab;       (* arm_UMULH X11 X5 X3 *)
  0x9b037ccc;       (* arm_MUL X12 X6 X3 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x9bc37ccc;       (* arm_UMULH X12 X6 X3 *)
  0x9b037ced;       (* arm_MUL X13 X7 X3 *)
  0xba0c01ac;       (* arm_ADCS X12 X13 X12 *)
  0x9bc37ced;       (* arm_UMULH X13 X7 X3 *)
  0x9b037d0e;       (* arm_MUL X14 X8 X3 *)
  0xba0d01cd;       (* arm_ADCS X13 X14 X13 *)
  0x9bc37d0e;       (* arm_UMULH X14 X8 X3 *)
  0x9b037c2f;       (* arm_MUL X15 X1 X3 *)
  0xba0e01ee;       (* arm_ADCS X14 X15 X14 *)
  0x9bc37c2f;       (* arm_UMULH X15 X1 X3 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0x9b057c90;       (* arm_MUL X16 X4 X5 *)
  0x9b067c91;       (* arm_MUL X17 X4 X6 *)
  0x9b077c93;       (* arm_MUL X19 X4 X7 *)
  0x9b087c94;       (* arm_MUL X20 X4 X8 *)
  0x9b017c95;       (* arm_MUL X21 X4 X1 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0xba11018c;       (* arm_ADCS X12 X12 X17 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba1401ce;       (* arm_ADCS X14 X14 X20 *)
  0xba1501ef;       (* arm_ADCS X15 X15 X21 *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x9bc57c91;       (* arm_UMULH X17 X4 X5 *)
  0xab11018c;       (* arm_ADDS X12 X12 X17 *)
  0x9bc67c91;       (* arm_UMULH X17 X4 X6 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0x9bc77c91;       (* arm_UMULH X17 X4 X7 *)
  0xba1101ce;       (* arm_ADCS X14 X14 X17 *)
  0x9bc87c91;       (* arm_UMULH X17 X4 X8 *)
  0xba1101ef;       (* arm_ADCS X15 X15 X17 *)
  0x9bc17c91;       (* arm_UMULH X17 X4 X1 *)
  0x9a110210;       (* arm_ADC X16 X16 X17 *)
  0x9b067cb1;       (* arm_MUL X17 X5 X6 *)
  0x9b077cb3;       (* arm_MUL X19 X5 X7 *)
  0x9b087cb4;       (* arm_MUL X20 X5 X8 *)
  0x9b017cb5;       (* arm_MUL X21 X5 X1 *)
  0xab1101ad;       (* arm_ADDS X13 X13 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0xba150210;       (* arm_ADCS X16 X16 X21 *)
  0x9a1f03f1;       (* arm_ADC X17 XZR XZR *)
  0x9bc67cb3;       (* arm_UMULH X19 X5 X6 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x9bc77cb3;       (* arm_UMULH X19 X5 X7 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9bc87cb3;       (* arm_UMULH X19 X5 X8 *)
  0xba130210;       (* arm_ADCS X16 X16 X19 *)
  0x9bc17cb3;       (* arm_UMULH X19 X5 X1 *)
  0x9a130231;       (* arm_ADC X17 X17 X19 *)
  0x9b077cd3;       (* arm_MUL X19 X6 X7 *)
  0x9b087cd4;       (* arm_MUL X20 X6 X8 *)
  0x9b017cd5;       (* arm_MUL X21 X6 X1 *)
  0xab1301ef;       (* arm_ADDS X15 X15 X19 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0xba150231;       (* arm_ADCS X17 X17 X21 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bc77cd4;       (* arm_UMULH X20 X6 X7 *)
  0xab140210;       (* arm_ADDS X16 X16 X20 *)
  0x9bc87cd4;       (* arm_UMULH X20 X6 X8 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9bc17cd4;       (* arm_UMULH X20 X6 X1 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0x9b087cf4;       (* arm_MUL X20 X7 X8 *)
  0x9b017cf5;       (* arm_MUL X21 X7 X1 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bc87cf5;       (* arm_UMULH X21 X7 X8 *)
  0xab150273;       (* arm_ADDS X19 X19 X21 *)
  0x9bc17cf5;       (* arm_UMULH X21 X7 X1 *)
  0x9a150294;       (* arm_ADC X20 X20 X21 *)
  0x9b017d15;       (* arm_MUL X21 X8 X1 *)
  0xab150294;       (* arm_ADDS X20 X20 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bc17d16;       (* arm_UMULH X22 X8 X1 *)
  0x8b1602b5;       (* arm_ADD X21 X21 X22 *)
  0x9b037c76;       (* arm_MUL X22 X3 X3 *)
  0x9bc37c63;       (* arm_UMULH X3 X3 X3 *)
  0xd37ff937;       (* arm_LSL X23 X9 1 *)
  0xab170063;       (* arm_ADDS X3 X3 X23 *)
  0x9b047c97;       (* arm_MUL X23 X4 X4 *)
  0x93c9fd49;       (* arm_EXTR X9 X10 X9 63 *)
  0xba0902e9;       (* arm_ADCS X9 X23 X9 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0x93cafd6a;       (* arm_EXTR X10 X11 X10 63 *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0x9b057caa;       (* arm_MUL X10 X5 X5 *)
  0x93cbfd8b;       (* arm_EXTR X11 X12 X11 63 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0x93ccfdab;       (* arm_EXTR X11 X13 X12 63 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0x9b067ccb;       (* arm_MUL X11 X6 X6 *)
  0x93cdfdcc;       (* arm_EXTR X12 X14 X13 63 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0x93cefdec;       (* arm_EXTR X12 X15 X14 63 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0x9b077cec;       (* arm_MUL X12 X7 X7 *)
  0x93cffe0d;       (* arm_EXTR X13 X16 X15 63 *)
  0xba0d018c;       (* arm_ADCS X12 X12 X13 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x93d0fe2d;       (* arm_EXTR X13 X17 X16 63 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x9b087d0d;       (* arm_MUL X13 X8 X8 *)
  0x93d1fe6e;       (* arm_EXTR X14 X19 X17 63 *)
  0xba0e01ad;       (* arm_ADCS X13 X13 X14 *)
  0x9bc87d08;       (* arm_UMULH X8 X8 X8 *)
  0x93d3fe8e;       (* arm_EXTR X14 X20 X19 63 *)
  0xba0e0108;       (* arm_ADCS X8 X8 X14 *)
  0x9b017c2e;       (* arm_MUL X14 X1 X1 *)
  0x93d4feaf;       (* arm_EXTR X15 X21 X20 63 *)
  0xba0f01ce;       (* arm_ADCS X14 X14 X15 *)
  0x9bc17c21;       (* arm_UMULH X1 X1 X1 *)
  0xd37ffeaf;       (* arm_LSR X15 X21 63 *)
  0x9a0f0021;       (* arm_ADC X1 X1 X15 *)
  0x93cd810f;       (* arm_EXTR X15 X8 X13 32 *)
  0x93c881d0;       (* arm_EXTR X16 X14 X8 32 *)
  0x93ce8031;       (* arm_EXTR X17 X1 X14 32 *)
  0x93c180d3;       (* arm_EXTR X19 X6 X1 32 *)
  0x93c68194;       (* arm_EXTR X20 X12 X6 32 *)
  0x93cc80f5;       (* arm_EXTR X21 X7 X12 32 *)
  0x93c781b7;       (* arm_EXTR X23 X13 X7 32 *)
  0x92607db8;       (* arm_AND X24 X13 (rvalue (word 18446744069414584320)) *)
  0xab0602c6;       (* arm_ADDS X6 X22 X6 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0xba070127;       (* arm_ADCS X7 X9 X7 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba080149;       (* arm_ADCS X9 X10 X8 *)
  0xba0e00a5;       (* arm_ADCS X5 X5 X14 *)
  0xba01016a;       (* arm_ADCS X10 X11 X1 *)
  0x9a1f03eb;       (* arm_ADC X11 XZR XZR *)
  0xab0f00c6;       (* arm_ADDS X6 X6 X15 *)
  0xba100063;       (* arm_ADCS X3 X3 X16 *)
  0xba1100e7;       (* arm_ADCS X7 X7 X17 *)
  0xba130084;       (* arm_ADCS X4 X4 X19 *)
  0xba140129;       (* arm_ADCS X9 X9 X20 *)
  0xba1500a5;       (* arm_ADCS X5 X5 X21 *)
  0xba17014a;       (* arm_ADCS X10 X10 X23 *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xab180084;       (* arm_ADDS X4 X4 X24 *)
  0xba080128;       (* arm_ADCS X8 X9 X8 *)
  0xba0e00a5;       (* arm_ADCS X5 X5 X14 *)
  0xba010141;       (* arm_ADCS X1 X10 X1 *)
  0x9a1f0169;       (* arm_ADC X9 X11 XZR *)
  0x91000529;       (* arm_ADD X9 X9 (rvalue (word 1)) *)
  0xd3607d2a;       (* arm_LSL X10 X9 32 *)
  0xab0900c6;       (* arm_ADDS X6 X6 X9 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e9;       (* arm_CSETM X9 Condition_CC *)
  0x9260012a;       (* arm_AND X10 X9 (rvalue (word 4294967296)) *)
  0x92400129;       (* arm_AND X9 X9 (rvalue (word 1)) *)
  0xeb0900c6;       (* arm_SUBS X6 X6 X9 *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xfa0a0084;       (* arm_SBCS X4 X4 X10 *)
  0xfa1f0108;       (* arm_SBCS X8 X8 XZR *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xda1f0021;       (* arm_SBC X1 X1 XZR *)
  0xa9000c06;       (* arm_STP X6 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011007;       (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021408;       (* arm_STP X8 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001801;       (* arm_STR X1 X0 (Immediate_Offset (word 48)) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c353f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&48))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_SQR_P448_ALT_EXEC = ARM_MK_EXEC_RULE bignum_sqr_p448_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

(* ------------------------------------------------------------------------- *)
(* Some lemmas for the reduction modulo p_448.                               *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_AND_HIMASK_32 = prove
 (`!x:int64. val(word_and x (word 18446744069414584320)) =
             2 EXP 32 * val x DIV 2 EXP 32`,
  GEN_TAC THEN
  SUBGOAL_THEN `word_and (x:int64) (word 18446744069414584320) =
                word_shl (word_ushr x 32) 32`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(SPEC `x:int64` VAL_BOUND_64) THEN
  ARITH_TAC);;

(*** With theta = 2^224, 2^448 == theta + 1 (mod p_448), so writing the
 *** high half H = C + theta * D we have 2^448 * H == H + theta * D + rot(H)
 *** where rot(H) = D + theta * C is formed by the word_subword terms.
 ***)

let P448_FOLD_LEMMA = prove
 (`!h0 h1 h2 h3 h4 h5 h6:int64 l.
     (2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] + l) MOD p_448 =
     (l + bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
      2 EXP 192 * val(word_and h3 (word 18446744069414584320)) +
      2 EXP 256 * bignum_of_wordlist[h4;h5;h6] +
      bignum_of_wordlist
       [word_subword (word_join h4 h3:int128) (32,64);
        word_subword (word_join h5 h4:int128) (32,64);
        word_subword (word_join h6 h5:int128) (32,64);
        word_subword (word_join h0 h6:int128) (32,64);
        word_subword (word_join h1 h0:int128) (32,64);
        word_subword (word_join h2 h1:int128) (32,64);
        word_subword (word_join h3 h2:int128) (32,64)]) MOD p_448`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[bignum_of_wordlist; VAL_WORD_SUBWORD_JOIN_64;
           VAL_WORD_AND_HIMASK_32; ARITH] THEN
  MATCH_MP_TAC(MESON[MOD_MULT_ADD]
   `!q. a = q * p + b ==> a MOD p = b MOD p`) THEN
  EXISTS_TAC
   `(val(h0:int64) + 2 EXP 64 * val(h1:int64) + 2 EXP 128 * val(h2:int64) +
     2 EXP 192 * val(h3:int64) MOD 2 EXP 32) +
    (2 EXP 224 + 1) *
    (val h3 DIV 2 EXP 32 + 2 EXP 32 * val(h4:int64) +
     2 EXP 96 * val(h5:int64) + 2 EXP 160 * val(h6:int64))` THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t; `2 EXP 32`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(h0:int64)`; `val(h1:int64)`; `val(h2:int64)`; `val(h3:int64)`;
    `val(h4:int64)`; `val(h5:int64)`; `val(h6:int64)`] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES] THEN
  REAL_ARITH_TAC);;

(*** The final correction: with S = 2^448 * c + t and c <= 3, if adding
 *** (c + 1) * (theta + 1) to t carries out of 448 bits (b), then S MOD p_448
 *** is S - (c + 1) * p_448, otherwise it is S - c * p_448.
 ***)

let P448_FINAL_LEMMA = prove
 (`!c t b.
        c <= 3 /\ t < 2 EXP 448 /\
        (b <=> 2 EXP 448 <= t + (c + 1) * (2 EXP 224 + 1))
        ==> &((2 EXP 448 * c + t) MOD p_448):real =
            &(2 EXP 448 * c + t) - (&c + &(bitval b)) * &p_448`,
  let lemma = prove
   (`!x q p. q * p <= x /\ x < (q + 1) * p ==> x MOD p + q * p = x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x MOD p = x - q * p` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `x:real = y - z <=> x + z = y`] THEN
  REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN MATCH_MP_TAC lemma THEN
  ASM_CASES_TAC `2 EXP 448 <= t + (c + 1) * (2 EXP 224 + 1)` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  POP_ASSUM MP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[p_448] THEN ARITH_TAC);;

let P448_SMALL_LEMMA = prove
 (`!c. c <= 3
       ==> (c + 1) MOD 2 EXP 64 = c + 1 /\
           (2 EXP 32 * (c + 1)) MOD 2 EXP 64 = 2 EXP 32 * (c + 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The common reduction part of bignum_[mul,sqr]_p448_alt. It starts with    *)
(* the high half of the product in h0,...,h6 and its low half in l0,...,l6   *)
(* after k steps, and the goal of reaching the end with z =                  *)
(* (2^448 * bignum_of_wordlist[h0;...;h6] + bignum_of_wordlist[l0;...;l6])   *)
(* MOD p_448. The code sequence is the same in both functions, only the      *)
(* registers differ: the rotation and mask (k+1..k+8), the three chains      *)
(* adding l, h, rot(h) and theta * d (k+9..k+29), forming the summands of    *)
(* (c + 1) * (theta + 1) (k+30..k+31), adding them (k+32..k+38), the mask    *)
(* (k+39..k+41), the masked subtraction (k+42..k+48) and the stores.         *)
(* ------------------------------------------------------------------------- *)

let P448_REDUCE_TAC execth k =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i) in
  let slow = "bignum_of_wordlist[" ^
             String.concat ";"
              (map (fun i -> "(" ^ sn i ^ ":int64)")
                   [17;18;19;25;26;27;28]) ^
             "]"
  and c = "(" ^ sn 29 ^ ":int64)"
  and cf = cn 38 in
  let tm s = parse_term s in
  let eqtm = tm("2 EXP 448 * val(" ^ c ^ ") + " ^ slow ^ " =\n\
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] +\n\
    bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +\n\
    2 EXP 192 * val(word_and (h3:int64) (word 18446744069414584320)) +\n\
    2 EXP 256 * bignum_of_wordlist[h4;h5;h6] +\n\
    bignum_of_wordlist\n\
     [word_subword (word_join h4 h3:int128) (32,64);\n\
      word_subword (word_join h5 h4:int128) (32,64);\n\
      word_subword (word_join h6 h5:int128) (32,64);\n\
      word_subword (word_join h0 h6:int128) (32,64);\n\
      word_subword (word_join h1 h0:int128) (32,64);\n\
      word_subword (word_join h2 h1:int128) (32,64);\n\
      word_subword (word_join h3 h2:int128) (32,64)]")
  and bndtm = tm("val(" ^ c ^ ") <= 3")
  and wtm1 = tm("&(val(word_add " ^ c ^ " (word 1):int64)):real =\n\
                 &(val(" ^ c ^ ")) + &1 /\\\n\
                 &(val(word_shl (word_add " ^ c ^ " (word 1)) 32:int64)):real =\n\
                 &2 pow 32 * (&(val(" ^ c ^ ")) + &1)")
  and wtm2 = tm("&(val(word_and (word_neg (word (bitval (~" ^ cf ^ "))))\n\
                                (word 1):int64)):real =\n\
                 &1 - &(bitval " ^ cf ^ ") /\\\n\
                 &(val(word_and (word_neg (word (bitval (~" ^ cf ^ "))))\n\
                                (word 4294967296):int64)):real =\n\
                 &2 pow 32 * (&1 - &(bitval " ^ cf ^ "))")
  and cftm = tm(cf ^ " <=> 2 EXP 448 <= " ^ slow ^ " +\n\
                 (val(" ^ c ^ ") + 1) * (2 EXP 224 + 1)")
  and fintm = tm("&(2 EXP 448 * val(" ^ c ^ ") + " ^ slow ^ ") -\n\
                  (&(val(" ^ c ^ ")) + &(bitval " ^ cf ^ ")) * &p_448:real")
  and cfvar = tm(cf ^ ":bool") in

  (*** The fold, giving 2^448 * c + t ***)

  ARM_ACCSTEPS_TAC execth ((k+9)--(k+29)) ((k+1)--(k+29)) THEN
  SUBGOAL_THEN eqtm MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  DISCH_THEN(fun eth ->
    SUBGOAL_THEN bndtm ASSUME_TAC THENL
     [MP_TAC(MATCH_MP (ARITH_RULE
       `2 EXP 448 * c + t = r ==> r < 2 EXP 448 * 4 ==> c <= 3`) eth) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[P448_FOLD_LEMMA; SYM eth]) THEN

  (*** The final correction, with the mask from csetm in bitval form ***)

  ARM_STEPS_TAC execth ((k+30)--(k+31)) THEN
  ARM_ACCSTEPS_TAC execth ((k+32)--(k+38)) ((k+32)--(k+38)) THEN
  ARM_STEPS_TAC execth [k+39] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  ARM_STEPS_TAC execth ((k+40)--(k+41)) THEN
  ARM_ACCSTEPS_TAC execth ((k+42)--(k+48)) ((k+42)--(k+48)) THEN
  ARM_STEPS_TAC execth ((k+49)--(k+52)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int (k+52)) THEN

  (*** The values of the summands in the two correction chains ***)

  SUBGOAL_THEN wtm1
   (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP P448_SMALL_LEMMA o
                check (fun th -> concl th = bndtm)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN wtm2
   (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [BOOL_CASES_TAC cfvar THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN

  (*** The carry out of the first chain decides the correction ***)

  SUBGOAL_THEN cftm ASSUME_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The result is S - (c + carry) * p_448 = S MOD p_448 ***)

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC [`448`; fintm] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    BOUNDER_TAC[];
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    MATCH_MP_TAC P448_FINAL_LEMMA THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    BOUNDER_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the doubling of the cross products in the squaring, which is   *)
(* done with lsl, extr and lsr: with b = bit 63 of a word, each part of 2 *  *)
(* (cross products) is 2 * a word minus 2^64 * its b, plus b of the word     *)
(* below, and these b terms cancel in the sum.                               *)
(* ------------------------------------------------------------------------- *)

let P448_EXTR63_LEMMA = prove
 (`!h l:int64.
      &(val(word_subword ((word_join:int64->int64->int128) h l) (63,64)
            :int64)):real =
      &2 * &(val h) - &2 pow 64 * &(val h DIV 2 EXP 63) +
      &(val l DIV 2 EXP 63)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; ARITH_RULE `63 <= 64`] THEN
  MP_TAC(SPECL [`val(h:int64)`; `2 EXP 63`] (CONJUNCT1 DIVISION_SIMP)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let P448_SHL1_LEMMA = prove
 (`!x:int64.
      &(val(word_shl x 1)):real =
      &2 * &(val x) - &2 pow 64 * &(val x DIV 2 EXP 63)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 1 * 2 EXP 63`; MOD_MULT2] THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 63`] (CONJUNCT1 DIVISION_SIMP)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_SQR_P448_ALT_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x2e8) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p448_alt_mc /\
                  read PC s = word(pc + 0xc) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x2d8) /\
                  bignum_from_memory (z,7) s = (n EXP 2) MOD p_448)
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize and simulate the initial squaring, not accumulating ***)
  (*** the lsl, extr and lsr steps that double the cross products  ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN
  ARM_ACCSTEPS_TAC BIGNUM_SQR_P448_ALT_EXEC
   (subtract (1--127) [90;93;96;99;102;105;108;111;114;117;120;123;126])
   (1--127) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  (*** Systematic names for the high and low halves of the square ***)

  REABBREV_TAC `h0 = read X6 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read X12 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read X7 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read X13 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read X8 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read X14 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read X1 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read X22 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l1 = read X3 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l2 = read X9 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l3 = read X4 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l4 = read X10 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l5 = read X5 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l6 = read X11 s127` THEN POP_ASSUM SUBST_ALL_TAC THEN

  (*** Show that the core squaring operation is correct ***)

  RULE_ASSUM_TAC(REWRITE_RULE[P448_EXTR63_LEMMA; P448_SHL1_LEMMA;
                              VAL_WORD_USHR]) THEN
  SUBGOAL_THEN
   `2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] = n EXP 2`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`896`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction and final correction ***)

  P448_REDUCE_TAC BIGNUM_SQR_P448_ALT_EXEC 127);;

let BIGNUM_SQR_P448_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x2e8) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 48),48))
          [(word pc,0x2e8); (x,8 * 7); (z,8 * 7)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p448_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = (n EXP 2) MOD p_448)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P448_ALT_EXEC BIGNUM_SQR_P448_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 48);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_sqr_p448_alt" subroutine_signatures)
    BIGNUM_SQR_P448_ALT_CORRECT
    BIGNUM_SQR_P448_ALT_EXEC;;

let BIGNUM_SQR_P448_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,744) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p448_alt_mc /\
                    read PC s = word (pc + 12) /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 728) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE [memory :> bytes (z,8 * 7)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_SQR_P448_ALT_EXEC);;

let BIGNUM_SQR_P448_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,744) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 48),48))
           [word pc,744; x,8 * 7; z,8 * 7]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p448_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x z pc (word_sub stackpointer (word 48))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; z,56; word_sub stackpointer (word 48),48]
                         [z,56; word_sub stackpointer (word 48),48]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P448_ALT_EXEC BIGNUM_SQR_P448_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24]` 48 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
