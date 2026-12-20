(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_448.                                              *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_mul_p448_alt.o";;
 ****)

let bignum_mul_p448_alt_mc = define_assert_from_elf "bignum_mul_p448_alt_mc" "arm/curve448/bignum_mul_p448_alt.o"
[
  0xa9bd53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &48))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401821;       (* arm_LDR X1 X1 (Immediate_Offset (word 48)) *)
  0xf9400049;       (* arm_LDR X9 X2 (Immediate_Offset (word 0)) *)
  0x9b097c6a;       (* arm_MUL X10 X3 X9 *)
  0x9bc97c6b;       (* arm_UMULH X11 X3 X9 *)
  0x9b097c8c;       (* arm_MUL X12 X4 X9 *)
  0xab0b018b;       (* arm_ADDS X11 X12 X11 *)
  0x9bc97c8c;       (* arm_UMULH X12 X4 X9 *)
  0x9b097cad;       (* arm_MUL X13 X5 X9 *)
  0xba0c01ac;       (* arm_ADCS X12 X13 X12 *)
  0x9bc97cad;       (* arm_UMULH X13 X5 X9 *)
  0x9b097cce;       (* arm_MUL X14 X6 X9 *)
  0xba0d01cd;       (* arm_ADCS X13 X14 X13 *)
  0x9bc97cce;       (* arm_UMULH X14 X6 X9 *)
  0x9b097cef;       (* arm_MUL X15 X7 X9 *)
  0xba0e01ee;       (* arm_ADCS X14 X15 X14 *)
  0x9bc97cef;       (* arm_UMULH X15 X7 X9 *)
  0x9b097d10;       (* arm_MUL X16 X8 X9 *)
  0xba0f020f;       (* arm_ADCS X15 X16 X15 *)
  0x9bc97d10;       (* arm_UMULH X16 X8 X9 *)
  0x9b097c31;       (* arm_MUL X17 X1 X9 *)
  0xba100230;       (* arm_ADCS X16 X17 X16 *)
  0x9bc97c29;       (* arm_UMULH X9 X1 X9 *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0xf9400451;       (* arm_LDR X17 X2 (Immediate_Offset (word 8)) *)
  0x9b117c73;       (* arm_MUL X19 X3 X17 *)
  0xab13016b;       (* arm_ADDS X11 X11 X19 *)
  0x9b117c93;       (* arm_MUL X19 X4 X17 *)
  0xba13018c;       (* arm_ADCS X12 X12 X19 *)
  0x9b117cb3;       (* arm_MUL X19 X5 X17 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0x9b117cd3;       (* arm_MUL X19 X6 X17 *)
  0xba1301ce;       (* arm_ADCS X14 X14 X19 *)
  0x9b117cf3;       (* arm_MUL X19 X7 X17 *)
  0xba1301ef;       (* arm_ADCS X15 X15 X19 *)
  0x9b117d13;       (* arm_MUL X19 X8 X17 *)
  0xba130210;       (* arm_ADCS X16 X16 X19 *)
  0x9b117c33;       (* arm_MUL X19 X1 X17 *)
  0xba130129;       (* arm_ADCS X9 X9 X19 *)
  0x9a1f03f3;       (* arm_ADC X19 XZR XZR *)
  0x9bd17c74;       (* arm_UMULH X20 X3 X17 *)
  0xab14018c;       (* arm_ADDS X12 X12 X20 *)
  0x9bd17c94;       (* arm_UMULH X20 X4 X17 *)
  0xba1401ad;       (* arm_ADCS X13 X13 X20 *)
  0x9bd17cb4;       (* arm_UMULH X20 X5 X17 *)
  0xba1401ce;       (* arm_ADCS X14 X14 X20 *)
  0x9bd17cd4;       (* arm_UMULH X20 X6 X17 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9bd17cf4;       (* arm_UMULH X20 X7 X17 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9bd17d14;       (* arm_UMULH X20 X8 X17 *)
  0xba140129;       (* arm_ADCS X9 X9 X20 *)
  0x9bd17c31;       (* arm_UMULH X17 X1 X17 *)
  0x9a110271;       (* arm_ADC X17 X19 X17 *)
  0xf9400853;       (* arm_LDR X19 X2 (Immediate_Offset (word 16)) *)
  0x9b137c74;       (* arm_MUL X20 X3 X19 *)
  0xab14018c;       (* arm_ADDS X12 X12 X20 *)
  0x9b137c94;       (* arm_MUL X20 X4 X19 *)
  0xba1401ad;       (* arm_ADCS X13 X13 X20 *)
  0x9b137cb4;       (* arm_MUL X20 X5 X19 *)
  0xba1401ce;       (* arm_ADCS X14 X14 X20 *)
  0x9b137cd4;       (* arm_MUL X20 X6 X19 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9b137cf4;       (* arm_MUL X20 X7 X19 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9b137d14;       (* arm_MUL X20 X8 X19 *)
  0xba140129;       (* arm_ADCS X9 X9 X20 *)
  0x9b137c34;       (* arm_MUL X20 X1 X19 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9a1f03f4;       (* arm_ADC X20 XZR XZR *)
  0x9bd37c75;       (* arm_UMULH X21 X3 X19 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0x9bd37c95;       (* arm_UMULH X21 X4 X19 *)
  0xba1501ce;       (* arm_ADCS X14 X14 X21 *)
  0x9bd37cb5;       (* arm_UMULH X21 X5 X19 *)
  0xba1501ef;       (* arm_ADCS X15 X15 X21 *)
  0x9bd37cd5;       (* arm_UMULH X21 X6 X19 *)
  0xba150210;       (* arm_ADCS X16 X16 X21 *)
  0x9bd37cf5;       (* arm_UMULH X21 X7 X19 *)
  0xba150129;       (* arm_ADCS X9 X9 X21 *)
  0x9bd37d15;       (* arm_UMULH X21 X8 X19 *)
  0xba150231;       (* arm_ADCS X17 X17 X21 *)
  0x9bd37c33;       (* arm_UMULH X19 X1 X19 *)
  0x9a130293;       (* arm_ADC X19 X20 X19 *)
  0xf9400c54;       (* arm_LDR X20 X2 (Immediate_Offset (word 24)) *)
  0x9b147c75;       (* arm_MUL X21 X3 X20 *)
  0xab1501ad;       (* arm_ADDS X13 X13 X21 *)
  0x9b147c95;       (* arm_MUL X21 X4 X20 *)
  0xba1501ce;       (* arm_ADCS X14 X14 X21 *)
  0x9b147cb5;       (* arm_MUL X21 X5 X20 *)
  0xba1501ef;       (* arm_ADCS X15 X15 X21 *)
  0x9b147cd5;       (* arm_MUL X21 X6 X20 *)
  0xba150210;       (* arm_ADCS X16 X16 X21 *)
  0x9b147cf5;       (* arm_MUL X21 X7 X20 *)
  0xba150129;       (* arm_ADCS X9 X9 X21 *)
  0x9b147d15;       (* arm_MUL X21 X8 X20 *)
  0xba150231;       (* arm_ADCS X17 X17 X21 *)
  0x9b147c35;       (* arm_MUL X21 X1 X20 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0x9bd47c76;       (* arm_UMULH X22 X3 X20 *)
  0xab1601ce;       (* arm_ADDS X14 X14 X22 *)
  0x9bd47c96;       (* arm_UMULH X22 X4 X20 *)
  0xba1601ef;       (* arm_ADCS X15 X15 X22 *)
  0x9bd47cb6;       (* arm_UMULH X22 X5 X20 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0x9bd47cd6;       (* arm_UMULH X22 X6 X20 *)
  0xba160129;       (* arm_ADCS X9 X9 X22 *)
  0x9bd47cf6;       (* arm_UMULH X22 X7 X20 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9bd47d16;       (* arm_UMULH X22 X8 X20 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9bd47c34;       (* arm_UMULH X20 X1 X20 *)
  0x9a1402b4;       (* arm_ADC X20 X21 X20 *)
  0xf9401055;       (* arm_LDR X21 X2 (Immediate_Offset (word 32)) *)
  0x9b157c76;       (* arm_MUL X22 X3 X21 *)
  0xab1601ce;       (* arm_ADDS X14 X14 X22 *)
  0x9b157c96;       (* arm_MUL X22 X4 X21 *)
  0xba1601ef;       (* arm_ADCS X15 X15 X22 *)
  0x9b157cb6;       (* arm_MUL X22 X5 X21 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0x9b157cd6;       (* arm_MUL X22 X6 X21 *)
  0xba160129;       (* arm_ADCS X9 X9 X22 *)
  0x9b157cf6;       (* arm_MUL X22 X7 X21 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x9b157d16;       (* arm_MUL X22 X8 X21 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0x9b157c36;       (* arm_MUL X22 X1 X21 *)
  0xba160294;       (* arm_ADCS X20 X20 X22 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0x9bd57c77;       (* arm_UMULH X23 X3 X21 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9bd57c97;       (* arm_UMULH X23 X4 X21 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9bd57cb7;       (* arm_UMULH X23 X5 X21 *)
  0xba170129;       (* arm_ADCS X9 X9 X23 *)
  0x9bd57cd7;       (* arm_UMULH X23 X6 X21 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9bd57cf7;       (* arm_UMULH X23 X7 X21 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9bd57d17;       (* arm_UMULH X23 X8 X21 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9bd57c35;       (* arm_UMULH X21 X1 X21 *)
  0x9a1502d5;       (* arm_ADC X21 X22 X21 *)
  0xf9401456;       (* arm_LDR X22 X2 (Immediate_Offset (word 40)) *)
  0x9b167c77;       (* arm_MUL X23 X3 X22 *)
  0xab1701ef;       (* arm_ADDS X15 X15 X23 *)
  0x9b167c97;       (* arm_MUL X23 X4 X22 *)
  0xba170210;       (* arm_ADCS X16 X16 X23 *)
  0x9b167cb7;       (* arm_MUL X23 X5 X22 *)
  0xba170129;       (* arm_ADCS X9 X9 X23 *)
  0x9b167cd7;       (* arm_MUL X23 X6 X22 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b167cf7;       (* arm_MUL X23 X7 X22 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b167d17;       (* arm_MUL X23 X8 X22 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b167c37;       (* arm_MUL X23 X1 X22 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bd67c78;       (* arm_UMULH X24 X3 X22 *)
  0xab180210;       (* arm_ADDS X16 X16 X24 *)
  0x9bd67c98;       (* arm_UMULH X24 X4 X22 *)
  0xba180129;       (* arm_ADCS X9 X9 X24 *)
  0x9bd67cb8;       (* arm_UMULH X24 X5 X22 *)
  0xba180231;       (* arm_ADCS X17 X17 X24 *)
  0x9bd67cd8;       (* arm_UMULH X24 X6 X22 *)
  0xba180273;       (* arm_ADCS X19 X19 X24 *)
  0x9bd67cf8;       (* arm_UMULH X24 X7 X22 *)
  0xba180294;       (* arm_ADCS X20 X20 X24 *)
  0x9bd67d18;       (* arm_UMULH X24 X8 X22 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0x9bd67c36;       (* arm_UMULH X22 X1 X22 *)
  0x9a1602f6;       (* arm_ADC X22 X23 X22 *)
  0xf9401842;       (* arm_LDR X2 X2 (Immediate_Offset (word 48)) *)
  0x9b027c77;       (* arm_MUL X23 X3 X2 *)
  0xab170210;       (* arm_ADDS X16 X16 X23 *)
  0x9b027c97;       (* arm_MUL X23 X4 X2 *)
  0xba170129;       (* arm_ADCS X9 X9 X23 *)
  0x9b027cb7;       (* arm_MUL X23 X5 X2 *)
  0xba170231;       (* arm_ADCS X17 X17 X23 *)
  0x9b027cd7;       (* arm_MUL X23 X6 X2 *)
  0xba170273;       (* arm_ADCS X19 X19 X23 *)
  0x9b027cf7;       (* arm_MUL X23 X7 X2 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0x9b027d17;       (* arm_MUL X23 X8 X2 *)
  0xba1702b5;       (* arm_ADCS X21 X21 X23 *)
  0x9b027c37;       (* arm_MUL X23 X1 X2 *)
  0xba1702d6;       (* arm_ADCS X22 X22 X23 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xba040224;       (* arm_ADCS X4 X17 X4 *)
  0x9bc27ca5;       (* arm_UMULH X5 X5 X2 *)
  0xba050265;       (* arm_ADCS X5 X19 X5 *)
  0x9bc27cc6;       (* arm_UMULH X6 X6 X2 *)
  0xba060286;       (* arm_ADCS X6 X20 X6 *)
  0x9bc27ce7;       (* arm_UMULH X7 X7 X2 *)
  0xba0702a7;       (* arm_ADCS X7 X21 X7 *)
  0x9bc27d08;       (* arm_UMULH X8 X8 X2 *)
  0xba0802c8;       (* arm_ADCS X8 X22 X8 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0x9a0102e1;       (* arm_ADC X1 X23 X1 *)
  0x93c680e2;       (* arm_EXTR X2 X7 X6 32 *)
  0x93c78109;       (* arm_EXTR X9 X8 X7 32 *)
  0x93c88031;       (* arm_EXTR X17 X1 X8 32 *)
  0x93c18073;       (* arm_EXTR X19 X3 X1 32 *)
  0x93c38094;       (* arm_EXTR X20 X4 X3 32 *)
  0x93c480b5;       (* arm_EXTR X21 X5 X4 32 *)
  0x93c580d6;       (* arm_EXTR X22 X6 X5 32 *)
  0x92607cd7;       (* arm_AND X23 X6 (rvalue (word 18446744069414584320)) *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0xba040164;       (* arm_ADCS X4 X11 X4 *)
  0xba050185;       (* arm_ADCS X5 X12 X5 *)
  0xba0601a6;       (* arm_ADCS X6 X13 X6 *)
  0xba0701ca;       (* arm_ADCS X10 X14 X7 *)
  0xba0801eb;       (* arm_ADCS X11 X15 X8 *)
  0xba01020c;       (* arm_ADCS X12 X16 X1 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0xab020062;       (* arm_ADDS X2 X3 X2 *)
  0xba090083;       (* arm_ADCS X3 X4 X9 *)
  0xba1100a4;       (* arm_ADCS X4 X5 X17 *)
  0xba1300c5;       (* arm_ADCS X5 X6 X19 *)
  0xba140146;       (* arm_ADCS X6 X10 X20 *)
  0xba150169;       (* arm_ADCS X9 X11 X21 *)
  0xba16018a;       (* arm_ADCS X10 X12 X22 *)
  0x9a1f01ab;       (* arm_ADC X11 X13 XZR *)
  0xab1700a5;       (* arm_ADDS X5 X5 X23 *)
  0xba0700c6;       (* arm_ADCS X6 X6 X7 *)
  0xba080127;       (* arm_ADCS X7 X9 X8 *)
  0xba010141;       (* arm_ADCS X1 X10 X1 *)
  0x9a1f0168;       (* arm_ADC X8 X11 XZR *)
  0x91000508;       (* arm_ADD X8 X8 (rvalue (word 1)) *)
  0xd3607d09;       (* arm_LSL X9 X8 32 *)
  0xab080042;       (* arm_ADDS X2 X2 X8 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xda9f23e8;       (* arm_CSETM X8 Condition_CC *)
  0x92600109;       (* arm_AND X9 X8 (rvalue (word 4294967296)) *)
  0x92400108;       (* arm_AND X8 X8 (rvalue (word 1)) *)
  0xeb080042;       (* arm_SUBS X2 X2 X8 *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa0900a5;       (* arm_SBCS X5 X5 X9 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0021;       (* arm_SBC X1 X1 XZR *)
  0xa9000c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021c06;       (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001801;       (* arm_STR X1 X0 (Immediate_Offset (word 48)) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c353f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&48))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MUL_P448_ALT_EXEC = ARM_MK_EXEC_RULE bignum_mul_p448_alt_mc;;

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
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P448_ALT_CORRECT = time prove
 (`!z x y a b pc.
        nonoverlapping (word pc,0x424) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_mul_p448_alt_mc /\
                  read PC s = word(pc + 0xc) /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = a /\
                  bignum_from_memory (y,7) s = b)
             (\s. read PC s = word (pc + 0x414) /\
                  bignum_from_memory (z,7) s = (a * b) MOD p_448)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize and simulate the initial multiplication ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_" `bignum_from_memory (y,7) s0` THEN
  ARM_ACCSTEPS_TAC BIGNUM_MUL_P448_ALT_EXEC (1--206) (1--206) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN

  (*** Systematic names for the high and low halves of the product ***)

  REABBREV_TAC `h0 = read X3 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read X4 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read X5 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read X6 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read X7 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read X8 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read X1 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read X10 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l1 = read X11 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l2 = read X12 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l3 = read X13 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l4 = read X14 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l5 = read X15 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l6 = read X16 s206` THEN POP_ASSUM SUBST_ALL_TAC THEN

  (*** Show that the core multiplication operation is correct ***)

  SUBGOAL_THEN
   `2 EXP 448 * bignum_of_wordlist[h0;h1;h2;h3;h4;h5;h6] +
    bignum_of_wordlist[l0;l1;l2;l3;l4;l5;l6] = a * b`
  (SUBST1_TAC o SYM) THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The reduction and final correction ***)

  P448_REDUCE_TAC BIGNUM_MUL_P448_ALT_EXEC 206);;

let BIGNUM_MUL_P448_ALT_SUBROUTINE_CORRECT = time prove
 (`!z x y a b pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x424) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 48),48))
          [(word pc,0x424); (x,8 * 7); (y,8 * 7); (z,8 * 7)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mul_p448_alt_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y] s /\
                bignum_from_memory (x,7) s = a /\
                bignum_from_memory (y,7) s = b)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = (a * b) MOD p_448)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MUL_P448_ALT_EXEC BIGNUM_MUL_P448_ALT_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 48);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p448_alt" subroutine_signatures)
    BIGNUM_MUL_P448_ALT_CORRECT
    BIGNUM_MUL_P448_ALT_EXEC;;

let BIGNUM_MUL_P448_ALT_SAFE = time prove
 (`exists f_events.
       forall e z x y pc.
           nonoverlapping (word pc,1060) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p448_alt_mc /\
                    read PC s = word (pc + 12) /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 1044) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc /\
                         memaccess_inbounds e2 [x,56; y,56; z,56] [z,56]))
               (MAYCHANGE
                [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE [memory :> bytes (z,8 * 7)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MUL_P448_ALT_EXEC);;

let BIGNUM_MUL_P448_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1060) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 48),48))
           [word pc,1060; x,8 * 7; y,8 * 7; z,8 * 7]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p448_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y z pc (word_sub stackpointer (word 48))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; y,56; z,56;
                          word_sub stackpointer (word 48),48]
                         [z,56; word_sub stackpointer (word 48),48]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MUL_P448_ALT_EXEC BIGNUM_MUL_P448_ALT_SAFE
   `[X19;X20;X21;X22;X23;X24]` 48 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
