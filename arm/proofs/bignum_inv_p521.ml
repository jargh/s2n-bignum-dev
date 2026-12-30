(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inversion modulo p_521, the field characteristic for NIST P-521.          *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/hybrid_inverse.ml";;

(* The proofs below need 128-bit memory reads whole: see the comment on    *)
(* hinv_early_rewrites_begin in arm/proofs/utils/hybrid_inverse.ml.        *)

hinv_early_rewrites_begin();;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/p521/bignum_inv_p521.o";;
 ****)

let bignum_inv_p521_mc = define_assert_from_elf "bignum_inv_p521_mc" "arm/p521/bignum_inv_p521.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10243ff;       (* arm_SUB SP SP (rvalue (word 144)) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xa9432428;       (* arm_LDP X8 X9 X1 (Immediate_Offset (iword (&48))) *)
  0xf940202a;       (* arm_LDR X10 X1 (Immediate_Offset (word 64)) *)
  0xd349fd4b;       (* arm_LSR X11 X10 9 *)
  0x9240214a;       (* arm_AND X10 X10 (rvalue (word 511)) *)
  0xaa0b03ec;       (* arm_MOV X12 X11 *)
  0xaa1f03ed;       (* arm_MOV X13 XZR *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0129;       (* arm_ADCS X9 X9 XZR *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0x9280000b;       (* arm_MOVN X11 (word 0) 0 *)
  0xeb0b004b;       (* arm_SUBS X11 X2 X11 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xfa0c006c;       (* arm_SBCS X12 X3 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d008d;       (* arm_SBCS X13 X4 X13 *)
  0x9280000e;       (* arm_MOVN X14 (word 0) 0 *)
  0xfa0e00ae;       (* arm_SBCS X14 X5 X14 *)
  0x9280000f;       (* arm_MOVN X15 (word 0) 0 *)
  0xfa0f00cf;       (* arm_SBCS X15 X6 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000f0;       (* arm_SBCS X16 X7 X16 *)
  0x92800011;       (* arm_MOVN X17 (word 0) 0 *)
  0xfa110111;       (* arm_SBCS X17 X8 X17 *)
  0x92800000;       (* arm_MOVN X0 (word 0) 0 *)
  0xfa000120;       (* arm_SBCS X0 X9 X0 *)
  0xd2803fe1;       (* arm_MOV X1 (rvalue (word 511)) *)
  0xfa010141;       (* arm_SBCS X1 X10 X1 *)
  0x9a822162;       (* arm_CSEL X2 X11 X2 Condition_CS *)
  0x9a832183;       (* arm_CSEL X3 X12 X3 Condition_CS *)
  0x9a8421a4;       (* arm_CSEL X4 X13 X4 Condition_CS *)
  0x9a8521c5;       (* arm_CSEL X5 X14 X5 Condition_CS *)
  0x9a8621e6;       (* arm_CSEL X6 X15 X6 Condition_CS *)
  0x9a872207;       (* arm_CSEL X7 X16 X7 Condition_CS *)
  0x9a882228;       (* arm_CSEL X8 X17 X8 Condition_CS *)
  0x9a892009;       (* arm_CSEL X9 X0 X9 Condition_CS *)
  0x9a8a202a;       (* arm_CSEL X10 X1 X10 Condition_CS *)
  0xb24077ed;       (* arm_MOV X13 (rvalue (word 1073741823)) *)
  0xd3407440;       (* arm_UBFM X0 X2 0 29 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90003e0;       (* arm_STR X0 SP (Immediate_Offset (word 0)) *)
  0xd35eec40;       (* arm_UBFM X0 X2 30 59 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90007e0;       (* arm_STR X0 SP (Immediate_Offset (word 8)) *)
  0x93c2f060;       (* arm_EXTR X0 X3 X2 60 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9000be0;       (* arm_STR X0 SP (Immediate_Offset (word 16)) *)
  0xd35adc60;       (* arm_UBFM X0 X3 26 55 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9000fe0;       (* arm_STR X0 SP (Immediate_Offset (word 24)) *)
  0x93c3e080;       (* arm_EXTR X0 X4 X3 56 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90013e0;       (* arm_STR X0 SP (Immediate_Offset (word 32)) *)
  0xd356cc80;       (* arm_UBFM X0 X4 22 51 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90017e0;       (* arm_STR X0 SP (Immediate_Offset (word 40)) *)
  0x93c4d0a0;       (* arm_EXTR X0 X5 X4 52 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9001be0;       (* arm_STR X0 SP (Immediate_Offset (word 48)) *)
  0xd352bca0;       (* arm_UBFM X0 X5 18 47 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9001fe0;       (* arm_STR X0 SP (Immediate_Offset (word 56)) *)
  0x93c5c0c0;       (* arm_EXTR X0 X6 X5 48 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90023e0;       (* arm_STR X0 SP (Immediate_Offset (word 64)) *)
  0xd34eacc0;       (* arm_UBFM X0 X6 14 43 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90027e0;       (* arm_STR X0 SP (Immediate_Offset (word 72)) *)
  0x93c6b0e0;       (* arm_EXTR X0 X7 X6 44 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9002be0;       (* arm_STR X0 SP (Immediate_Offset (word 80)) *)
  0xd34a9ce0;       (* arm_UBFM X0 X7 10 39 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9002fe0;       (* arm_STR X0 SP (Immediate_Offset (word 88)) *)
  0x93c7a100;       (* arm_EXTR X0 X8 X7 40 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90033e0;       (* arm_STR X0 SP (Immediate_Offset (word 96)) *)
  0xd3468d00;       (* arm_UBFM X0 X8 6 35 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90037e0;       (* arm_STR X0 SP (Immediate_Offset (word 104)) *)
  0x93c89120;       (* arm_EXTR X0 X9 X8 36 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9003be0;       (* arm_STR X0 SP (Immediate_Offset (word 112)) *)
  0xd3427d20;       (* arm_UBFM X0 X9 2 31 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9003fe0;       (* arm_STR X0 SP (Immediate_Offset (word 120)) *)
  0xd360f520;       (* arm_UBFM X0 X9 32 61 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90043e0;       (* arm_STR X0 SP (Immediate_Offset (word 128)) *)
  0xd280ffec;       (* arm_MOV X12 (rvalue (word 2047)) *)
  0x93c9f940;       (* arm_EXTR X0 X10 X9 62 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90047e0;       (* arm_STR X0 SP (Immediate_Offset (word 136)) *)
  0xad4007e0;       (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  0xad410fe2;       (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  0xad4217e4;       (* arm_LDP Q4 Q5 SP (Immediate_Offset (iword (&64))) *)
  0xad431fe6;       (* arm_LDP Q6 Q7 SP (Immediate_Offset (iword (&96))) *)
  0x3dc023f0;       (* arm_LDR Q16 SP (Immediate_Offset (word 128)) *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9e670011;       (* arm_FMOV_ItoF Q17 X0 0 *)
  0x6f00e412;       (* arm_MOVI Q18 (word 0) *)
  0x6f00e413;       (* arm_MOVI Q19 (word 0) *)
  0x6f00e414;       (* arm_MOVI Q20 (word 0) *)
  0x6f00e415;       (* arm_MOVI Q21 (word 0) *)
  0x6f00e416;       (* arm_MOVI Q22 (word 0) *)
  0x6f00e417;       (* arm_MOVI Q23 (word 0) *)
  0x6f00e418;       (* arm_MOVI Q24 (word 0) *)
  0x6f00e419;       (* arm_MOVI Q25 (word 0) *)
  0x92407443;       (* arm_AND X3 X2 (rvalue (word 1073741823)) *)
  0xd35efc48;       (* arm_LSR X8 X2 30 *)
  0xd2a80013;       (* arm_MOVZ X19 (word 16384) 16 *)
  0xd29fffe2;       (* arm_MOV X2 (rvalue (word 65535)) *)
  0xf2b7ffe2;       (* arm_MOVK X2 (word 49151) 16 *)
  0xaa1f03e1;       (* arm_MOV X1 XZR *)
  0xb24073e4;       (* arm_MOV X4 (rvalue (word 536870911)) *)
  0xb2420065;       (* arm_ORR X5 X3 (rvalue (word 4611686018427387904)) *)
  0xd2800029;       (* arm_MOV X9 (rvalue (word 1)) *)
  0x1b097c69;       (* arm_MUL W9 W3 W9 *)
  0x4b090116;       (* arm_SUB W22 W8 W9 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xd2800515;       (* arm_MOV X21 (rvalue (word 40)) *)
  0x8b130088;       (* arm_ADD X8 X4 X19 *)
  0x8b1304a9;       (* arm_ADD X9 X5 (Shiftedreg X19 LSL 1) *)
  0x935ffd08;       (* arm_ASR X8 X8 31 *)
  0x9360fd29;       (* arm_ASR X9 X9 32 *)
  0xd37ff88a;       (* arm_LSL X10 X4 1 *)
  0xaa0503eb;       (* arm_MOV X11 X5 *)
  0x9b16290c;       (* arm_MADD X12 X8 X22 X10 *)
  0x9b162d2d;       (* arm_MADD X13 X9 X22 X11 *)
  0xd3417584;       (* arm_UBFM X4 X12 1 29 *)
  0x924075ae;       (* arm_AND X14 X13 (rvalue (word 1073741823)) *)
  0xb24201c5;       (* arm_ORR X5 X14 (rvalue (word 4611686018427387904)) *)
  0x9100054a;       (* arm_ADD X10 X10 (rvalue (word 1)) *)
  0xcb08814a;       (* arm_SUB X10 X10 (Shiftedreg X8 LSL 32) *)
  0xcb09816b;       (* arm_SUB X11 X11 (Shiftedreg X9 LSL 32) *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x1200758c;       (* arm_AND W12 W12 (rvalue (word 1073741823)) *)
  0x3200018c;       (* arm_ORR W12 W12 (rvalue (word 1)) *)
  0x120075ad;       (* arm_AND W13 W13 (rvalue (word 1073741823)) *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x5280002e;       (* arm_MOV W14 (rvalue (word 1)) *)
  0x1b0cb98f;       (* arm_MSUB W15 W12 W12 W14 *)
  0x1b0f318f;       (* arm_MADD W15 W12 W15 W12 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x1b0fb990;       (* arm_MSUB W16 W12 W15 W14 *)
  0x1b103def;       (* arm_MADD W15 W15 W16 W15 *)
  0x1b0fb990;       (* arm_MSUB W16 W12 W15 W14 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x1b103def;       (* arm_MADD W15 W15 W16 W15 *)
  0x1b0fb98c;       (* arm_MSUB W12 W12 W15 W14 *)
  0x1b0c3dec;       (* arm_MADD W12 W15 W12 W15 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x5302054e;       (* arm_LSL W14 W10 30 *)
  0x1b03b90e;       (* arm_MSUB W14 W8 W3 W14 *)
  0x1b027dce;       (* arm_MUL W14 W14 W2 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x5302056f;       (* arm_LSL W15 W11 30 *)
  0x1b03bd2f;       (* arm_MSUB W15 W9 W3 W15 *)
  0x1b027def;       (* arm_MUL W15 W15 W2 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xaa0f81d0;       (* arm_ORR X16 X14 (Shiftedreg X15 LSL 32) *)
  0x2a0803f1;       (* arm_MOV W17 W8 *)
  0xaa098231;       (* arm_ORR X17 X17 (Shiftedreg X9 LSL 32) *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x9e67021a;       (* arm_FMOV_ItoF Q26 X16 0 *)
  0x4e181e3a;       (* arm_INS_GEN Q26 X17 64 64 *)
  0x93407dce;       (* arm_SBFM X14 X14 0 31 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xb9400bf0;       (* arm_LDR W16 SP (Immediate_Offset (word 8)) *)
  0x9b1029ca;       (* arm_MADD X10 X14 X16 X10 *)
  0xb9400ff0;       (* arm_LDR W16 SP (Immediate_Offset (word 12)) *)
  0x0f80a35b;       (* arm_SMULL_VEC Q27 Q26 (Q0 :> LANE_S 0) 32 *)
  0x4fa0235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q0 :> LANE_S 1) 32 *)
  0x0f80ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q0 :> LANE_S 2) 32 *)
  0x4fa02b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q0 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f81a35b;       (* arm_SMULL_VEC Q27 Q26 (Q1 :> LANE_S 0) 32 *)
  0x4fa1235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q1 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x9b10290a;       (* arm_MADD X10 X8 X16 X10 *)
  0xb94013f0;       (* arm_LDR W16 SP (Immediate_Offset (word 16)) *)
  0x9b107dce;       (* arm_MUL X14 X14 X16 *)
  0x4e9b1b80;       (* arm_UZP1 Q0 Q28 Q27 32 *)
  0x4f225400;       (* arm_SHL_VEC Q0 Q0 2 32 128 *)
  0x6f3e0400;       (* arm_USHR_VEC Q0 Q0 2 32 128 *)
  0x0f81ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q1 :> LANE_S 2) 32 *)
  0x4fa12b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q1 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f82a35b;       (* arm_SMULL_VEC Q27 Q26 (Q2 :> LANE_S 0) 32 *)
  0x4fa2235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q2 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xb94017f0;       (* arm_LDR W16 SP (Immediate_Offset (word 20)) *)
  0x9b103908;       (* arm_MADD X8 X8 X16 X14 *)
  0x8b087948;       (* arm_ADD X8 X10 (Shiftedreg X8 LSL 30) *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b81;       (* arm_UZP1 Q1 Q28 Q27 32 *)
  0x4f225421;       (* arm_SHL_VEC Q1 Q1 2 32 128 *)
  0x6f3e0421;       (* arm_USHR_VEC Q1 Q1 2 32 128 *)
  0x0f82ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q2 :> LANE_S 2) 32 *)
  0x4fa22b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q2 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f83a35b;       (* arm_SMULL_VEC Q27 Q26 (Q3 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xd35efd08;       (* arm_LSR X8 X8 30 *)
  0x93407dea;       (* arm_SBFM X10 X15 0 31 *)
  0xb9400bee;       (* arm_LDR W14 SP (Immediate_Offset (word 8)) *)
  0x4fa3235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q3 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b82;       (* arm_UZP1 Q2 Q28 Q27 32 *)
  0x4f225442;       (* arm_SHL_VEC Q2 Q2 2 32 128 *)
  0x6f3e0442;       (* arm_USHR_VEC Q2 Q2 2 32 128 *)
  0x0f83ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q3 :> LANE_S 2) 32 *)
  0x4fa32b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q3 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x9b0e2d4b;       (* arm_MADD X11 X10 X14 X11 *)
  0xb9400fee;       (* arm_LDR W14 SP (Immediate_Offset (word 12)) *)
  0x9b0e2d2b;       (* arm_MADD X11 X9 X14 X11 *)
  0x0f84a35b;       (* arm_SMULL_VEC Q27 Q26 (Q4 :> LANE_S 0) 32 *)
  0x4fa4235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q4 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b83;       (* arm_UZP1 Q3 Q28 Q27 32 *)
  0x4f225463;       (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  0x6f3e0463;       (* arm_USHR_VEC Q3 Q3 2 32 128 *)
  0x0f84ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q4 :> LANE_S 2) 32 *)
  0x4fa42b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q4 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xb94013ee;       (* arm_LDR W14 SP (Immediate_Offset (word 16)) *)
  0x9b0e7d4a;       (* arm_MUL X10 X10 X14 *)
  0xb94017ee;       (* arm_LDR W14 SP (Immediate_Offset (word 20)) *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f85a35b;       (* arm_SMULL_VEC Q27 Q26 (Q5 :> LANE_S 0) 32 *)
  0x4fa5235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q5 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b84;       (* arm_UZP1 Q4 Q28 Q27 32 *)
  0x4f225484;       (* arm_SHL_VEC Q4 Q4 2 32 128 *)
  0x6f3e0484;       (* arm_USHR_VEC Q4 Q4 2 32 128 *)
  0x0f85ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q5 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x9b0e2929;       (* arm_MADD X9 X9 X14 X10 *)
  0x8b097969;       (* arm_ADD X9 X11 (Shiftedreg X9 LSL 30) *)
  0xd35efd29;       (* arm_LSR X9 X9 30 *)
  0x4fa52b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q5 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f86a35b;       (* arm_SMULL_VEC Q27 Q26 (Q6 :> LANE_S 0) 32 *)
  0x4fa6235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q6 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b85;       (* arm_UZP1 Q5 Q28 Q27 32 *)
  0x4f2254a5;       (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  0x6f3e04a5;       (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x1b0c7daa;       (* arm_MUL W10 W13 W12 *)
  0x1b087d4a;       (* arm_MUL W10 W10 W8 *)
  0x4b0a0136;       (* arm_SUB W22 W9 W10 *)
  0x0f86ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q6 :> LANE_S 2) 32 *)
  0x4fa62b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q6 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f87a35b;       (* arm_SMULL_VEC Q27 Q26 (Q7 :> LANE_S 0) 32 *)
  0x4fa7235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q7 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b86;       (* arm_UZP1 Q6 Q28 Q27 32 *)
  0x4f2254c6;       (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x2a0c03e2;       (* arm_MOV W2 W12 *)
  0x2a0d03e3;       (* arm_MOV W3 W13 *)
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0x0f87ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q7 :> LANE_S 2) 32 *)
  0x4fa72b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q7 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x0f90a35b;       (* arm_SMULL_VEC Q27 Q26 (Q16 :> LANE_S 0) 32 *)
  0x4fb0235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q16 :> LANE_S 1) 32 *)
  0x4f62179b;       (* arm_SSRA_VEC Q27 Q28 30 64 128 *)
  0x4e9b1b87;       (* arm_UZP1 Q7 Q28 Q27 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0x0f90ab5c;       (* arm_SMULL_VEC Q28 Q26 (Q16 :> LANE_S 2) 32 *)
  0x4fb02b5c;       (* arm_SMLAL2_VEC Q28 Q26 (Q16 :> LANE_S 3) 32 *)
  0x4f62177c;       (* arm_SSRA_VEC Q28 Q27 30 64 128 *)
  0x4f62079b;       (* arm_SSHR_VEC Q27 Q28 30 64 128 *)
  0x4f5e577d;       (* arm_SHL_VEC Q29 Q27 30 64 128 *)
  0x6efd879c;       (* arm_SUB_VEC Q28 Q28 Q29 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e9b1b90;       (* arm_UZP1 Q16 Q28 Q27 32 *)
  0x0f91a35b;       (* arm_SMULL_VEC Q27 Q26 (Q17 :> LANE_S 0) 32 *)
  0x4fb1235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q17 :> LANE_S 1) 32 *)
  0x4f62577c;       (* arm_SHL_VEC Q28 Q27 34 64 128 *)
  0x6f5e079c;       (* arm_USHR_VEC Q28 Q28 34 64 128 *)
  0x6efc877b;       (* arm_SUB_VEC Q27 Q27 Q28 64 128 *)
  0x0f91ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q17 :> LANE_S 2) 32 *)
  0x4fb12b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q17 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f92a35b;       (* arm_SMULL_VEC Q27 Q26 (Q18 :> LANE_S 0) 32 *)
  0x4fb2235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q18 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb1;       (* arm_UZP1 Q17 Q29 Q27 32 *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0x0f92ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q18 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f93a35b;       (* arm_SMULL_VEC Q27 Q26 (Q19 :> LANE_S 0) 32 *)
  0x4fb3235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q19 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb2;       (* arm_UZP1 Q18 Q29 Q27 32 *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f93ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q19 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb32b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q19 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f94a35b;       (* arm_SMULL_VEC Q27 Q26 (Q20 :> LANE_S 0) 32 *)
  0x4fb4235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q20 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb3;       (* arm_UZP1 Q19 Q29 Q27 32 *)
  0x4f225673;       (* arm_SHL_VEC Q19 Q19 2 32 128 *)
  0x6f3e0673;       (* arm_USHR_VEC Q19 Q19 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f94ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q20 :> LANE_S 2) 32 *)
  0x4fb42b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q20 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f95a35b;       (* arm_SMULL_VEC Q27 Q26 (Q21 :> LANE_S 0) 32 *)
  0x4fb5235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q21 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb4;       (* arm_UZP1 Q20 Q29 Q27 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x0f95ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q21 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f96a35b;       (* arm_SMULL_VEC Q27 Q26 (Q22 :> LANE_S 0) 32 *)
  0x4fb6235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q22 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb5;       (* arm_UZP1 Q21 Q29 Q27 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f2256b5;       (* arm_SHL_VEC Q21 Q21 2 32 128 *)
  0x6f3e06b5;       (* arm_USHR_VEC Q21 Q21 2 32 128 *)
  0x0f96ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q22 :> LANE_S 2) 32 *)
  0x4fb62b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q22 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f97a35b;       (* arm_SMULL_VEC Q27 Q26 (Q23 :> LANE_S 0) 32 *)
  0x4fb7235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q23 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e9b1bb6;       (* arm_UZP1 Q22 Q29 Q27 32 *)
  0x4f2256d6;       (* arm_SHL_VEC Q22 Q22 2 32 128 *)
  0x6f3e06d6;       (* arm_USHR_VEC Q22 Q22 2 32 128 *)
  0x0f97ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q23 :> LANE_S 2) 32 *)
  0x4fb72b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q23 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f98a35b;       (* arm_SMULL_VEC Q27 Q26 (Q24 :> LANE_S 0) 32 *)
  0x4fb8235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q24 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb7;       (* arm_UZP1 Q23 Q29 Q27 32 *)
  0x4f2256f7;       (* arm_SHL_VEC Q23 Q23 2 32 128 *)
  0x6f3e06f7;       (* arm_USHR_VEC Q23 Q23 2 32 128 *)
  0x0f98ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q24 :> LANE_S 2) 32 *)
  0x4fb82b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q24 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f99a35b;       (* arm_SMULL_VEC Q27 Q26 (Q25 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb9235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q25 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb8;       (* arm_UZP1 Q24 Q29 Q27 32 *)
  0x4f225718;       (* arm_SHL_VEC Q24 Q24 2 32 128 *)
  0x6f3e0718;       (* arm_USHR_VEC Q24 Q24 2 32 128 *)
  0x0f99ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q25 :> LANE_S 2) 32 *)
  0x4fb92b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q25 :> LANE_S 3) 32 *)
  0x4f4b579c;       (* arm_SHL_VEC Q28 Q28 11 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4efc87bd;       (* arm_ADD_VEC Q29 Q29 Q28 64 128 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x4f6207bb;       (* arm_SSHR_VEC Q27 Q29 30 64 128 *)
  0x4f5e577c;       (* arm_SHL_VEC Q28 Q27 30 64 128 *)
  0x6efc87bc;       (* arm_SUB_VEC Q28 Q29 Q28 64 128 *)
  0x4e9b1b99;       (* arm_UZP1 Q25 Q28 Q27 32 *)
  0x3d8003e0;       (* arm_STR Q0 SP (Immediate_Offset (word 0)) *)
  0x3d8007e1;       (* arm_STR Q1 SP (Immediate_Offset (word 16)) *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ffc101;       (* arm_BNE (word 2095136) *)
  0x8b130088;       (* arm_ADD X8 X4 X19 *)
  0x935ffd08;       (* arm_ASR X8 X8 31 *)
  0xd37ff889;       (* arm_LSL X9 X4 1 *)
  0x9b16250a;       (* arm_MADD X10 X8 X22 X9 *)
  0x935d754a;       (* arm_SBFM X10 X10 29 29 *)
  0x91000529;       (* arm_ADD X9 X9 (rvalue (word 1)) *)
  0xcb088129;       (* arm_SUB X9 X9 (Shiftedreg X8 LSL 32) *)
  0x53020529;       (* arm_LSL W9 W9 30 *)
  0x1b03a509;       (* arm_MSUB W9 W8 W3 W9 *)
  0x1b027d29;       (* arm_MUL W9 W9 W2 *)
  0x4a0a0129;       (* arm_EOR W9 W9 W10 *)
  0x4b0a0129;       (* arm_SUB W9 W9 W10 *)
  0xca0a0108;       (* arm_EOR X8 X8 X10 *)
  0xcb0a0108;       (* arm_SUB X8 X8 X10 *)
  0x2a0803e8;       (* arm_MOV W8 W8 *)
  0x9e67013a;       (* arm_FMOV_ItoF Q26 X9 0 *)
  0x4e181d1a;       (* arm_INS_GEN Q26 X8 64 64 *)
  0x0f91a35b;       (* arm_SMULL_VEC Q27 Q26 (Q17 :> LANE_S 0) 32 *)
  0x4fb1235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q17 :> LANE_S 1) 32 *)
  0x4f62577c;       (* arm_SHL_VEC Q28 Q27 34 64 128 *)
  0x6f5e079c;       (* arm_USHR_VEC Q28 Q28 34 64 128 *)
  0x6efc877b;       (* arm_SUB_VEC Q27 Q27 Q28 64 128 *)
  0x0f91ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q17 :> LANE_S 2) 32 *)
  0x4fb12b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q17 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f92a35b;       (* arm_SMULL_VEC Q27 Q26 (Q18 :> LANE_S 0) 32 *)
  0x4fb2235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q18 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb1;       (* arm_UZP1 Q17 Q29 Q27 32 *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0x0f92ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q18 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f93a35b;       (* arm_SMULL_VEC Q27 Q26 (Q19 :> LANE_S 0) 32 *)
  0x4fb3235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q19 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb2;       (* arm_UZP1 Q18 Q29 Q27 32 *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f93ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q19 :> LANE_S 2) 32 *)
  0x4fb32b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q19 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f94a35b;       (* arm_SMULL_VEC Q27 Q26 (Q20 :> LANE_S 0) 32 *)
  0x4fb4235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q20 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb3;       (* arm_UZP1 Q19 Q29 Q27 32 *)
  0x4f225673;       (* arm_SHL_VEC Q19 Q19 2 32 128 *)
  0x6f3e0673;       (* arm_USHR_VEC Q19 Q19 2 32 128 *)
  0x0f94ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q20 :> LANE_S 2) 32 *)
  0x4fb42b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q20 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f95a35b;       (* arm_SMULL_VEC Q27 Q26 (Q21 :> LANE_S 0) 32 *)
  0x4fb5235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q21 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb4;       (* arm_UZP1 Q20 Q29 Q27 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x0f95ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q21 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f96a35b;       (* arm_SMULL_VEC Q27 Q26 (Q22 :> LANE_S 0) 32 *)
  0x4fb6235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q22 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb5;       (* arm_UZP1 Q21 Q29 Q27 32 *)
  0x4f2256b5;       (* arm_SHL_VEC Q21 Q21 2 32 128 *)
  0x6f3e06b5;       (* arm_USHR_VEC Q21 Q21 2 32 128 *)
  0x0f96ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q22 :> LANE_S 2) 32 *)
  0x4fb62b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q22 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f97a35b;       (* arm_SMULL_VEC Q27 Q26 (Q23 :> LANE_S 0) 32 *)
  0x4fb7235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q23 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb6;       (* arm_UZP1 Q22 Q29 Q27 32 *)
  0x4f2256d6;       (* arm_SHL_VEC Q22 Q22 2 32 128 *)
  0x6f3e06d6;       (* arm_USHR_VEC Q22 Q22 2 32 128 *)
  0x0f97ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q23 :> LANE_S 2) 32 *)
  0x4fb72b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q23 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f98a35b;       (* arm_SMULL_VEC Q27 Q26 (Q24 :> LANE_S 0) 32 *)
  0x4fb8235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q24 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb7;       (* arm_UZP1 Q23 Q29 Q27 32 *)
  0x4f2256f7;       (* arm_SHL_VEC Q23 Q23 2 32 128 *)
  0x6f3e06f7;       (* arm_USHR_VEC Q23 Q23 2 32 128 *)
  0x0f98ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q24 :> LANE_S 2) 32 *)
  0x4fb82b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q24 :> LANE_S 3) 32 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x0f99a35b;       (* arm_SMULL_VEC Q27 Q26 (Q25 :> LANE_S 0) 32 *)
  0x4fb9235b;       (* arm_SMLAL2_VEC Q27 Q26 (Q25 :> LANE_S 1) 32 *)
  0x4f6217bb;       (* arm_SSRA_VEC Q27 Q29 30 64 128 *)
  0x4e9b1bb8;       (* arm_UZP1 Q24 Q29 Q27 32 *)
  0x4f225718;       (* arm_SHL_VEC Q24 Q24 2 32 128 *)
  0x6f3e0718;       (* arm_USHR_VEC Q24 Q24 2 32 128 *)
  0x0f99ab5d;       (* arm_SMULL_VEC Q29 Q26 (Q25 :> LANE_S 2) 32 *)
  0x4fb92b5d;       (* arm_SMLAL2_VEC Q29 Q26 (Q25 :> LANE_S 3) 32 *)
  0x4f4b579c;       (* arm_SHL_VEC Q28 Q28 11 64 128 *)
  0x4efc87bd;       (* arm_ADD_VEC Q29 Q29 Q28 64 128 *)
  0x4f62177d;       (* arm_SSRA_VEC Q29 Q27 30 64 128 *)
  0x4f6207bb;       (* arm_SSHR_VEC Q27 Q29 30 64 128 *)
  0x4f5e577c;       (* arm_SHL_VEC Q28 Q27 30 64 128 *)
  0x6efc87bc;       (* arm_SUB_VEC Q28 Q29 Q28 64 128 *)
  0x4e9b1b99;       (* arm_UZP1 Q25 Q28 Q27 32 *)
  0xad004bf1;       (* arm_STP Q17 Q18 SP (Immediate_Offset (iword (&0))) *)
  0xad0153f3;       (* arm_STP Q19 Q20 SP (Immediate_Offset (iword (&32))) *)
  0xad025bf5;       (* arm_STP Q21 Q22 SP (Immediate_Offset (iword (&64))) *)
  0xad0363f7;       (* arm_STP Q23 Q24 SP (Immediate_Offset (iword (&96))) *)
  0x3d8023f9;       (* arm_STR Q25 SP (Immediate_Offset (word 128)) *)
  0xb94003e0;       (* arm_LDR W0 SP (Immediate_Offset (word 0)) *)
  0xd340fc02;       (* arm_LSR X2 X0 0 *)
  0xb9400be0;       (* arm_LDR W0 SP (Immediate_Offset (word 8)) *)
  0xaa007842;       (* arm_ORR X2 X2 (Shiftedreg X0 LSL 30) *)
  0xb94013e0;       (* arm_LDR W0 SP (Immediate_Offset (word 16)) *)
  0xaa00f042;       (* arm_ORR X2 X2 (Shiftedreg X0 LSL 60) *)
  0xb94013e0;       (* arm_LDR W0 SP (Immediate_Offset (word 16)) *)
  0xd344fc03;       (* arm_LSR X3 X0 4 *)
  0xb9401be0;       (* arm_LDR W0 SP (Immediate_Offset (word 24)) *)
  0xaa006863;       (* arm_ORR X3 X3 (Shiftedreg X0 LSL 26) *)
  0xb94023e0;       (* arm_LDR W0 SP (Immediate_Offset (word 32)) *)
  0xaa00e063;       (* arm_ORR X3 X3 (Shiftedreg X0 LSL 56) *)
  0xb94023e0;       (* arm_LDR W0 SP (Immediate_Offset (word 32)) *)
  0xd348fc04;       (* arm_LSR X4 X0 8 *)
  0xb9402be0;       (* arm_LDR W0 SP (Immediate_Offset (word 40)) *)
  0xaa005884;       (* arm_ORR X4 X4 (Shiftedreg X0 LSL 22) *)
  0xb94033e0;       (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  0xaa00d084;       (* arm_ORR X4 X4 (Shiftedreg X0 LSL 52) *)
  0xb94033e0;       (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  0xd34cfc05;       (* arm_LSR X5 X0 12 *)
  0xb9403be0;       (* arm_LDR W0 SP (Immediate_Offset (word 56)) *)
  0xaa0048a5;       (* arm_ORR X5 X5 (Shiftedreg X0 LSL 18) *)
  0xb94043e0;       (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  0xaa00c0a5;       (* arm_ORR X5 X5 (Shiftedreg X0 LSL 48) *)
  0xb94043e0;       (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  0xd350fc06;       (* arm_LSR X6 X0 16 *)
  0xb9404be0;       (* arm_LDR W0 SP (Immediate_Offset (word 72)) *)
  0xaa0038c6;       (* arm_ORR X6 X6 (Shiftedreg X0 LSL 14) *)
  0xb94053e0;       (* arm_LDR W0 SP (Immediate_Offset (word 80)) *)
  0xaa00b0c6;       (* arm_ORR X6 X6 (Shiftedreg X0 LSL 44) *)
  0xb94053e0;       (* arm_LDR W0 SP (Immediate_Offset (word 80)) *)
  0xd354fc07;       (* arm_LSR X7 X0 20 *)
  0xb9405be0;       (* arm_LDR W0 SP (Immediate_Offset (word 88)) *)
  0xaa0028e7;       (* arm_ORR X7 X7 (Shiftedreg X0 LSL 10) *)
  0xb94063e0;       (* arm_LDR W0 SP (Immediate_Offset (word 96)) *)
  0xaa00a0e7;       (* arm_ORR X7 X7 (Shiftedreg X0 LSL 40) *)
  0xb94063e0;       (* arm_LDR W0 SP (Immediate_Offset (word 96)) *)
  0xd358fc08;       (* arm_LSR X8 X0 24 *)
  0xb9406be0;       (* arm_LDR W0 SP (Immediate_Offset (word 104)) *)
  0xaa001908;       (* arm_ORR X8 X8 (Shiftedreg X0 LSL 6) *)
  0xb94073e0;       (* arm_LDR W0 SP (Immediate_Offset (word 112)) *)
  0xaa009108;       (* arm_ORR X8 X8 (Shiftedreg X0 LSL 36) *)
  0xb94073e0;       (* arm_LDR W0 SP (Immediate_Offset (word 112)) *)
  0xd35cfc09;       (* arm_LSR X9 X0 28 *)
  0xb9407be0;       (* arm_LDR W0 SP (Immediate_Offset (word 120)) *)
  0xaa000929;       (* arm_ORR X9 X9 (Shiftedreg X0 LSL 2) *)
  0xb94083e0;       (* arm_LDR W0 SP (Immediate_Offset (word 128)) *)
  0xaa008129;       (* arm_ORR X9 X9 (Shiftedreg X0 LSL 32) *)
  0xb9408be0;       (* arm_LDR W0 SP (Immediate_Offset (word 136)) *)
  0x93407c00;       (* arm_SBFM X0 X0 0 31 *)
  0xaa00f929;       (* arm_ORR X9 X9 (Shiftedreg X0 LSL 62) *)
  0x9342fc0a;       (* arm_ASR X10 X0 2 *)
  0x928007ec;       (* arm_MOVN X12 (word 63) 0 *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0108;       (* arm_ADCS X8 X8 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0129;       (* arm_ADCS X9 X9 X12 *)
  0xd28fffec;       (* arm_MOV X12 (rvalue (word 32767)) *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0xd349fd4c;       (* arm_LSR X12 X10 9 *)
  0x9240214a;       (* arm_AND X10 X10 (rvalue (word 511)) *)
  0xaa0c03ed;       (* arm_MOV X13 X12 *)
  0xaa1f03ee;       (* arm_MOV X14 XZR *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0129;       (* arm_ADCS X9 X9 XZR *)
  0x9a1f014a;       (* arm_ADC X10 X10 XZR *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xeb0c004c;       (* arm_SUBS X12 X2 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d006d;       (* arm_SBCS X13 X3 X13 *)
  0x9280000e;       (* arm_MOVN X14 (word 0) 0 *)
  0xfa0e008e;       (* arm_SBCS X14 X4 X14 *)
  0x9280000f;       (* arm_MOVN X15 (word 0) 0 *)
  0xfa0f00af;       (* arm_SBCS X15 X5 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000d0;       (* arm_SBCS X16 X6 X16 *)
  0x92800011;       (* arm_MOVN X17 (word 0) 0 *)
  0xfa1100f1;       (* arm_SBCS X17 X7 X17 *)
  0x92800000;       (* arm_MOVN X0 (word 0) 0 *)
  0xfa000100;       (* arm_SBCS X0 X8 X0 *)
  0x92800001;       (* arm_MOVN X1 (word 0) 0 *)
  0xfa010121;       (* arm_SBCS X1 X9 X1 *)
  0xd2803feb;       (* arm_MOV X11 (rvalue (word 511)) *)
  0xfa0b014b;       (* arm_SBCS X11 X10 X11 *)
  0x9a822182;       (* arm_CSEL X2 X12 X2 Condition_CS *)
  0x9a8321a3;       (* arm_CSEL X3 X13 X3 Condition_CS *)
  0x9a8421c4;       (* arm_CSEL X4 X14 X4 Condition_CS *)
  0x9a8521e5;       (* arm_CSEL X5 X15 X5 Condition_CS *)
  0x9a862206;       (* arm_CSEL X6 X16 X6 Condition_CS *)
  0x9a872227;       (* arm_CSEL X7 X17 X7 Condition_CS *)
  0x9a882008;       (* arm_CSEL X8 X0 X8 Condition_CS *)
  0x9a892029;       (* arm_CSEL X9 X1 X9 Condition_CS *)
  0x9a8a216a;       (* arm_CSEL X10 X11 X10 Condition_CS *)
  0xa9000e82;       (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  0xa9011684;       (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&16))) *)
  0xa9021e86;       (* arm_STP X6 X7 X20 (Immediate_Offset (iword (&32))) *)
  0xa9032688;       (* arm_STP X8 X9 X20 (Immediate_Offset (iword (&48))) *)
  0xf900228a;       (* arm_STR X10 X20 (Immediate_Offset (word 64)) *)
  0x910243ff;       (* arm_ADD SP SP (rvalue (word 144)) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_INV_P521_EXEC = ARM_MK_EXEC_RULE bignum_inv_p521_mc;;

let CORE_INV_P521_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p521_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (12,16) bignum_inv_p521_mc`);;

(* ------------------------------------------------------------------------- *)
(* Constants and their basic properties.                                     *)
(* ------------------------------------------------------------------------- *)

let p_521 = new_definition `p_521 = 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151`;;

let PRIME_P521 = time prove
 (`prime p_521`,
  REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  (CONV_TAC o PRIME_RULE)
  ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31"; "37"; "41";
   "43"; "53"; "59"; "61"; "79"; "89"; "103"; "109"; "113"; "131"; "151";
   "157"; "173"; "179"; "223"; "227"; "257"; "277"; "317"; "347"; "397";
   "521"; "683"; "1051"; "1237"; "1381"; "1433"; "1613"; "1663"; "2437";
   "2731"; "3191"; "8191"; "23609"; "28793"; "42641"; "49481"; "51481";
   "61681"; "409891"; "858001"; "2995763"; "5746001"; "7623851"; "8620289";
   "9211861"; "34110701"; "308761441"; "2400573761"; "2534364967";
   "24098228377"; "65427463921"; "674750394557"; "108140989558681";
   "145295143558111"; "361725589517273017"; "173308343918874810521923841"]);;

let HINV_DFG_BOUNDS_P521 = prove
 (`!k n. abs(divstep_f k (&1,&p_521,&n rem &p_521)) <= &2 pow 521 /\
         abs(divstep_g k (&1,&p_521,&n rem &p_521)) <= &2 pow 521`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `(--B <= x /\ x < B) /\ (--B <= y /\ y < B)
    ==> abs x <= B /\ abs y <= (B:int)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVSTEP_F_BOUNDS; MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
  REWRITE_TAC[INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`n:num`; `p_521`] MOD_LT_EQ) THEN
  REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let HINV_COPRIME2_P521 = prove
 (`coprime(&2:int,&p_521)`,
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The initial g as a single 576-bit word, and the setup of the limbs of f   *)
(* and g when the top limbs do not cover the whole of that word: the value   *)
(* of g is below 2^(30 * L) since it is reduced modulo p_521.                *)
(* ------------------------------------------------------------------------- *)

let HINV_VAL_JOIN9 = prove
 (`!g0 g1 g2 g3 g4 g5 g6 g7 g8:int64.
     val(word_join g8
          (word_join
            (word_join (word_join g7 g6:int128)
             (word_join g5 g4:int128):256 word)
            (word_join (word_join g3 g2:int128)
             (word_join g1 g0:int128):256 word)
           :512 word):576 word) =
     bignum_of_wordlist [g0;g1;g2;g3;g4;g5;g6;g7;g8]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV HINV_VAL_JOIN_CONV)) THEN
  ARITH_TAC);;

let hinv_init_gtm9 =
  `word_join (g_8:int64)
    (word_join
      (word_join (word_join (g_7:int64) (g_6:int64):int128)
                 (word_join (g_5:int64) (g_4:int64):int128):256 word)
      (word_join (word_join (g_3:int64) (g_2:int64):int128)
                 (word_join (g_1:int64) (g_0:int64):int128):256 word)
     :512 word) : (576)word`;;

let HINV_INIT_FG_FACTS_BOUNDED L qexprs cnum gtm bth =
  let climbs = hinv_limbs_of cnum L in
  let lanes0 = HINV_INIT_LANES qexprs climbs gtm in
  let lanes = lanes0 @ map (CONV_RULE(LAND_CONV HINV_SUBWORD_CONV)) lanes0 in
  let qs = mk_list(qexprs,`:int128`) in
  let lt = mk_small_numeral L in
  let normtm = list_mk_comb(`hinv_norm`,[lt; qs]) in
  let normth = prove(normtm,
    CONV_TAC HINV_NORM_CONV THEN REWRITE_TAC lanes THEN
    REWRITE_TAC[HINV_IVAL_SUBWORD30; INT_POS; INT_OF_NUM_LE; HINV_MOD30_LE] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV) in
  let v0tm = mk_eq(list_mk_comb(`hinv_val`,[lt; qs; `0`]),
                   mk_comb(`(&):num->int`, mk_numeral cnum)) in
  let v0th = prove(v0tm,
    CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN REWRITE_TAC lanes THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV) in
  let vg =
    mk_comb(mk_const("val",[hd(snd(dest_type(type_of gtm))),`:N`]),gtm) in
  let v1tm = mk_eq(list_mk_comb(`hinv_val`,[lt; qs; `1`]),
                   mk_comb(`(&):num->int`, vg)) in
  let v1th = MP (prove(mk_imp(concl bth,v1tm),
    DISCH_TAC THEN
    CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN REWRITE_TAC lanes THEN
    REWRITE_TAC[HINV_IVAL_SUBWORD30] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD;
                INT_OF_NUM_EQ] THEN
    MP_TAC(SPECL [vg; mk_small_numeral(L-1)] HINV_DIGITSUM30) THEN
    CONV_TAC(LAND_CONV(LAND_CONV EXPAND_NSUM_CONV)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(DEPTH_CONV BETA_CONV))) THEN
    SUBGOAL_THEN (mk_eq(mk_binop `(MOD)` vg (mk_comb(`(EXP) 2`,
                   mk_binop `( * ):num->num->num` `30`
                    (mk_binop `(+):num->num->num` (mk_small_numeral(L-1))
                     `1`))), vg))
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]))
    bth in
  CONJ normth (CONJ v0th v1th);;

let HINV_INIT_FG521_TAC qregs pnum sv =
  let bt = mk_binop `(<):num->num->bool`
             (mk_comb(`val:(576)word->num`,hinv_init_gtm9)) `2 EXP 540` in
  SUBGOAL_THEN bt ASSUME_TAC THENL
   [REWRITE_TAC[HINV_VAL_JOIN9] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `n MOD p_521`)) THEN
    TRANS_TAC LTE_TRANS `p_521` THEN
    REWRITE_TAC[MOD_LT_EQ; p_521] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun bth -> if concl bth <> bt then NO_TAC else
    fun (asl,w as gl) ->
      let qexprs = map (fun q -> hinv_qval asl (mk_var(sv,`:armstate`))
                         (mk_const(q,[]))) qregs in
      ASSUME_TAC(HINV_INIT_FG_FACTS_BOUNDED 18 qexprs pnum hinv_init_gtm9 bth)
        gl);;

(* ------------------------------------------------------------------------- *)
(* Packing of the l signed radix-2^30 limbs of the final u into l/2 64-bit   *)
(* words when the top limb straddles two words (l = 18): the words 0 to      *)
(* l/2 - 2 hold limbs 0 to l - 2 as in HINV_PACK_RULE, the low bits of the   *)
(* sign-extended top limb are or-ed into the top of word l/2 - 2 and the top *)
(* word is that limb shifted right arithmetically.                           *)
(* ------------------------------------------------------------------------- *)

let HINV_PACK_WORD_OR_SHL = prove
 (`!(a:int64) (t:int64) k.
     k < 64 /\ val a < 2 EXP k
     ==> val(word_or a (word_shl t k)) =
         val a + 2 EXP k * val t MOD 2 EXP (64 - k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_and (a:int64) (word_shl t k) = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_SHL; BIT_WORD_0;
                DIMINDEX_64] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k:num <= i` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BIT_VAL; DE_MORGAN_THM] THEN DISJ1_TAC THEN
    SUBGOAL_THEN `val(a:int64) DIV 2 EXP i = 0` SUBST1_TAC THENL
     [SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
      TRANS_TAC LTE_TRANS `2 EXP k` THEN
      ASM_REWRITE_TAC[LE_EXP; ARITH_EQ];
      REWRITE_TAC[ODD]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_OR_DISJOINT; VAL_WORD_SHL; DIMINDEX_64] THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP k * 2 EXP (64 - k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MULT2] THEN ARITH_TAC]);;

let HINV_PACK_COMPACT_RULE l =
  let ws = hinv_pack_wvars l and nw = l / 2 and num = mk_small_numeral in
  let fty n = mk_finty(Num.num_of_int n) in
  let zx i = mk_comb(`word_zx:int32->int64`, el i ws) in
  let ushr t n = list_mk_comb(`word_ushr:int64->num->int64`,[t; num n])
  and shl t n = list_mk_comb(`word_shl:int64->num->int64`,[t; num n])
  and orr a b = list_mk_comb(`word_or:int64->int64->int64`,[a; b]) in
  let full j = orr (orr (ushr (zx(2*j)) (4*j)) (shl (zx(2*j+1)) (30-4*j)))
                   (shl (zx(2*j+2)) (60-4*j)) in
  let fulls = map full (0--(nw-2)) in
  let sh = 30 * (l - 1) - 64 * (nw - 2) in
  let wt = el (l-1) ws in
  let t = subst [wt,`w:int32`]
   `word_sxfrom 31 (word_subword (word_zx (w:int32):int64) (0,32):int64)` in
  let ftop = last fulls in
  let wtop = orr ftop (shl t sh)
  and whi = list_mk_comb(`word_ishr:int64->num->int64`,[t; num(64 - sh)]) in
  let join (a,m) b =
    list_mk_comb(mk_const("word_join",
                          [fty m,`:M`; fty 64,`:N`; fty(m+64),`:P`]),
                 [a; b]),m+64 in
  let j = fst(rev_itlist (fun b acc -> join acc b) (rev(butlast fulls))
                         (ftop,64)) in
  let jn = fty(64 * (nw - 1)) in
  let hyps = hinv_pack_hyps l in
  let lanes = map (fun k ->
    let sub = list_mk_comb(mk_const("word_subword",[jn,`:M`; `:32`,`:N`]),
                           [j; mk_pair(num(30*k),`30`)]) in
    BITBLAST_RULE(mk_imp(hyps, mk_eq(sub, el k ws)))) (0--(l-2)) in
  let topth = BITBLAST_RULE(mk_imp(hyps,
    mk_eq(list_mk_comb(mk_const("word_ushr",[jn,`:N`]),[j; num(30*(l-1))]),
          mk_comb(mk_const("word",[jn,`:N`]),`0`)))) in
  let vj = mk_comb(mk_const("val",[jn,`:N`]),j) in
  let vw k = mk_comb(`val:int32->num`, el k ws) in
  let vsum = end_itlist (fun a b -> mk_binop `(+):num->num->num` a b)
   (map (fun k -> if k = 0 then vw 0 else
           mk_binop `( * ):num->num->num`
            (mk_binop `(EXP):num->num->num` `2` (num(30*k))) (vw k))
        (0--(l-2))) in
  let valj = prove
   (mk_imp(hyps, mk_eq(vj, vsum)),
    DISCH_TAC THEN
    MP_TAC(MP topth (ASSUME hyps)) THEN
    DISCH_THEN(MP_TAC o AP_TERM (mk_const("val",[jn,`:N`]))) THEN
    REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_0] THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [vj; num(l-2)] HINV_DIGITSUM30) THEN
    CONV_TAC(LAND_CONV(LAND_CONV EXPAND_NSUM_CONV)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(DEPTH_CONV BETA_CONV))) THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    MAP_EVERY (fun th ->
      let th' = CONV_RULE NUM_REDUCE_CONV
        (REWRITE_RULE[VAL_WORD_SUBWORD; DIMINDEX_32]
          (AP_TERM `val:int32->num` (MP th (ASSUME hyps)))) in
      REWRITE_TAC[th']) lanes THEN
    POP_ASSUM MP_TAC THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC) in
  (* the top full word is below 2^sh, so the or adds the shifted limb *)
  let ftopb = BITBLAST_RULE(mk_imp(hyps,
    mk_eq(ushr ftop sh, `word 0:int64`))) in
  let ftoplt = prove
   (mk_imp(hyps, mk_binop `(<):num->num->bool`
                   (mk_comb(`val:int64->num`, ftop))
                   (mk_binop `(EXP):num->num->num` `2` (num sh))),
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num` o MP ftopb) THEN
    REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_0] THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ]) in
  let tsx = BITBLAST_RULE(subst [wt,`w:int32`]
   `word_sxfrom 31 (word_subword (word_zx (w:int32):int64) (0,32):int64) =
    word_sx w`) in
  let ip k = mk_binop `(pow):int->num->int` `&2:int` (num k) in
  let ml a b = mk_binop `( * ):int->int->int` a b
  and ad a b = mk_binop `(+):int->int->int` a b in
  let iv w = mk_comb(`(&):num->int`, mk_comb(`val:int64->num`, w))
  and iw k = mk_comb(`(&):num->int`, vw k) in
  let words = butlast fulls @ [wtop] in
  let lhs = end_itlist ad
   (map (fun i -> if i = 0 then iv (el 0 words)
                  else ml (ip(64*i)) (iv (el i words)))
        (0--(nw-2)) @
    [ml (ip(64*(nw-1))) (mk_comb(`ival:int64->int`, whi))])
  and rhs = end_itlist ad
   (map (fun k -> if k = 0 then iw 0 else ml (ip(30*k)) (iw k)) (0--(l-2)) @
    [ml (ip(30*(l-1))) (mk_comb(`ival:int32->int`, wt))]) in
  prove
   (mk_imp(hyps, mk_eq(lhs, rhs)),
    DISCH_TAC THEN
    MP_TAC(MP (SPECL [ftop; t; num sh] HINV_PACK_WORD_OR_SHL)
              (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` (num sh) `64`)))
                    (MP ftoplt (ASSUME hyps)))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tsx; IVAL_WORD_ISHR] THEN
    SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    MP_TAC(MP valj (ASSUME hyps)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(TOP_DEPTH_CONV HINV_VAL_JOIN_CONV))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    let mm = mk_small_numeral(1 lsl (64 - sh)) in
    let im = mk_comb(`(&):num->int`, mm) in
    SUBGOAL_THEN
     (subst [wt,`w:int32`; mm,`m:num`; im,`im:int`]
       `&(val(word_sx (w:int32):int64) MOD m):int = ival w rem im`)
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
      REWRITE_TAC[INT_REM_EQ] THEN
      MP_TAC(ISPEC (subst [wt,`w:int32`] `word_sx (w:int32):int64`)
                   IVAL_VAL_CONG) THEN
      SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `(m:int) divides n ==> (a == b) (mod n) ==> (b == a) (mod m)`) THEN
      REWRITE_TAC[int_divides] THEN EXISTS_TAC (ip sh) THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[INT_REDUCE_CONV (ip(64-sh))] THEN
    MP_TAC(SPECL [mk_comb(`ival:int32->int`, wt); im] INT_DIVISION_SIMP) THEN
    INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The splitting of 9-word numbers at bit 521.                               *)
(* ------------------------------------------------------------------------- *)

let HINV_SPLIT521 = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7 x8:int64.
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8] DIV 2 EXP 521 =
     val(word_ushr x8 9) /\
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;x8] MOD 2 EXP 521 =
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7;word_and x8 (word 511)]`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[VAL_WORD_USHR];
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; ADD_CLAUSES] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ADD_CLAUSES] THEN ARITH_TAC]);;

(* Folding a 9-word number at bit 521 gives a value below 2 * p_521.       *)

let HINV_FOLD521_LT = prove
 (`!x. x < 2 EXP 576 ==> x MOD 2 EXP 521 + x DIV 2 EXP 521 < 2 * p_521`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 521`] MOD_LT_EQ) THEN
  SUBGOAL_THEN `x DIV 2 EXP 521 < 2 EXP 55` MP_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[p_521; EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC]);;

(* Folding at bit 521 keeps the value modulo p_521.                        *)

let HINV_FOLD521_CONG = prove
 (`!x. (x MOD 2 EXP 521 + x DIV 2 EXP 521) MOD p_521 = x MOD p_521`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
   [ARITH_RULE `x = 2 EXP 521 * x DIV 2 EXP 521 + x MOD 2 EXP 521`] THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(e == 1) (mod p) ==> (l + h == e * h + l) (mod p)`) THEN
  REWRITE_TAC[p_521; CONG] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The batch of 30 divsteps in the main loop.                                *)
(* ------------------------------------------------------------------------- *)

let hb_pnum = `&6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151:int`;;

let hb_goal = subst [hb_pnum,`p:int`]
 `!d f g finv gm q0 q1 q2 q3 q4 q5 q6 q7 q16 q17 q18 q19 q20 q21 q22 q23 q24
  q25 nb B pc stackpointer.
     nb <= 30 /\ d rem &2 = &1 /\ abs(d) < &2 pow 61 /\ f rem &2 = &1 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3496) (stackpointer,32) /\
     hinv_norm 18 [q0;q1;q2;q3;q4;q5;q6;q7;q16] /\
     hinv_val 18 [q0;q1;q2;q3;q4;q5;q6;q7;q16] 0 = f /\
     hinv_val 18 [q0;q1;q2;q3;q4;q5;q6;q7;q16] 1 = g /\
     abs(f) <= &2 pow 521 /\ abs(g) <= &2 pow 521 /\
     hinv_norm 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] /\
     abs(hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0) <= B /\
     abs(hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) <= B /\
     B + p <= &2 pow 540 /\
     finv < 2 EXP 32 /\
     (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
     gm < 2 EXP 32 /\
     (&gm == g div &2 pow 30 - g rem &2 pow 30 * &finv * f div &2 pow 30)
     (mod (&2 pow 30))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
               read PC s = word(pc + 0x248) /\
               read SP s = stackpointer /\
               read X19 s = word 1073741824 /\
               read X1 s = iword(divstep_cw nb (d,f,g)) /\
               read X4 s = iword(divstep_hw nb (d,f,g)) /\
               read X5 s = iword(divstep_gw nb (d,f,g)) /\
               read X2 s = word finv /\
               read X3 s = iword(g rem &2 pow 30) /\
               read X22 s = word gm /\
               read (memory :> bytes128 stackpointer) s = q0 /\
               read (memory :> bytes128 (word_add stackpointer (word 16))) s =
               q1 /\
               read Q0 s = q0 /\ read Q1 s = q1 /\ read Q2 s = q2 /\
               read Q3 s = q3 /\ read Q4 s = q4 /\ read Q5 s = q5 /\
               read Q6 s = q6 /\ read Q7 s = q7 /\ read Q16 s = q16 /\
               read Q17 s = q17 /\ read Q18 s = q18 /\ read Q19 s = q19 /\
               read Q20 s = q20 /\ read Q21 s = q21 /\ read Q22 s = q22 /\
               read Q23 s = q23 /\ read Q24 s = q24 /\ read Q25 s = q25)
          (\s. read PC s = word(pc + 0xa24) /\
               (let d' = divstep_d nb (d,f,g)
                and f' = divstep_f nb (d,f,g)
                and g' = divstep_g nb (d,f,g) in
                read X1 s = iword(divstep_cw 30 (d',f',g')) /\
                read X4 s = iword(divstep_hw 30 (d',f',g')) /\
                read X5 s = iword(divstep_gw 30 (d',f',g')) /\
                read X3 s = iword(g' rem &2 pow 30) /\
                (?finv'. read X2 s = word finv' /\ finv' < 2 EXP 32 /\
                         (f' rem &2 pow 30 * &finv' == &1)
                         (mod (&2 pow 32)) /\
                         ?gm'. read X22 s = word gm' /\ gm' < 2 EXP 32 /\
                               (&gm' == g' div &2 pow 30 -
                                        g' rem &2 pow 30 * &finv' *
                                        f' div &2 pow 30)
                               (mod (&2 pow 30))) /\
                hinv_norm 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                              read Q4 s; read Q5 s; read Q6 s; read Q7 s;
                              read Q16 s] /\
                hinv_val 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s; read Q5 s; read Q6 s; read Q7 s;
                             read Q16 s] 0 = f' /\
                hinv_val 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s; read Q5 s; read Q6 s; read Q7 s;
                             read Q16 s] 1 = g' /\
                read (memory :> bytes128 stackpointer) s = read Q0 s /\
                read (memory :> bytes128 (word_add stackpointer (word 16))) s =
                read Q1 s) /\
               hinv_norm 18 [read Q17 s; read Q18 s; read Q19 s; read Q20 s;
                             read Q21 s; read Q22 s; read Q23 s; read Q24 s;
                             read Q25 s] /\
               (let M = divstep_mat nb (d,f,g) in
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 18 [read Q17 s; read Q18 s;
                                               read Q19 s; read Q20 s;
                                               read Q21 s; read Q22 s;
                                               read Q23 s; read Q24 s;
                                               read Q25 s] 0 =
                      &2 pow (30 - nb) *
                      (M$1$1 * hinv_val 18
                       [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0 +
                       M$1$2 * hinv_val 18
                         [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) +
                      mu * p) /\
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 18 [read Q17 s; read Q18 s;
                                               read Q19 s; read Q20 s;
                                               read Q21 s; read Q22 s;
                                               read Q23 s; read Q24 s;
                                               read Q25 s] 1 =
                      &2 pow (30 - nb) *
                      (M$2$1 * hinv_val 18
                       [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0 +
                       M$2$2 * hinv_val 18
                         [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) +
                      mu * p)))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`;;

let hb_start = 0x248 and hb_end = 0xa24;;
let hb_total,hb_cls = hinv_tables CORE_INV_P521_EXEC 0x220 hb_start hb_end;;

let HINV_BATCH_P521 = time prove
 (hb_goal,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (1--14) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] HINV_HO_ASR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> HINV_GPR_NORM_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`; `finv:num`; `gm:num`]
     HINV_HO_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [c1;c2;c3;c4;c5;c6;c7] ->
       HINV_GPR_RULE_TAC(REWRITE_RULE [c2; c4; c5; c6; c7]) THEN
       HINV_GPR_RULE_TAC(REWRITE_RULE [c3]) THEN
       ASSUME_TAC c1 THEN ASSUME_TAC c3
   | _ -> failwith "HINV_HO_STATE") THEN
  SUBGOAL_THEN `divstep_d nb (d,f,g) rem &2 = &1 /\
                divstep_f nb (d,f,g) rem &2 = &1 /\
                abs(divstep_d nb (d,f,g)) < &2 pow 62` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[DIVSTEP_D_PARITY; DIVSTEP_F_ODD] THEN
   MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
   UNDISCH_TAC `abs(d:int) < &2 pow 61` THEN UNDISCH_TAC `nb <= 30` THEN
   REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] HINV_SCALED_MAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$1) +
    abs(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2) <= &2 pow 30 /\
    abs(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$1) +
    abs(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2) <= &2 pow 30`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(SPECL [`nb:num`; `(d,f,g):int#int#int`] DIVSTEP_MAT_ABS_BOUNDS) THEN
   REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM;
               GSYM INT_ADD_LDISTRIB] THEN
   SUBGOAL_THEN `(&2:int) pow 30 = &2 pow (30 - nb) * &2 pow nb`
     SUBST1_TAC THENL
    [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
   SIMP_TAC[INT_LE_LMUL_EQ; INT_LT_POW2]; ALL_TAC] THEN
  HINV_ABBREV_TAC `dn = divstep_d nb (d,f,g)` THEN
  HINV_ABBREV_TAC `fn = divstep_f nb (d,f,g)` THEN
  HINV_ABBREV_TAC `gn = divstep_g nb (d,f,g)` THEN
  HINV_ABBREV_TAC `su = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$1` THEN
  HINV_ABBREV_TAC `sv = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2` THEN
  HINV_ABBREV_TAC `sq = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$1` THEN
  HINV_ABBREV_TAC `sr = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2` THEN
  HINV_ABBREV_TAC `fl = divstep_f nb (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  HINV_ABBREV_TAC `gl = divstep_g nb (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  HINV_ABBREV_TAC `tt = divstep_hw nb (d,f,g) * &2 pow 1 + sv * &gm` THEN
  HINV_ABBREV_TAC `uu = divstep_gw nb (d,f,g) + sr * &gm` THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 1 15 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (24--26) THEN
  SUBGOAL_THEN `(tt rem &2 pow 30) rem &2 = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC HINV_EVEN_PRED THEN EXISTS_TAC `fn rem &2 pow 30` THEN
    ASM_SIMP_TAC[HINV_REM30_ODD]; ALL_TAC] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_ZX_IWORD_64_32; HINV_AND_M30_32;
     HINV_ZX_IWORD_32_64; INT_REM_REM_POW_MIN; HINV_MIN_RULES]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [MP (SPEC `tt rem &2 pow 30` HINV_ORR_1_32)
     (ASSUME `(tt rem &2 pow 30) rem &2 = &0`)]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE
    [ASSUME `tt rem &2 pow 30 + &1 = fn rem &2 pow 30`;
     ASSUME `uu rem &2 pow 30 = gn rem &2 pow 30`]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE
    [HINV_ZX_IWORD_32_64; INT_REM_REM_POW_MIN; HINV_MIN_RULES]) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 2 27 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (36--38) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 3 39 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (48--50) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 4 51 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (60--62) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  MP_TAC(SPEC `fn:int` HINV_NEWTON_X12) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fi:num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 5 63 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (72--74) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_REC_RULES) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [INT_ARITH `&1073741824:int = &2 pow 30`]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB]) THEN
  MP_TAC(SPECL [`su:int`; `sv:int`; `f rem &2 pow 30`;
                `g rem &2 pow 30`; `fl:int`;
                `&finv:int`] HINV_RECOVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `&2 pow 30 * fl:int = fl * &2 pow 30`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th]))
    ASSUME_TAC) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 6 75 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (84--86) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_REC_RULES) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [INT_ARITH `&1073741824:int = &2 pow 30`]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB]) THEN
  MP_TAC(SPECL [`sq:int`; `sr:int`; `f rem &2 pow 30`;
                `g rem &2 pow 30`; `gl:int`;
                `&finv:int`] HINV_RECOVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `&2 pow 30 * gl:int = gl * &2 pow 30`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th]))
    ASSUME_TAC) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 7 87 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (96--98) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_ZX_IWORD_64_32]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_PACK_JOIN1; HINV_PACK_JOIN2]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_ZX_IWORD_64_32]) THEN
  SUBGOAL_THEN `ival(iword sv:int32) = sv /\ ival(iword sr:int32) = sr`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HINV_IVAL_IWORD_32 THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  HINV_ABBREV_TAC `hu = iword su:int32` THEN
  HINV_ABBREV_TAC `hq = iword sq:int32` THEN
  HINV_ABBREV_TAC `hv = iword sv:int32` THEN
  HINV_ABBREV_TAC `hr = iword sr:int32` THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P521_EXEC hinv_dfg 8 99 THEN
  HNEON_STEP_TAC CORE_INV_P521_EXEC 108 THEN
  HNEON_STEP_TAC CORE_INV_P521_EXEC 109 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC [110] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_SXTW_ZX]) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [MATCH_MP HINV_SX_IVAL (ASSUME `ival(hu:int32) = su`)]) THEN
  HNEON_PREP_TAC 18 [`[q0:int128;q1;q2;q3;q4;q5;q6;q7;q16]`;
                     `[q17:int128;q18;q19;q20;q21;q22;q23;q24;q25]`] [] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     CONV_RULE(READ_MEMORY_SPLIT_CONV 2 THENC HINV_SUBWORD_CONV) o
     check (fun th -> let c = concl th in is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes128",_),_))),_) -> true
        | _ -> false)))) THEN
  HINV_STEPS_TAC CORE_INV_P521_EXEC hb_cls hinv_dfg
   [121,HINV_LOW60_HOOK_TAC; 140,HINV_LOW60_HOOK_TAC; 142,HINV_LOW60_HOOK_TAC;
    161,HINV_LOW60_HOOK_TAC; 162,HINV_LOW60_HOOK_TAC; 181,HINV_SXTW_HOOK_TAC;
    200,HINV_LOW60_HOOK_TAC; 202,HINV_LOW60_HOOK_TAC; 221,HINV_LOW60_HOOK_TAC;
    240,HINV_LOW60_HOOK_TAC; 241,HINV_LOW60_HOOK_TAC] 111 259 THEN
  HINV_STEPS_TAC CORE_INV_P521_EXEC hb_cls hinv_dfg [262,HINV_REC_HOOK_TAC]
    260 262 THEN
  HINV_VAL_IVAL_TAC THEN
  SUBGOAL_THEN (subst [hinv_zf,`zf:int`; hinv_zg,`zg:int`]
    `(zf:int == fn) (mod (&2 pow 60)) /\ (zg:int == gn) (mod (&2 pow 60))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN HINV_LOW60_TAC [`q0:int128`; `q1:int128`; `q2:int128`;
                                  `q3:int128`; `q4:int128`; `q5:int128`;
                                  `q6:int128`; `q7:int128`; `q16:int128`];
                                  ALL_TAC] THEN
  MP_TAC(SPECL [hinv_zf; hinv_zg; `fn:int`; `gn:int`; `fi:num`] HINV_GAMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm':num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_STEPS_TAC CORE_INV_P521_EXEC hb_cls hinv_dfg [281,HINV_X23_HOOK_TAC]
    263 281 THEN
  HINV_STEPS_TAC CORE_INV_P521_EXEC hb_cls hinv_dfg [] 282 503 THEN
  HNEON_MAT_PREP_TAC 521
    (`[q0:int128;q1;q2;q3;q4;q5;q6;q7;q16]`,`[q17:int128;q18;q19;q20;q21;q22;
                                              q23;q24;q25]`)
    (`hu:int32`,`hv:int32`,`hq:int32`,`hr:int32`) (`fn:int`,`gn:int`) THEN
  ENSURES_FINAL_STATE_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[HINV_HVAL_MUL_SYM; HINV_SCALE_ROW] THEN
  REWRITE_TAC(map ASSUME
   [`&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$1 = su`;
    `&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2 = sv`;
    `&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$1 = sq`;
    `&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2 = sr`]) THEN
  REWRITE_TAC(map (GSYM o ASSUME)
   [`ival(hu:int32) = su`; `ival(hv:int32) = sv`;
    `ival(hq:int32) = sq`; `ival(hr:int32) = sr`]) THEN
  HNEON_FINISH_TAC ["Q0";"Q1";"Q2";"Q3";"Q4";"Q5";"Q6";"Q7";"Q16"]
    ["Q17";"Q18";"Q19";"Q20";"Q21";"Q22";"Q23";"Q24";"Q25"]
    `[q0:int128;q1;q2;q3;q4;q5;q6;q7;q16]`
      `[q17:int128;q18;q19;q20;q21;q22;q23;q24;q25]`
    (`hu:int32`,`hv:int32`,`hq:int32`,`hr:int32`) (`fn:int`,`gn:int`)
    `B:int` hb_pnum THEN
  EXISTS_TAC `fi:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant and one iteration of the loop.                         *)
(* ------------------------------------------------------------------------- *)

(* The loop invariant at the head of iteration i (0 <= i <= 40): the    *)
(* NEON registers have the state after k steps and the GPRs a further nb.  *)
let hinv_inv_p521 = `\i s.
   read SP s = stackpointer /\
   read X20 s = z /\
   read X21 s = word(40 - i) /\
   read X19 s = word 1073741824 /\
   (let nb = if i = 0 then 1 else 30
    and k = if i = 0 then 0 else 30 * i - 29 in
    let d = divstep_d k (&1,&p_521,&n rem &p_521)
    and f = divstep_f k (&1,&p_521,&n rem &p_521)
    and g = divstep_g k (&1,&p_521,&n rem &p_521) in
    read X1 s = iword(divstep_cw nb (d,f,g)) /\
    read X4 s = iword(divstep_hw nb (d,f,g)) /\
    read X5 s = iword(divstep_gw nb (d,f,g)) /\
    read X3 s = iword(g rem &2 pow 30) /\
    (?finv. read X2 s = word finv /\ finv < 2 EXP 32 /\
            (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
            ?gm. read X22 s = word gm /\ gm < 2 EXP 32 /\
                 (&gm == g div &2 pow 30 -
                         g rem &2 pow 30 * &finv * f div &2 pow 30)
                 (mod (&2 pow 30))) /\
    hinv_norm 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                  read Q5 s; read Q6 s; read Q7 s; read Q16 s] /\
    hinv_val 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                 read Q5 s; read Q6 s; read Q7 s; read Q16 s] 0 = f /\
    hinv_val 18 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                 read Q5 s; read Q6 s; read Q7 s; read Q16 s] 1 = g /\
    read (memory :> bytes128 stackpointer) s = read Q0 s /\
    read (memory :> bytes128 (word_add stackpointer (word 16))) s =
    read Q1 s /\
    hinv_norm 18 [read Q17 s; read Q18 s; read Q19 s; read Q20 s; read Q21 s;
                  read Q22 s; read Q23 s; read Q24 s; read Q25 s] /\
    (&v0 * f == &n * hinv_val 18 [read Q17 s; read Q18 s; read Q19 s;
                                  read Q20 s; read Q21 s; read Q22 s;
                                  read Q23 s; read Q24 s;
                                  read Q25 s] 0) (mod &p_521) /\
    (&v0 * g == &n * hinv_val 18 [read Q17 s; read Q18 s; read Q19 s;
                                  read Q20 s; read Q21 s; read Q22 s;
                                  read Q23 s; read Q24 s;
                                  read Q25 s] 1) (mod &p_521) /\
    abs(hinv_val 18 [read Q17 s; read Q18 s; read Q19 s; read Q20 s;
                     read Q21 s; read Q22 s; read Q23 s; read Q24 s;
                     read Q25 s] 0) <= &(i + 1) * &p_521 /\
    abs(hinv_val 18 [read Q17 s; read Q18 s; read Q19 s; read Q20 s;
                     read Q21 s; read Q22 s; read Q23 s; read Q24 s;
                     read Q25 s] 1) <= &(i + 1) * &p_521 /\
    (p_521 divides n
     ==> &p_521 divides hinv_val 18 [read Q17 s; read Q18 s; read Q19 s;
                                     read Q20 s; read Q21 s; read Q22 s;
                                     read Q23 s; read Q24 s; read Q25 s] 0))`;;

let hinv_loop_goal = list_mk_forall
 ([`i:num`; `n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p521,`invp:num->armstate->bool`]
 `i < 40 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3496) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
               read PC s = word(pc + 0x248) /\ invp i s)
          (\s. read PC s = word(pc + 0xa28) /\ invp (i + 1) s /\
               (read ZF s <=> i + 1 = 40))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`);;

let HINV_LOOP_P521 = time prove
 (hinv_loop_goal,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
    `q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q5:int128`,`read Q5`;
    `q6:int128`,`read Q6`; `q7:int128`,`read Q7`; `q16:int128`,`read Q16`;
    `q17:int128`,`read Q17`; `q18:int128`,`read Q18`; `q19:int128`,`read Q19`;
    `q20:int128`,`read Q20`; `q21:int128`,`read Q21`; `q22:int128`,`read Q22`;
    `q23:int128`,`read Q23`; `q24:int128`,`read Q24`;
    `q25:int128`,`read Q25`] THEN
  ABBREV_TAC `t = (&1:int,&p_521:int,&n rem &p_521:int)` THEN
  ABBREV_TAC `nb = if i = 0 then 1 else 30` THEN
  ABBREV_TAC `k = if i = 0 then 0 else 30 * i - 29` THEN
  SUBGOAL_THEN `nb <= 30 /\ nb + k = 30 * (i + 1) - 29 /\ k <= 1171`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nb"; "k"] THEN UNDISCH_TAC `i < 40` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_d (30 * (i + 1) - 29) t /\
    divstep_f nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_f (30 * (i + 1) - 29) t /\
    divstep_g nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_g (30 * (i + 1) - 29) t`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVSTEP_DFG_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d k t rem &2 = &1 /\
    abs(divstep_d k t) < &2 pow 61 /\
    divstep_f k t rem &2 = &1 /\
    abs(divstep_f k t) <= &2 pow 521 /\
    abs(divstep_g k t) <= &2 pow 521 /\
    (p_521 divides n ==> divstep_g k t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[HINV_DFG_BOUNDS_P521] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`k:num`; `&1:int`; `&p_521:int`; `&n rem &p_521:int`]
        DIVSTEP_D_BOUND) THEN
      SUBGOAL_THEN `&k:int <= &1171` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_521] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = divstep_d (30 * (i + 1) - 29) t` THEN
  ABBREV_TAC `f1 = divstep_f (30 * (i + 1) - 29) t` THEN
  ABBREV_TAC `g1 = divstep_g (30 * (i + 1) - 29) t` THEN
  ABBREV_TAC `d0 = divstep_d k t` THEN
  ABBREV_TAC `f0 = divstep_f k t` THEN
  ABBREV_TAC `g0 = divstep_g k t` THEN
  SUBGOAL_THEN
   `divstep_mat nb (d0,f0,g0)$1$1 * f0 + divstep_mat nb (d0,f0,g0)$1$2 * g0 =
    &2 pow nb * f1 /\
    divstep_mat nb (d0,f0,g0)$2$1 * f0 + divstep_mat nb (d0,f0,g0)$2$2 * g0 =
    &2 pow nb * g1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `nb:num`] DIVSTEP_MAT) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul; DIMINDEX_2;
             LAMBDA_BETA; ISUM_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`nb:num`; `(d0:int,f0:int,g0:int)`] DIVSTEP_MAT_ABS_BOUNDS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 pow (30 - nb) * (abs(divstep_mat nb (d0,f0,g0)$1$1) +
                        abs(divstep_mat nb (d0,f0,g0)$1$2)) <= &2 pow 30 /\
    &2 pow (30 - nb) * (abs(divstep_mat nb (d0,f0,g0)$2$1) +
                        abs(divstep_mat nb (d0,f0,g0)$2$2)) <= &2 pow 30`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HINV_SCALED_ABS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The batch body, then the subs ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `finv:num`; `gm:num`;
                `q0:int128`; `q1:int128`; `q2:int128`; `q3:int128`;
                `q4:int128`; `q5:int128`; `q6:int128`; `q7:int128`;
                `q16:int128`;
                `q17:int128`; `q18:int128`; `q19:int128`; `q20:int128`;
                `q21:int128`; `q22:int128`; `q23:int128`; `q24:int128`;
                `q25:int128`; `nb:num`; `&(i + 1) * &p_521:int`; `pc:num`;
                `stackpointer:int64`] HINV_BATCH_P521) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ASSUME `divstep_d nb (d0,f0,g0) = d1`;
              ASSUME `divstep_f nb (d0,f0,g0) = f1`;
              ASSUME `divstep_g nb (d0,f0,g0) = g1`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[p_521; INT_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `i < 40` THEN ARITH_TAC;
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s1"] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl))) THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC [2] THEN
  SUBGOAL_THEN `word_sub (word (40 - i)) (word 1):int64 = word(40 - (i + 1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `40 - (i + 1) = (40 - i) - 1`] THEN
    GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 40 ==> 1 <= 40 - i`];
    ALL_TAC] THEN
  VAL_INT64_TAC `40 - (i + 1)` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The invariant for i + 1 ***)

  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_521]) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `finv':num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
      `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
      `divstep_mat nb (d0,f0,g0)$1$1`;
      `divstep_mat nb (d0,f0,g0)$1$2`; `nb:num`; `mu:int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P521];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
      `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
      `divstep_mat nb (d0,f0,g0)$2$1`;
      `divstep_mat nb (d0,f0,g0)$2$2`; `nb:num`; `mu':int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P521];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_521 + &p_521:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
        `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
        `divstep_mat nb (d0,f0,g0)$1$1`;
        `divstep_mat nb (d0,f0,g0)$1$2`; `(&2:int) pow (30 - nb)`;
        `mu:int`] THEN
      ASM_SIMP_TAC[INT_POS; INT_POW_LE];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_521 + &p_521:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
        `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
        `divstep_mat nb (d0,f0,g0)$2$1`;
        `divstep_mat nb (d0,f0,g0)$2$2`; `(&2:int) pow (30 - nb)`;
        `mu':int`] THEN
      ASM_SIMP_TAC[INT_POS; INT_POW_LE];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `divstep_mat nb (d0,f0,g0)$1$2 = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_imp(concl th) && rand(concl th) = `(g0:int) = &0`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HINV_UV_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
      `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
      `divstep_mat nb (d0,f0,g0)$1$1`;
      `(&2:int) pow (30 - nb)`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_P521];
    UNDISCH_TAC `i < 40` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The initialization and the first batch.                                   *)
(* ------------------------------------------------------------------------- *)

let hinv_init_goal = list_mk_forall
 ([`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`],
  subst [subst [`1`,`v0:num`] hinv_inv_p521,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3496) (stackpointer,144)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
            read PC s = word pc /\
            read SP s = stackpointer /\
            C_ARGUMENTS [z; x] s /\
            bignum_from_memory (x,9) s = n)
       (\s. read PC s = word(pc + 0x248) /\ invp 0 s)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17; X19; X20; X21;
                   X22] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                   Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
        MAYCHANGE [memory :> bytes(stackpointer,144)])`);;

let hinv_init_pnum = num_of_string
  "6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151";;

let hinv_init_cls = snd(hinv_tables CORE_INV_P521_EXEC 0x220 0 0x248);;

let HINV_INIT_P521 = time prove
 (hinv_init_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[SUB_0; ADD_CLAUSES; CONJUNCT1 DIVSTEP_D; CONJUNCT1 DIVSTEP_F;
              CONJUNCT1 DIVSTEP_G] THEN
  BIGNUM_TERMRANGE_TAC `9` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 9)) s0` THEN

  (*** Fold the bits from 521 up into the bottom, then reduce ***)

  ARM_STEPS_TAC CORE_INV_P521_EXEC (1--10) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P521_EXEC [11;12;13;14;15;16;17;18;19] (11--19) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
    [sum_s11;sum_s12;sum_s13;sum_s14;sum_s15;sum_s16;sum_s17;sum_s18;sum_s19] =
    bignum_of_wordlist [n_0;n_1;n_2;n_3;n_4;n_5;n_6;n_7;n_8] MOD 2 EXP 521 +
    bignum_of_wordlist [n_0;n_1;n_2;n_3;n_4;n_5;n_6;n_7;n_8] DIV 2 EXP 521`
  ASSUME_TAC THENL
   [REWRITE_TAC[HINV_SPLIT521] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist
      [sum_s11;sum_s12;sum_s13;sum_s14;sum_s15;sum_s16;sum_s17;sum_s18;sum_s19]
        + 2 EXP 576 * bitval carry_s19 =
      bignum_of_wordlist [n_0;n_1;n_2;n_3;n_4;n_5;n_6;n_7;
                          word_and (n_8:int64) (word 511)] +
      val(word_ushr (n_8:int64) 9)`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[VAL_WORD_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC
           `[n_0;n_1;n_2;n_3;n_4;n_5;n_6;n_7; word_and (n_8:int64) (word 511)]`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    SUBGOAL_THEN
     `bignum_of_wordlist [n_0;n_1;n_2;n_3;n_4;n_5;n_6;n_7;
                          word_and (n_8:int64) (word 511)] <
      2 EXP 521`
    MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL HINV_SPLIT521))] THEN
      REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`word_ushr (n_8:int64) 9`] VAL_BOUND_64) THEN
    REWRITE_TAC[VAL_WORD_USHR; LENGTH] THEN
    MP_TAC(ISPEC `n_8:int64` VAL_BOUND_64) THEN
    BOOL_CASES_TAC `carry_s19:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
    `nn =
     bignum_of_wordlist
       [sum_s11;sum_s12;sum_s13;sum_s14;sum_s15;sum_s16;sum_s17;sum_s18;
        sum_s19]` THEN
  SUBGOAL_THEN `nn < 2 * p_521 /\ n MOD p_521 = nn MOD p_521`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `nn:num`)) THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[HINV_FOLD521_CONG] THEN
    MATCH_MP_TAC HINV_FOLD521_LT THEN
    MP_TAC(SPEC `[n_0:int64;n_1;n_2;n_3;n_4;n_5;n_6;n_7;n_8]`
           BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN

  (*** Conditional subtraction of p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P521_EXEC [21;23;25;27;29;31;33;35;37] (20--46) THEN
  SUBGOAL_THEN
   `nn MOD p_521 =
    bignum_of_wordlist
     [if ~carry_s37 then sum_s21 else sum_s11;
      if ~carry_s37 then sum_s23 else sum_s12;
      if ~carry_s37 then sum_s25 else sum_s13;
      if ~carry_s37 then sum_s27 else sum_s14;
      if ~carry_s37 then sum_s29 else sum_s15;
      if ~carry_s37 then sum_s31 else sum_s16;
      if ~carry_s37 then sum_s33 else sum_s17;
      if ~carry_s37 then sum_s35 else sum_s18;
      if ~carry_s37 then sum_s37 else sum_s19]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 9`; `if nn < p_521 then &nn else &nn - &p_521:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `carry_s37 <=> nn < p_521` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
      EXPAND_TAC "nn" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_521;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "nn" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_521] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `nn MOD p_521`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `n MOD p_521`)) THEN
  DISCH_TAC THEN

  MAP_EVERY ABBREV_TAC
   [`g_0 = if ~carry_s37 then sum_s21 else sum_s11:int64`;
    `g_1 = if ~carry_s37 then sum_s23 else sum_s12:int64`;
    `g_2 = if ~carry_s37 then sum_s25 else sum_s13:int64`;
    `g_3 = if ~carry_s37 then sum_s27 else sum_s14:int64`;
    `g_4 = if ~carry_s37 then sum_s29 else sum_s15:int64`;
    `g_5 = if ~carry_s37 then sum_s31 else sum_s16:int64`;
    `g_6 = if ~carry_s37 then sum_s33 else sum_s17:int64`;
    `g_7 = if ~carry_s37 then sum_s35 else sum_s18:int64`;
    `g_8 = if ~carry_s37 then sum_s37 else sum_s19:int64`] THEN

  (*** Packing of the 30-bit limbs of f and g, and the setup ***)

  ARM_STEPS_TAC CORE_INV_P521_EXEC (47--110) THEN
  HINV_Q_FROM_64_TAC "s110" [0;16;32;48;64;80;96;112;128] THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (111--115) THEN
  HINV_INIT_FG521_TAC ["Q0";"Q1";"Q2";"Q3";"Q4";"Q5";"Q6";"Q7";"Q16"]
    hinv_init_pnum
    "s115" THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (116--136) THEN
  SUBGOAL_THEN `g_0:int64 = iword(&n rem &p_521)`
   (fun th -> HINV_GPR_RULE_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IWORD_BIGNUM_LOW]; ALL_TAC] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_AND_M30_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ORR_2E62]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32; HINV_USHR30_ZX]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_WORD_MULC_32]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_32_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32]) THEN
  MP_TAC(SPECL [`&n rem &p_521`;
                `(&n rem &p_521 rem &2 pow 30 * &1) rem &2 pow 32`;
                `&p_521:int`; `3221225471`; `1`] HINV_INIT_GAMMA) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_MOD_SELF] THEN
    REWRITE_TAC[p_521; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `read X1 s136 = iword(divstep_cw 0 (&1,&p_521,&n rem &p_521)) /\
    read X4 s136 = iword(divstep_hw 0 (&1,&p_521,&n rem &p_521)) /\
    read X5 s136 = iword(divstep_gw 0 (&1,&p_521,&n rem &p_521))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 DIVSTEP_CW; CONJUNCT1 DIVSTEP_HW;
                    CONJUNCT1 DIVSTEP_GW] THEN
    REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_IWORD];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
      is_eq c && mem (lhs c) [`read X1 s136`; `read X4 s136`;
                              `read X5 s136`]))) THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN `(&1:int) rem &2 = &1 /\ (&p_521:int) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN

  (*** The first batch of 1 divsteps, and the loop counter ***)

  HINV_STEPS_TAC CORE_INV_P521_EXEC hinv_init_cls
    (`&1:int`,`&p_521:int`,`&n rem &p_521`) [] 137 145 THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC [146] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The final mathematics ***)

  CONJ_TAC THENL
   [EXISTS_TAC `3221225471` THEN
    CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[p_521; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    EXISTS_TAC `gm:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_521]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[HINV_VAL_JOIN9; INT_OF_NUM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [`[word 4294967296; word 0; word 0; word 0; word 0; word 0; word 0;
             word 0; word 0]:int128 list`,
           `l:int128 list`]
     `hinv_norm 18 l /\ hinv_val 18 l 0 = &0 /\ hinv_val 18 l 1 = &1`)
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THENL
     [CONV_TAC HINV_NORM_CONV THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
      CONV_TAC INT_REDUCE_CONV;
      CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV;
      CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_RID; INT_MUL_RZERO; INT_ABS_NUM;
              INT_DIVIDES_0; INT_REM_MOD_SELF; INT_POS] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [SPEC_TAC(`&p_521:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[p_521; INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV]));;

(* ------------------------------------------------------------------------- *)
(* The final update of u, and the final reduction.                           *)
(* ------------------------------------------------------------------------- *)

let hf_goal = subst [hb_pnum,`p:int`]
 `!ma0 ma1 mb0 mb1 q17 q18 q19 q20 q21 q22 q23 q24 q25 B pc.
     abs(ival(ma0:int32)) + abs(ival(mb0:int32)) <= &2 pow 30 /\
     abs(ival(ma1:int32)) + abs(ival(mb1:int32)) <= &2 pow 30 /\
     hinv_norm 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] /\
     abs(hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0) <= B /\
     abs(hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) <= B /\
     B + p <= &2 pow 540
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
               read PC s = word(pc + 0xa70) /\
               read Q26 s = word_join (word_join mb1 mb0:int64)
                                      (word_join ma1 ma0:int64) /\
               read Q17 s = q17 /\ read Q18 s = q18 /\ read Q19 s = q19 /\
               read Q20 s = q20 /\ read Q21 s = q21 /\ read Q22 s = q22 /\
               read Q23 s = q23 /\ read Q24 s = q24 /\ read Q25 s = q25)
          (\s. read PC s = word(pc + 0xbc8) /\
               hinv_norm 18 [read Q17 s; read Q18 s; read Q19 s; read Q20 s;
                             read Q21 s; read Q22 s; read Q23 s; read Q24 s;
                             read Q25 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 18 [read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s; read Q22 s;
                                              read Q23 s; read Q24 s;
                                              read Q25 s] 0 =
                     (ival ma0 * hinv_val 18
                      [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0 +
                      ival mb0 * hinv_val 18
                        [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) + mu * p) /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 18 [read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s; read Q22 s;
                                              read Q23 s; read Q24 s;
                                              read Q25 s] 1 =
                     (ival ma1 * hinv_val 18
                      [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0 +
                      ival mb1 * hinv_val 18
                        [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1) + mu * p))
          (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;
                      Q28; Q29])`;;

let HINV_FINAL_UV_P521 = time prove
 (hf_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 18 [`[q17:int128;q18;q19;q20;q21;q22;q23;q24;q25]`] [] THEN
  HNEON_PREP_UV_TAC (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun c -> HNEON_STEP_TAC CORE_INV_P521_EXEC c) (1--86) THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_UV_TAC 18 ["Q17";"Q18";"Q19";"Q20";"Q21";"Q22";"Q23";"Q24";"Q25"]
    `[q17:int128;q18;q19;q20;q21;q22;q23;q24;q25]`
    (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) `B:int` hb_pnum);;

let hinv_fred_goal =
 `!z q17 q18 q19 q20 q21 q22 q23 q24 q25 pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3496) (stackpointer,144) /\
     nonoverlapping (word pc,3496) (z,72) /\
     nonoverlapping (z,72) (stackpointer,144) /\
     hinv_norm 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] /\
     abs(hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0) <= &42 * &p_521
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
               read PC s = word(pc + 0xbc8) /\
               read SP s = stackpointer /\ read X20 s = z /\
               read Q17 s = q17 /\ read Q18 s = q18 /\ read Q19 s = q19 /\
               read Q20 s = q20 /\ read Q21 s = q21 /\ read Q22 s = q22 /\
               read Q23 s = q23 /\ read Q24 s = q24 /\ read Q25 s = q25)
          (\s. read PC s = word(pc + 3496) /\
               &(bignum_from_memory(z,9) s) =
               hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0 rem &p_521)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 9);
                      memory :> bytes(stackpointer,144)])`;;

let hinv_fr_limbs = hinv_fr_limbs_of
 [`q17:int128`; `q18:int128`; `q19:int128`; `q20:int128`; `q21:int128`;
  `q22:int128`; `q23:int128`; `q24:int128`; `q25:int128`];;

let HINV_PACK_COMPACT_18 = HINV_PACK_COMPACT_RULE 18;;

let HINV_FRED_P521_TAC =
  let packth = INST (zip hinv_fr_limbs (hinv_pack_wvars 18))
                    HINV_PACK_COMPACT_18 in
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q17:int128`; `q18:int128`; `q19:int128`; `q20:int128`;
    `q21:int128`; `q22:int128`; `q23:int128`; `q24:int128`; `q25:int128`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  (*** Store the u row to the stack and reload it as 32-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P521_EXEC (1--5) THEN
  HINV_W32_FROM_Q_TAC "s5" [0;16;32;48;64;80;96;112;128] THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (6--57) THEN

  (*** The packed words represent the signed radix-2^30 value ***)

  FIRST_ASSUM(MP_TAC o CONV_RULE HINV_NORM_CONV o
    check
      (fun th ->
        concl th =
          `hinv_norm 18 [q17:int128;q18;q19;q20;q21;q22;q23;q24;q25]`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_conj (map (fun w -> mk_binop `(<):num->num->bool`
      (mk_comb(`val:int32->num`,w)) `2 EXP 30`) (butlast hinv_fr_limbs)))
  ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    ASM_SIMP_TAC[GSYM HINV_IVAL_NONNEG] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC packth THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
    (mk_eq(`hinv_val 18 [q17:int128;q18;q19;q20;q21;q22;q23;q24;q25] 0`,
                      rand(rand(concl packth))))
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV HNEON_VALC) THEN ASM_SIMP_TAC[HINV_IVAL_NONNEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (r,v) -> HINV_ABBREV_READ_TAC r `s57:armstate` v)
   [`X2`,"x2v"; `X3`,"x3v"; `X4`,"x4v"; `X5`,"x5v"; `X6`,"x6v"; `X7`,"x7v";
    `X8`,"x8v"; `X9`,"x9v"; `X10`,"x10v"] THEN

  (*** Add 64 * p to make it nonnegative ***)

  ARM_ACCSTEPS_TAC CORE_INV_P521_EXEC [59;61;63;65;67;69;71;73;75] (58--75) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
      [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;
       sum_s75]):int =
    hinv_val 18 [q17:int128;q18;q19;q20;q21;q22;q23;q24;q25] 0 + &64 * &p_521`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist
      [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;
       sum_s73;sum_s75] +
      2 EXP 576 * bitval carry_s75 =
      val(x2v:int64) +
      2 EXP 64 * val(x3v:int64) +
      2 EXP 128 * val(x4v:int64) +
      2 EXP 192 * val(x5v:int64) +
      2 EXP 256 * val(x6v:int64) +
      2 EXP 320 * val(x7v:int64) +
      2 EXP 384 * val(x8v:int64) +
      2 EXP 448 * val(x9v:int64) +
      2 EXP 512 * val(x10v:int64) + 64 * p_521`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; p_521; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `x10v:int64` IVAL_VAL) THEN
    MP_TAC(SPEC `[sum_s59:int64; sum_s61; sum_s63; sum_s65; sum_s67; sum_s69;
              sum_s71; sum_s73; sum_s75]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 18 [q17:int128;q18;q19;q20;q21;q22;q23;q24;q25] 0) <=
         &42 * &p_521`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) =
        `hinv_val 18 [q17:int128;q18;q19;q20;q21;q22;q23;q24;q25] 0`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ival(x10v:int64)`))
        (concl th))) THEN
    REWRITE_TAC[p_521] THEN
    BOOL_CASES_TAC `carry_s75:bool` THEN
    BOOL_CASES_TAC `bit 63 (x10v:int64)` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** Fold the bits from 521 up into the bottom ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (76--79) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P521_EXEC [80;81;82;83;84;85;86;87;88] (80--88) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
    [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;sum_s88] =
    bignum_of_wordlist
      [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;sum_s75]
        MOD 2 EXP 521 +
    bignum_of_wordlist
      [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;sum_s75]
        DIV 2 EXP 521`
  ASSUME_TAC THENL
   [REWRITE_TAC[HINV_SPLIT521] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist
      [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;sum_s88]
        + 2 EXP 576 * bitval carry_s88 =
      bignum_of_wordlist
        [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;
         word_and (sum_s75:int64) (word 511)] +
      val(word_ushr (sum_s75:int64) 9)`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
      REWRITE_TAC[VAL_WORD_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC
           `[sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;
             word_and (sum_s75:int64) (word 511)]`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    SUBGOAL_THEN
     `bignum_of_wordlist
      [sum_s59;sum_s61;sum_s63;sum_s65;sum_s67;sum_s69;sum_s71;sum_s73;
       word_and (sum_s75:int64) (word 511)] <
      2 EXP 521`
    MP_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL HINV_SPLIT521))] THEN
      REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`word_ushr (sum_s75:int64) 9`] VAL_BOUND_64) THEN
    REWRITE_TAC[VAL_WORD_USHR; LENGTH] THEN
    MP_TAC(ISPEC `sum_s75:int64` VAL_BOUND_64) THEN
    BOOL_CASES_TAC `carry_s88:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    `bignum_of_wordlist
     [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;sum_s88]
       < 2 * p_521` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
        `bignum_of_wordlist
         [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;
          sum_s88]`)) THEN
    MATCH_MP_TAC HINV_FOLD521_LT THEN
    MP_TAC(SPEC `[sum_s59:int64; sum_s61; sum_s63; sum_s65; sum_s67; sum_s69;
              sum_s71; sum_s73; sum_s75]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Final conditional subtraction of p ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P521_EXEC [90;92;94;96;98;100;102;104;106]
    (89--115) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
    [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;
     sum_s88] MOD p_521 =
    bignum_of_wordlist
     [if ~carry_s106 then sum_s90 else sum_s80;
      if ~carry_s106 then sum_s92 else sum_s81;
      if ~carry_s106 then sum_s94 else sum_s82;
      if ~carry_s106 then sum_s96 else sum_s83;
      if ~carry_s106 then sum_s98 else sum_s84;
      if ~carry_s106 then sum_s100 else sum_s85;
      if ~carry_s106 then sum_s102 else sum_s86;
      if ~carry_s106 then sum_s104 else sum_s87;
      if ~carry_s106 then sum_s106 else sum_s88]`
  ASSUME_TAC THENL
   [ABBREV_TAC
    `dd =
     bignum_of_wordlist
       [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;
        sum_s88]` THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 9`; `if dd < p_521 then &dd else &dd - &p_521:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `carry_s106 <=> dd < p_521` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
      EXPAND_TAC "dd" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_521;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "dd" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_521] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN

  (*** Store the result and finish the arithmetic ***)

  ARM_STEPS_TAC CORE_INV_P521_EXEC (116--120) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     is_binary "MOD" (lhs(concl th)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) =
       `bignum_of_wordlist
        [sum_s80;sum_s81;sum_s82;sum_s83;sum_s84;sum_s85;sum_s86;sum_s87;
         sum_s88]`)) THEN
  REWRITE_TAC[HINV_FOLD521_CONG] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_EQ] THEN MATCH_ACCEPT_TAC HINV_ADDKP_CONG;;

let HINV_FINAL_RED_P521 = time prove(hinv_fred_goal, HINV_FRED_P521_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final phase from the loop exit.                                       *)
(* ------------------------------------------------------------------------- *)

let hinv_final_goal = list_mk_forall
 ([`n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p521,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3496) (stackpointer,144) /\
  nonoverlapping (word pc,3496) (z,72) /\
  nonoverlapping (z,72) (stackpointer,144)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
            read PC s = word(pc + 0xa2c) /\ invp 40 s)
       (\s. read PC s = word(pc + 3496) /\
            bignum_from_memory(z,9) s =
            (if p_521 divides n then 0
             else (v0 * inverse_mod p_521 n) MOD p_521))
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27;
                   Q28; Q29] ,,
        MAYCHANGE [memory :> bytes(z,8 * 9);
                   memory :> bytes(stackpointer,144)])`);;

let HINV_FINAL_P521 = time prove
 (hinv_final_goal,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARITH_RULE
   `~(40 = 0) /\ 30 * 40 - 29 = 1171 /\ 40 - 40 = 0 /\ 40 + 1 = 41`] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q17:int128`,`read Q17`; `q18:int128`,`read Q18`; `q19:int128`,`read Q19`;
    `q20:int128`,`read Q20`; `q21:int128`,`read Q21`; `q22:int128`,`read Q22`;
    `q23:int128`,`read Q23`; `q24:int128`,`read Q24`;
    `q25:int128`,`read Q25`] THEN
  ABBREV_TAC `t = (&1:int,&p_521:int,&n rem &p_521:int)` THEN
  SUBGOAL_THEN
   `divstep_f 30 (divstep_d 1171 t,divstep_f 1171 t,divstep_g 1171 t) =
    divstep_f 1201 t`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 1171 t rem &2 = &1 /\
    abs(divstep_d 1171 t) < &2 pow 61 /\
    divstep_f 1171 t rem &2 = &1 /\
    (p_521 divides n ==> divstep_g 1171 t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`1171`; `&1:int`; `&p_521:int`; `&n rem &p_521:int`]
        DIVSTEP_D_BOUND) THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_521] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `f1 = divstep_f 1201 t` THEN
  ABBREV_TAC `d0 = divstep_d 1171 t` THEN
  ABBREV_TAC `f0 = divstep_f 1171 t` THEN
  ABBREV_TAC `g0 = divstep_g 1171 t` THEN

  (*** The hand-over of the last batch to the GPR recovery ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (1--7) THEN
  MP_TAC(SPECL [`30`; `d0:int`; `f0:int`; `g0:int`] HINV_HO_ASR) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(fun th -> HINV_GPR_NORM_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`30`; `d0:int`; `f0:int`; `g0:int`; `finv:num`; `gm:num`]
     HINV_HO_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV let_CONV)) THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [c1;c2;c3;c4;c5;c6;c7] ->
       HINV_GPR_RULE_TAC(REWRITE_RULE [c6]) THEN
       ASSUME_TAC c1
   | _ -> failwith "HINV_HO_STATE") THEN
  MP_TAC(SPECL [`30`; `d0:int`; `f0:int`; `g0:int`] HINV_SCALED_MAT) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  ABBREV_TAC `su = &2 pow (30 - 30) * divstep_mat 30 (d0,f0,g0)$1$1` THEN
  ABBREV_TAC `sv = &2 pow (30 - 30) * divstep_mat 30 (d0,f0,g0)$1$2` THEN
  ABBREV_TAC `fl = divstep_f 30 (d0,f0 rem &2 pow 30,g0 rem &2 pow 30)` THEN
  ABBREV_TAC `tt = divstep_hw 30 (d0,f0,g0) * &2 pow 1 + sv * &gm` THEN

  (*** Recovery of u and v, and the sign of f ***)

  ARM_STEPS_TAC CORE_INV_P521_EXEC (8--10) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_REC_RULES) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [INT_ARITH `&1073741824:int = &2 pow 30`]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB]) THEN
  SUBGOAL_THEN `abs(su:int) + abs(sv:int) <= &2 pow 30` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["su"; "sv"] THEN
    MP_TAC(SPECL [`30`; `(d0:int,f0:int,g0:int)`] DIVSTEP_MAT_ABS_BOUNDS) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`su:int`; `sv:int`; `f0 rem &2 pow 30`; `g0 rem &2 pow 30`;
                `fl:int`; `&finv:int`] HINV_RECOVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `&2 pow 30 * fl:int = fl * &2 pow 30`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th]))
    ASSUME_TAC) THEN
  HINV_GPR_RULE_TAC(REWRITE_RULE[HINV_SBFX29]) THEN
  ABBREV_TAC `bsgn <=> bit 29 (iword tt:int64)` THEN
  ARM_STEPS_TAC CORE_INV_P521_EXEC (11--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_ZX_ZX_32; HINV_ZX_MASK_32]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_ZX_ZX_32]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_CNEG_IWORD_32; HINV_CNEG_IWORD]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_ZX_IWORD_64_32]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_INSERT_JOIN]) THEN
  SUBGOAL_THEN
   `ival(iword(if bsgn then --su else su):int32) =
    (if bsgn then --su else su) /\
    ival(iword(if bsgn then --sv else sv):int32) =
    (if bsgn then --sv else sv) /\
    abs(if bsgn then --su else su) + abs(if bsgn then --sv else sv)
    <= &2 pow 30 /\
    (if bsgn then --su else su) * f0 + (if bsgn then --sv else sv) * g0 =
    &2 pow 30 * (if bsgn then --f1 else f1) /\
    (sv = &0 ==> (if bsgn then --sv else sv) = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(su:int) * f0 + sv * g0 = &2 pow 30 * f1`) THEN
    MP_TAC(ASSUME `abs(su:int) + abs(sv:int) <= &2 pow 30`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC IVAL_IWORD) THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NEG; INT_NEG_0] THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** The last u-row update and the final reduction ***)

  MP_TAC(SPECL [`iword(if bsgn then --su else su):int32`; `word 0:int32`;
                `iword(if bsgn then --sv else sv):int32`; `word 0:int32`;
                `q17:int128`; `q18:int128`; `q19:int128`; `q20:int128`;
                `q21:int128`; `q22:int128`; `q23:int128`; `q24:int128`;
                `q25:int128`; `&41 * &p_521:int`;
                `pc:num`] HINV_FINAL_UV_P521) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV;
    ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s18"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_521]) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> t = `mu:int` || t = `mu':int`)) (concl th)
    then REWRITE_RULE
     [ASSUME `ival(iword(if bsgn then --su else su):int32) =
              (if bsgn then --su else su)`;
      ASSUME `ival(iword(if bsgn then --sv else sv):int32) =
              (if bsgn then --sv else sv)`] th
    else th) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s18:armstate`))))
   [`uu17:int128`,`read Q17`; `uu18:int128`,`read Q18`;
    `uu19:int128`,`read Q19`; `uu20:int128`,`read Q20`;
    `uu21:int128`,`read Q21`; `uu22:int128`,`read Q22`;
    `uu23:int128`,`read Q23`; `uu24:int128`,`read Q24`;
    `uu25:int128`,`read Q25`] THEN
  MP_TAC(SPECL [`z:int64`; `uu17:int128`; `uu18:int128`; `uu19:int128`;
                `uu20:int128`; `uu21:int128`; `uu22:int128`; `uu23:int128`;
                `uu24:int128`; `uu25:int128`; `pc:num`; `stackpointer:int64`]
               HINV_FINAL_RED_P521) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&41 * &p_521 + &p_521:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
        `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
        `if bsgn then --su else su:int`; `if bsgn then --sv else sv:int`;
        `&1:int`; `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS; INT_MUL_LID];
      INT_ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s19"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The mathematics of the result ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC `r = read (memory :> bytes (z,8 * 9)) s19` THEN
  ABBREV_TAC
    `uu = hinv_val 18 [uu17; uu18; uu19; uu20; uu21; uu22; uu23; uu24;
                       uu25] 0` THEN
  SUBGOAL_THEN `r < p_521` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`uu:int`; `&p_521:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN
    SUBGOAL_THEN `(sv:int) = &0` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check ((=)
        `&2 pow (30 - 30) * divstep_mat 30 (d0,f0,g0)$1$2 = sv` o concl)) THEN
      SUBGOAL_THEN `divstep_mat 30 (d0,f0,g0)$1$2 = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          rand(concl th) = `(g0:int) = &0`)) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[INT_MUL_RZERO]];
      ALL_TAC] THEN
    MATCH_MP_TAC HINV_UV_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
      `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
      `if bsgn then --su else su:int`; `&1:int`; `mu:int`] THEN
    REWRITE_TAC[HINV_COPRIME2_P521; INT_MUL_LID] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        rand(concl th) =
          `&p_521 divides hinv_val 18
           [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `(if bsgn then --sv else sv:int) = &0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          lhand(concl th) = `(sv:int) = &0`)) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          lhand(concl th) = `&2 pow 30 * uu:int`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC HINV_RESULT_FROM_CONG THEN ASM_REWRITE_TAC[PRIME_P521] THEN
  SUBGOAL_THEN `coprime(p_521,n)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(p_521 divides n)`) THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P521]; ALL_TAC] THEN
  MP_TAC(SPECL [`&p_521:int`; `&n rem &p_521:int`; `521`; `1201`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[p_521] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `gcd(&p_521,&n rem &p_521) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    MP_TAC(ASSUME `coprime(p_521,n)`) THEN SIMP_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  SUBGOAL_THEN `(if bsgn then --f1 else f1:int) = &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`tt:int`; `f1:int`] HINV_SIGN29) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
          `tt rem &2 pow 30 + &1 = divstep_f 30 (d0,f0,g0) rem &2 pow 30`)) THEN
        REWRITE_TAC[ASSUME `divstep_f 30 (d0,f0,g0) = f1`];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `bit 29 (iword tt:int64) <=> bsgn`] THEN
    MP_TAC(ASSUME `abs(f1:int) = &1`) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    BOOL_CASES_TAC `bsgn:bool` THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&p_521:int`; `&v0:int`; `&n:int`; `f0:int`; `g0:int`; `&1:int`;
                `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 0`;
                `hinv_val 18 [q17;q18;q19;q20;q21;q22;q23;q24;q25] 1`;
                `uu:int`; `if bsgn then --su else su:int`;
                `if bsgn then --sv else sv:int`; `30`;
                `mu:int`] HINV_UV_CONG) THEN
  ASM_REWRITE_TAC[HINV_COPRIME2_P521; LE_REFL; INT_MUL_RID;
                  ARITH_RULE `30 - 30 = 0`; INT_POW; INT_MUL_LID] THEN
  DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`uu:int`; `&p_521:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&v0 == &n * uu:int) (mod &p_521)` THEN
  SPEC_TAC(`uu rem &p_521`,`w:int`) THEN SPEC_TAC(`&p_521:int`,`q:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The full correctness theorems.                                            *)
(* ------------------------------------------------------------------------- *)

let HINV_INIT_P521_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_INIT_P521);;

let HINV_LOOP_P521_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_LOOP_P521);;

let HINV_FINAL_P521_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_FINAL_P521);;

let hinv_core_iv =
  let iv = subst [`1`,`v0:num`] hinv_inv_p521 in
  let gvs,bod = strip_abs iv in
  list_mk_abs(gvs,mk_conj(bod,`read ZF s <=> i = 40`));;

let hinv_core_goal =
 `!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,144))
            [(word pc,3496); (z,8 * 9); (x,8 * 9)] /\
        nonoverlapping (word pc,3496) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,9) s = n)
             (\s. read PC s = word (pc + 3496) /\
                  bignum_from_memory(z,9) s =
                  (if p_521 divides n then 0 else inverse_mod p_521 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(z,8 * 9);
                      memory :> bytes(stackpointer,144)])`;;

let CORE_INV_P521_CORRECT = time prove
 (hinv_core_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `40` `pc + 0x248` `pc + 0xa28` hinv_core_iv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: reduction, packing and the first batch ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[C_ARGUMENTS]
     (SPECL [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`]
            HINV_INIT_P521_B)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`i:num`; `n:num`; `1`; `z:int64`; `pc:num`;
                  `stackpointer:int64`] HINV_LOOP_P521_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P521_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** Loop exit and the final phase ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P521_EXEC [1] THEN
    MP_TAC(SPECL [`n:num`; `1`; `z:int64`; `pc:num`; `stackpointer:int64`]
                 HINV_FINAL_P521_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P521_EXEC "s2"] THEN
    SUBGOAL_THEN `(1 * inverse_mod p_521 n) MOD p_521 = inverse_mod p_521 n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC MOD_LT THEN
      REWRITE_TAC[INVERSE_MOD_BOUND; p_521] THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]]);;

let BIGNUM_INV_P521_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,144))
            [(word pc,0xdc4); (z,8 * 9); (x,8 * 9)] /\
        nonoverlapping (word pc,0xdc4) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p521_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,9) s = n)
             (\s. read PC s = word (pc + 0xdb4) /\
                  bignum_from_memory(z,9) s =
                  (if p_521 divides n then 0 else inverse_mod p_521 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(z,8 * 9);
                      memory :> bytes(stackpointer,144)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p521_mc,BIGNUM_INV_P521_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p521_mc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p521_mc`,
       CORE_INV_P521_CORRECT)
      [`read X0 s`; `read X1 s`;
       `read (memory :> bytes(read X1 s,8 * 9)) s`;
       `pc + 0xc`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P521_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 176),176))
            [word pc,0xdc4; z,8 * 9; x,8 * 9] /\
        nonoverlapping (word pc,0xdc4) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p521_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory(x,9) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory(z,9) s =
                  (if p_521 divides n then 0 else inverse_mod p_521 n))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 9);
                    memory :> bytes(word_sub stackpointer (word 176),176)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P521_EXEC BIGNUM_INV_P521_CORRECT
   `[X19;X20;X21;X22]` 176);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The core is split at the loop as in the correctness proof: the            *)
(* initialization and the first batch of divsteps up to the loop head        *)
(* pc + 0x248, then 40 iterations of the loop body, which ends with the bne  *)
(* (whose fall-through is pc + 0xa2c), then the final phase. All the code is *)
(* simulated directly. The invariant knows only SP, X20 (the result pointer) *)
(* and X21 (the loop counter), so the values of the other registers, which   *)
(* depend on the input, are dropped by the simulator as soon as they are     *)
(* computed; only the addresses of the memory accesses and the branches are  *)
(* tracked, and they depend only on x, z, pc, stackpointer and the loop      *)
(* counter.                                                                  *)

let CORE_INV_P521_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,144))
              [(word pc,0xda8); (z,8 * 9); (x,8 * 9)] /\
          nonoverlapping (word pc,0xda8) (z,8 * 9)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (12,16) bignum_inv_p521_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0xda8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,72; z,72; stackpointer,144]
                          [z,72; stackpointer,144]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17;
                           X19; X20; X21; X22] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
                MAYCHANGE [memory :> bytes(z,8 * 9);
                           memory :> bytes(stackpointer,144)])`,

  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z pc stackpointer)
        (APPEND
          (ENUMERATEL 40 (f_ev_loop x z pc stackpointer))
            (f_ev_loop_pre x z pc stackpointer))
      :(uarch_event) list` THEN

  REPEAT META_EXISTS_TAC THEN
  STRIP_TAC (* event e *) THEN

  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The loop, with the bne at its end ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `40` `pc + 0x248` `pc + 0xa2c`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(40 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initialization and the first batch of divsteps ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P521_EXEC (1--146) THEN
    REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body. Before the bne, the counter and the zero flag set
         by the subs are put in terms of i, so that the next PC and the
         event of the branch are functions of i only ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P521_EXEC (1--504) THEN
    SUBGOAL_THEN
     `word_sub (word (40 - i)) (word 1):int64 = word(40 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `40 - (i + 1) = (40 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 40 ==> 1 <= 40 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word(40 - (i + 1)):int64) = 40 - (i + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 40` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ARITH_RULE `40 - (i + 1) = 0 <=> ~(i + 1 < 40)`]) THEN
    ARM_STEPS_TAC CORE_INV_P521_EXEC [505] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
    CONJ_TAC THENL [
      PURE_REWRITE_TAC[APPEND_NIL;CONJUNCT1 APPEND] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ENUMERATEL_ADD1] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNIFY_F_EVENTS_TAC; ALL_TAC
    ] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    (*** The final phase: the last update of u and the reduction ***)

    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P521_EXEC (1--223) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
    CONJ_TAC THENL [
      PURE_REWRITE_TAC[APPEND_NIL;CONJUNCT1 APPEND] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC; ALL_TAC
    ] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let BIGNUM_INV_P521_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,144))
            [(word pc,0xdc4); (z,8 * 9); (x,8 * 9)] /\
        nonoverlapping (word pc,0xdc4) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p521_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0xdb4) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,72; z,72; stackpointer,144]
                                            [z,72; stackpointer,144]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(z,8 * 9);
                      memory :> bytes(stackpointer,144)])`,
  ASSUME_CALLEE_SAFETY_TAC CORE_INV_P521_SAFE "H_CORE_SAFE" THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`]
   THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "H_CORE_SAFE" (fun safe_th -> ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p521_mc,BIGNUM_INV_P521_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p521_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p521_mc`,
       safe_th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       `pc + 0xc`; `stackpointer:int64`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_inv_p521" subroutine_signatures)
    BIGNUM_INV_P521_SUBROUTINE_CORRECT
    BIGNUM_INV_P521_EXEC;;

let BIGNUM_INV_P521_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 176),176))
           [word pc,0xdc4; z,8 * 9; x,8 * 9] /\
           nonoverlapping (word pc,0xdc4) (z,8 * 9)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_inv_p521_mc /\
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
                         f_events x z pc (word_sub stackpointer (word 176))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,72; z,72;
                          word_sub stackpointer (word 176),176]
                         [z,72;
                          word_sub stackpointer (word 176),176]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 9);
                 memory :> bytes (word_sub stackpointer (word 176),176)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P521_EXEC BIGNUM_INV_P521_SAFE
   `[X19;X20;X21;X22]` 176 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Restore the early rewrite rules saved by hinv_early_rewrites_begin().    *)

hinv_early_rewrites_end();;
