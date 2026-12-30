(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inversion modulo p_448, the field characteristic for curve448/edwards448. *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/hybrid_inverse.ml";;

(* The proofs below need 128-bit memory reads whole: see the comment on    *)
(* hinv_early_rewrites_begin in arm/proofs/utils/hybrid_inverse.ml.        *)

hinv_early_rewrites_begin();;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/curve448/bignum_inv_p448.o";;
 ****)

let bignum_inv_p448_mc = define_assert_from_elf "bignum_inv_p448_mc" "arm/curve448/bignum_inv_p448.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10203ff;       (* arm_SUB SP SP (rvalue (word 128)) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0x9280000b;       (* arm_MOVN X11 (word 0) 0 *)
  0xeb0b004b;       (* arm_SUBS X11 X2 X11 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xfa0c006c;       (* arm_SBCS X12 X3 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d008d;       (* arm_SBCS X13 X4 X13 *)
  0x92c0002e;       (* arm_MOVN X14 (word 1) 32 *)
  0xfa0e00ae;       (* arm_SBCS X14 X5 X14 *)
  0x9280000f;       (* arm_MOVN X15 (word 0) 0 *)
  0xfa0f00cf;       (* arm_SBCS X15 X6 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000f0;       (* arm_SBCS X16 X7 X16 *)
  0x92800011;       (* arm_MOVN X17 (word 0) 0 *)
  0xfa110111;       (* arm_SBCS X17 X8 X17 *)
  0x9a822162;       (* arm_CSEL X2 X11 X2 Condition_CS *)
  0x9a832183;       (* arm_CSEL X3 X12 X3 Condition_CS *)
  0x9a8421a4;       (* arm_CSEL X4 X13 X4 Condition_CS *)
  0x9a8521c5;       (* arm_CSEL X5 X14 X5 Condition_CS *)
  0x9a8621e6;       (* arm_CSEL X6 X15 X6 Condition_CS *)
  0x9a872207;       (* arm_CSEL X7 X16 X7 Condition_CS *)
  0x9a882228;       (* arm_CSEL X8 X17 X8 Condition_CS *)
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
  0xd297ffec;       (* arm_MOV X12 (rvalue (word 49151)) *)
  0xf2a7ffec;       (* arm_MOVK X12 (word 16383) 16 *)
  0xd352bca0;       (* arm_UBFM X0 X5 18 47 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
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
  0xb2406fec;       (* arm_MOV X12 (rvalue (word 268435455)) *)
  0xd364fd00;       (* arm_LSR X0 X8 36 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf9003be0;       (* arm_STR X0 SP (Immediate_Offset (word 112)) *)
  0xf9003fff;       (* arm_STR XZR SP (Immediate_Offset (word 120)) *)
  0xad4007e0;       (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  0xad410fe2;       (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  0xad4217e4;       (* arm_LDP Q4 Q5 SP (Immediate_Offset (iword (&64))) *)
  0xad431fe6;       (* arm_LDP Q6 Q7 SP (Immediate_Offset (iword (&96))) *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9e670010;       (* arm_FMOV_ItoF Q16 X0 0 *)
  0x6f00e411;       (* arm_MOVI Q17 (word 0) *)
  0x6f00e412;       (* arm_MOVI Q18 (word 0) *)
  0x6f00e413;       (* arm_MOVI Q19 (word 0) *)
  0x6f00e414;       (* arm_MOVI Q20 (word 0) *)
  0x6f00e415;       (* arm_MOVI Q21 (word 0) *)
  0x6f00e416;       (* arm_MOVI Q22 (word 0) *)
  0x6f00e417;       (* arm_MOVI Q23 (word 0) *)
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
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0xd2800455;       (* arm_MOV X21 (rvalue (word 34)) *)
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
  0x9e670218;       (* arm_FMOV_ItoF Q24 X16 0 *)
  0x4e181e38;       (* arm_INS_GEN Q24 X17 64 64 *)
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
  0x0f80a319;       (* arm_SMULL_VEC Q25 Q24 (Q0 :> LANE_S 0) 32 *)
  0x4fa02319;       (* arm_SMLAL2_VEC Q25 Q24 (Q0 :> LANE_S 1) 32 *)
  0x0f80ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q0 :> LANE_S 2) 32 *)
  0x4fa02b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q0 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f81a319;       (* arm_SMULL_VEC Q25 Q24 (Q1 :> LANE_S 0) 32 *)
  0x4fa12319;       (* arm_SMLAL2_VEC Q25 Q24 (Q1 :> LANE_S 1) 32 *)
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
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b40;       (* arm_UZP1 Q0 Q26 Q25 32 *)
  0x4f225400;       (* arm_SHL_VEC Q0 Q0 2 32 128 *)
  0x6f3e0400;       (* arm_USHR_VEC Q0 Q0 2 32 128 *)
  0x0f81ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q1 :> LANE_S 2) 32 *)
  0x4fa12b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q1 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f82a319;       (* arm_SMULL_VEC Q25 Q24 (Q2 :> LANE_S 0) 32 *)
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
  0x4fa22319;       (* arm_SMLAL2_VEC Q25 Q24 (Q2 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b41;       (* arm_UZP1 Q1 Q26 Q25 32 *)
  0x4f225421;       (* arm_SHL_VEC Q1 Q1 2 32 128 *)
  0x6f3e0421;       (* arm_USHR_VEC Q1 Q1 2 32 128 *)
  0x0f82ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q2 :> LANE_S 2) 32 *)
  0x4fa22b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q2 :> LANE_S 3) 32 *)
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
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f83a319;       (* arm_SMULL_VEC Q25 Q24 (Q3 :> LANE_S 0) 32 *)
  0x4fa32319;       (* arm_SMLAL2_VEC Q25 Q24 (Q3 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b42;       (* arm_UZP1 Q2 Q26 Q25 32 *)
  0x4f225442;       (* arm_SHL_VEC Q2 Q2 2 32 128 *)
  0x6f3e0442;       (* arm_USHR_VEC Q2 Q2 2 32 128 *)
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
  0x0f83ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q3 :> LANE_S 2) 32 *)
  0x4fa32b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q3 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f84a319;       (* arm_SMULL_VEC Q25 Q24 (Q4 :> LANE_S 0) 32 *)
  0x4fa42319;       (* arm_SMLAL2_VEC Q25 Q24 (Q4 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b43;       (* arm_UZP1 Q3 Q26 Q25 32 *)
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
  0x4f225463;       (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  0x6f3e0463;       (* arm_USHR_VEC Q3 Q3 2 32 128 *)
  0x0f84ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q4 :> LANE_S 2) 32 *)
  0x4fa42b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q4 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f85a319;       (* arm_SMULL_VEC Q25 Q24 (Q5 :> LANE_S 0) 32 *)
  0x4fa52319;       (* arm_SMLAL2_VEC Q25 Q24 (Q5 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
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
  0x4e991b44;       (* arm_UZP1 Q4 Q26 Q25 32 *)
  0x4f225484;       (* arm_SHL_VEC Q4 Q4 2 32 128 *)
  0x6f3e0484;       (* arm_USHR_VEC Q4 Q4 2 32 128 *)
  0x0f85ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q5 :> LANE_S 2) 32 *)
  0x4fa52b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q5 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f86a319;       (* arm_SMULL_VEC Q25 Q24 (Q6 :> LANE_S 0) 32 *)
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
  0x4fa62319;       (* arm_SMLAL2_VEC Q25 Q24 (Q6 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b45;       (* arm_UZP1 Q5 Q26 Q25 32 *)
  0x4f2254a5;       (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  0x6f3e04a5;       (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  0x0f86ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q6 :> LANE_S 2) 32 *)
  0x4fa62b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q6 :> LANE_S 3) 32 *)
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
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x0f87a319;       (* arm_SMULL_VEC Q25 Q24 (Q7 :> LANE_S 0) 32 *)
  0x4fa72319;       (* arm_SMLAL2_VEC Q25 Q24 (Q7 :> LANE_S 1) 32 *)
  0x4f621759;       (* arm_SSRA_VEC Q25 Q26 30 64 128 *)
  0x4e991b46;       (* arm_UZP1 Q6 Q26 Q25 32 *)
  0x4f2254c6;       (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0x0f87ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q7 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa72b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q7 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x4f620759;       (* arm_SSHR_VEC Q25 Q26 30 64 128 *)
  0x4f5e573b;       (* arm_SHL_VEC Q27 Q25 30 64 128 *)
  0x6efb875a;       (* arm_SUB_VEC Q26 Q26 Q27 64 128 *)
  0x4e991b47;       (* arm_UZP1 Q7 Q26 Q25 32 *)
  0x0f90a319;       (* arm_SMULL_VEC Q25 Q24 (Q16 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb02319;       (* arm_SMLAL2_VEC Q25 Q24 (Q16 :> LANE_S 1) 32 *)
  0x4f62573a;       (* arm_SHL_VEC Q26 Q25 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0x6efa8739;       (* arm_SUB_VEC Q25 Q25 Q26 64 128 *)
  0x0f90ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q16 :> LANE_S 2) 32 *)
  0x4fb02b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q16 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f91a319;       (* arm_SMULL_VEC Q25 Q24 (Q17 :> LANE_S 0) 32 *)
  0x4fb12319;       (* arm_SMLAL2_VEC Q25 Q24 (Q17 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b70;       (* arm_UZP1 Q16 Q27 Q25 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f91ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q17 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb12b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q17 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f92a319;       (* arm_SMULL_VEC Q25 Q24 (Q18 :> LANE_S 0) 32 *)
  0x4fb22319;       (* arm_SMLAL2_VEC Q25 Q24 (Q18 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b71;       (* arm_UZP1 Q17 Q27 Q25 32 *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f92ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q18 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f93a319;       (* arm_SMULL_VEC Q25 Q24 (Q19 :> LANE_S 0) 32 *)
  0x4fb32319;       (* arm_SMLAL2_VEC Q25 Q24 (Q19 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b72;       (* arm_UZP1 Q18 Q27 Q25 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f93ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q19 :> LANE_S 2) 32 *)
  0x4fb32b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q19 :> LANE_S 3) 32 *)
  0x4f4e575c;       (* arm_SHL_VEC Q28 Q26 14 64 128 *)
  0x6efc877b;       (* arm_SUB_VEC Q27 Q27 Q28 64 128 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f94a319;       (* arm_SMULL_VEC Q25 Q24 (Q20 :> LANE_S 0) 32 *)
  0x4fb42319;       (* arm_SMLAL2_VEC Q25 Q24 (Q20 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b73;       (* arm_UZP1 Q19 Q27 Q25 32 *)
  0x4f225673;       (* arm_SHL_VEC Q19 Q19 2 32 128 *)
  0x6f3e0673;       (* arm_USHR_VEC Q19 Q19 2 32 128 *)
  0x0f94ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q20 :> LANE_S 2) 32 *)
  0x4fb42b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q20 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f95a319;       (* arm_SMULL_VEC Q25 Q24 (Q21 :> LANE_S 0) 32 *)
  0x4fb52319;       (* arm_SMLAL2_VEC Q25 Q24 (Q21 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b74;       (* arm_UZP1 Q20 Q27 Q25 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f95ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q21 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f96a319;       (* arm_SMULL_VEC Q25 Q24 (Q22 :> LANE_S 0) 32 *)
  0x4fb62319;       (* arm_SMLAL2_VEC Q25 Q24 (Q22 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b75;       (* arm_UZP1 Q21 Q27 Q25 32 *)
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
  0x0f96ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q22 :> LANE_S 2) 32 *)
  0x4fb62b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q22 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f97a319;       (* arm_SMULL_VEC Q25 Q24 (Q23 :> LANE_S 0) 32 *)
  0x4fb72319;       (* arm_SMLAL2_VEC Q25 Q24 (Q23 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f5c575a;       (* arm_SHL_VEC Q26 Q26 28 64 128 *)
  0x4efa8739;       (* arm_ADD_VEC Q25 Q25 Q26 64 128 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b76;       (* arm_UZP1 Q22 Q27 Q25 32 *)
  0x4f2256d6;       (* arm_SHL_VEC Q22 Q22 2 32 128 *)
  0x6f3e06d6;       (* arm_USHR_VEC Q22 Q22 2 32 128 *)
  0x0f97ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q23 :> LANE_S 2) 32 *)
  0x4fb72b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q23 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x4f620759;       (* arm_SSHR_VEC Q25 Q26 30 64 128 *)
  0x4f5e573b;       (* arm_SHL_VEC Q27 Q25 30 64 128 *)
  0x6efb875a;       (* arm_SUB_VEC Q26 Q26 Q27 64 128 *)
  0x4e991b57;       (* arm_UZP1 Q23 Q26 Q25 32 *)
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
  0x54ffc301;       (* arm_BNE (word 2095200) *)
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
  0x9e670138;       (* arm_FMOV_ItoF Q24 X9 0 *)
  0x4e181d18;       (* arm_INS_GEN Q24 X8 64 64 *)
  0x0f90a319;       (* arm_SMULL_VEC Q25 Q24 (Q16 :> LANE_S 0) 32 *)
  0x4fb02319;       (* arm_SMLAL2_VEC Q25 Q24 (Q16 :> LANE_S 1) 32 *)
  0x4f62573a;       (* arm_SHL_VEC Q26 Q25 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0x6efa8739;       (* arm_SUB_VEC Q25 Q25 Q26 64 128 *)
  0x0f90ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q16 :> LANE_S 2) 32 *)
  0x4fb02b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q16 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f91a319;       (* arm_SMULL_VEC Q25 Q24 (Q17 :> LANE_S 0) 32 *)
  0x4fb12319;       (* arm_SMLAL2_VEC Q25 Q24 (Q17 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b70;       (* arm_UZP1 Q16 Q27 Q25 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f91ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q17 :> LANE_S 2) 32 *)
  0x4fb12b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q17 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f92a319;       (* arm_SMULL_VEC Q25 Q24 (Q18 :> LANE_S 0) 32 *)
  0x4fb22319;       (* arm_SMLAL2_VEC Q25 Q24 (Q18 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b71;       (* arm_UZP1 Q17 Q27 Q25 32 *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0x0f92ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q18 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f93a319;       (* arm_SMULL_VEC Q25 Q24 (Q19 :> LANE_S 0) 32 *)
  0x4fb32319;       (* arm_SMLAL2_VEC Q25 Q24 (Q19 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b72;       (* arm_UZP1 Q18 Q27 Q25 32 *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f93ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q19 :> LANE_S 2) 32 *)
  0x4fb32b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q19 :> LANE_S 3) 32 *)
  0x4f4e575c;       (* arm_SHL_VEC Q28 Q26 14 64 128 *)
  0x6efc877b;       (* arm_SUB_VEC Q27 Q27 Q28 64 128 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f94a319;       (* arm_SMULL_VEC Q25 Q24 (Q20 :> LANE_S 0) 32 *)
  0x4fb42319;       (* arm_SMLAL2_VEC Q25 Q24 (Q20 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b73;       (* arm_UZP1 Q19 Q27 Q25 32 *)
  0x4f225673;       (* arm_SHL_VEC Q19 Q19 2 32 128 *)
  0x6f3e0673;       (* arm_USHR_VEC Q19 Q19 2 32 128 *)
  0x0f94ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q20 :> LANE_S 2) 32 *)
  0x4fb42b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q20 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f95a319;       (* arm_SMULL_VEC Q25 Q24 (Q21 :> LANE_S 0) 32 *)
  0x4fb52319;       (* arm_SMLAL2_VEC Q25 Q24 (Q21 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b74;       (* arm_UZP1 Q20 Q27 Q25 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x0f95ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q21 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f96a319;       (* arm_SMULL_VEC Q25 Q24 (Q22 :> LANE_S 0) 32 *)
  0x4fb62319;       (* arm_SMLAL2_VEC Q25 Q24 (Q22 :> LANE_S 1) 32 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b75;       (* arm_UZP1 Q21 Q27 Q25 32 *)
  0x4f2256b5;       (* arm_SHL_VEC Q21 Q21 2 32 128 *)
  0x6f3e06b5;       (* arm_USHR_VEC Q21 Q21 2 32 128 *)
  0x0f96ab1b;       (* arm_SMULL_VEC Q27 Q24 (Q22 :> LANE_S 2) 32 *)
  0x4fb62b1b;       (* arm_SMLAL2_VEC Q27 Q24 (Q22 :> LANE_S 3) 32 *)
  0x4f62173b;       (* arm_SSRA_VEC Q27 Q25 30 64 128 *)
  0x0f97a319;       (* arm_SMULL_VEC Q25 Q24 (Q23 :> LANE_S 0) 32 *)
  0x4fb72319;       (* arm_SMLAL2_VEC Q25 Q24 (Q23 :> LANE_S 1) 32 *)
  0x4f5c575a;       (* arm_SHL_VEC Q26 Q26 28 64 128 *)
  0x4efa8739;       (* arm_ADD_VEC Q25 Q25 Q26 64 128 *)
  0x4f621779;       (* arm_SSRA_VEC Q25 Q27 30 64 128 *)
  0x4e991b76;       (* arm_UZP1 Q22 Q27 Q25 32 *)
  0x4f2256d6;       (* arm_SHL_VEC Q22 Q22 2 32 128 *)
  0x6f3e06d6;       (* arm_USHR_VEC Q22 Q22 2 32 128 *)
  0x0f97ab1a;       (* arm_SMULL_VEC Q26 Q24 (Q23 :> LANE_S 2) 32 *)
  0x4fb72b1a;       (* arm_SMLAL2_VEC Q26 Q24 (Q23 :> LANE_S 3) 32 *)
  0x4f62173a;       (* arm_SSRA_VEC Q26 Q25 30 64 128 *)
  0x4f620759;       (* arm_SSHR_VEC Q25 Q26 30 64 128 *)
  0x4f5e573b;       (* arm_SHL_VEC Q27 Q25 30 64 128 *)
  0x6efb875a;       (* arm_SUB_VEC Q26 Q26 Q27 64 128 *)
  0x4e991b57;       (* arm_UZP1 Q23 Q26 Q25 32 *)
  0xad0047f0;       (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&0))) *)
  0xad014ff2;       (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&32))) *)
  0xad0257f4;       (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&64))) *)
  0xad035ff6;       (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&96))) *)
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
  0x93407c00;       (* arm_SBFM X0 X0 0 31 *)
  0x937ffc01;       (* arm_ASR X1 X0 63 *)
  0xd37ef40c;       (* arm_LSL X12 X0 2 *)
  0x93c0f820;       (* arm_EXTR X0 X1 X0 62 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x928007ec;       (* arm_MOVN X12 (word 63) 0 *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0x92c0080c;       (* arm_MOVN X12 (word 64) 32 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0108;       (* arm_ADCS X8 X8 X12 *)
  0xd28007ec;       (* arm_MOV X12 (rvalue (word 63)) *)
  0x9a0c0129;       (* arm_ADC X9 X9 X12 *)
  0xaa0903ec;       (* arm_MOV X12 X9 *)
  0xaa1f03e9;       (* arm_MOV X9 XZR *)
  0xaa0c03ed;       (* arm_MOV X13 X12 *)
  0xaa1f03ee;       (* arm_MOV X14 XZR *)
  0xaa1f03ef;       (* arm_MOV X15 XZR *)
  0xaa1f03f0;       (* arm_MOV X16 XZR *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9b007d81;       (* arm_MUL X1 X12 X0 *)
  0x9bc07d91;       (* arm_UMULH X17 X12 X0 *)
  0xab010210;       (* arm_ADDS X16 X16 X1 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1100c6;       (* arm_ADCS X6 X6 X17 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0xaa0903ec;       (* arm_MOV X12 X9 *)
  0xaa1f03e9;       (* arm_MOV X9 XZR *)
  0xaa0c03ed;       (* arm_MOV X13 X12 *)
  0xaa1f03ee;       (* arm_MOV X14 XZR *)
  0xaa1f03ef;       (* arm_MOV X15 XZR *)
  0xaa1f03f0;       (* arm_MOV X16 XZR *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9b007d81;       (* arm_MUL X1 X12 X0 *)
  0x9bc07d91;       (* arm_UMULH X17 X12 X0 *)
  0xab010210;       (* arm_ADDS X16 X16 X1 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1100c6;       (* arm_ADCS X6 X6 X17 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xeb0c004c;       (* arm_SUBS X12 X2 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d006d;       (* arm_SBCS X13 X3 X13 *)
  0x9280000e;       (* arm_MOVN X14 (word 0) 0 *)
  0xfa0e008e;       (* arm_SBCS X14 X4 X14 *)
  0x92c0002f;       (* arm_MOVN X15 (word 1) 32 *)
  0xfa0f00af;       (* arm_SBCS X15 X5 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000d0;       (* arm_SBCS X16 X6 X16 *)
  0x92800011;       (* arm_MOVN X17 (word 0) 0 *)
  0xfa1100f1;       (* arm_SBCS X17 X7 X17 *)
  0x92800000;       (* arm_MOVN X0 (word 0) 0 *)
  0xfa000100;       (* arm_SBCS X0 X8 X0 *)
  0x9a822182;       (* arm_CSEL X2 X12 X2 Condition_CS *)
  0x9a8321a3;       (* arm_CSEL X3 X13 X3 Condition_CS *)
  0x9a8421c4;       (* arm_CSEL X4 X14 X4 Condition_CS *)
  0x9a8521e5;       (* arm_CSEL X5 X15 X5 Condition_CS *)
  0x9a862206;       (* arm_CSEL X6 X16 X6 Condition_CS *)
  0x9a872227;       (* arm_CSEL X7 X17 X7 Condition_CS *)
  0x9a882008;       (* arm_CSEL X8 X0 X8 Condition_CS *)
  0xa9000e82;       (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  0xa9011684;       (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&16))) *)
  0xa9021e86;       (* arm_STP X6 X7 X20 (Immediate_Offset (iword (&32))) *)
  0xf9001a88;       (* arm_STR X8 X20 (Immediate_Offset (word 48)) *)
  0x910203ff;       (* arm_ADD SP SP (rvalue (word 128)) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_INV_P448_EXEC = ARM_MK_EXEC_RULE bignum_inv_p448_mc;;

let CORE_INV_P448_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (12,16) bignum_inv_p448_mc`);;

(* ------------------------------------------------------------------------- *)
(* Constants and their basic properties.                                     *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let PRIME_P448 = time prove
 (`prime p_448`,
  REWRITE_TAC[p_448] THEN (CONV_TAC o PRIME_RULE)
  ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31"; "37"; "41";
   "43"; "59"; "61"; "67"; "109"; "137"; "149"; "151"; "197"; "223"; "229";
   "271"; "443"; "463"; "593"; "613"; "641"; "727"; "1481"; "1549"; "1979";
   "2437"; "2531"; "2683"; "2963"; "6197"; "9749"; "17449"; "18287"; "47497";
   "116989"; "189989"; "196687"; "217003"; "379979"; "411743"; "1466449";
   "1609403"; "2916841"; "6700417"; "36753053"; "1255525949"; "1335912079";
   "1764234391"; "3402277943"; "32061889897"; "25136521679249";
   "97859369123353"; "34741861125639557"; "36131535570665139281";
   "1469495262398780123809"; "167773885276849215533569";
   "596242599987116128415063"; "37414057161322375957408148834323969"]);;

let HINV_DFG_BOUNDS_P448 = prove
 (`!k n. abs(divstep_f k (&1,&p_448,&n rem &p_448)) <= &2 pow 448 /\
         abs(divstep_g k (&1,&p_448,&n rem &p_448)) <= &2 pow 448`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `(--B <= x /\ x < B) /\ (--B <= y /\ y < B)
    ==> abs x <= B /\ abs y <= (B:int)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVSTEP_F_BOUNDS; MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
  REWRITE_TAC[INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`n:num`; `p_448`] MOD_LT_EQ) THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let HINV_COPRIME2_P448 = prove
 (`coprime(&2:int,&p_448)`,
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; p_448] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The initial g as a single 448-bit word.                                   *)
(* ------------------------------------------------------------------------- *)

let HINV_VAL_JOIN7 = prove
 (`!g0 g1 g2 g3 g4 g5 g6:int64.
     val(word_join g6
          (word_join (word_join g5 g4:int128)
            (word_join (word_join g3 g2:int128)
                       (word_join g1 g0:int128):256 word):384 word)
         :448 word) =
     bignum_of_wordlist [g0;g1;g2;g3;g4;g5;g6]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV HINV_VAL_JOIN_CONV)) THEN
  ARITH_TAC);;

(* The carry of an addition with a word(bitval c) operand, as the stepping
   leaves it in the next carry-in, in terms of the accumulated carry. *)

let HINV_CARRY_LE = prove
 (`!c (s:int64) a b.
     &2 pow 64 * &(bitval c) + &(val s):real = &a + &b
     ==> (2 EXP 64 <= a + b <=> c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

let hinv_init_gtm7 =
  `word_join (g_6:int64)
    (word_join (word_join (g_5:int64) (g_4:int64):int128)
      (word_join (word_join (g_3:int64) (g_2:int64):int128)
                 (word_join (g_1:int64) (g_0:int64):int128):256 word)
     :384 word) : (448)word`;;

(* ------------------------------------------------------------------------- *)
(* The batch of 30 divsteps in the main loop.                                *)
(* ------------------------------------------------------------------------- *)

let hb_pnum = `&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439:int`;;

let hb_goal = subst [hb_pnum,`p:int`]
 `!d f g finv gm q0 q1 q2 q3 q4 q5 q6 q7 q16 q17 q18 q19 q20 q21 q22 q23 nb B
  pc stackpointer.
     nb <= 30 /\ d rem &2 = &1 /\ abs(d) < &2 pow 61 /\ f rem &2 = &1 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3768) (stackpointer,32) /\
     hinv_norm 16 [q0;q1;q2;q3;q4;q5;q6;q7] /\
     hinv_val 16 [q0;q1;q2;q3;q4;q5;q6;q7] 0 = f /\
     hinv_val 16 [q0;q1;q2;q3;q4;q5;q6;q7] 1 = g /\
     abs(f) <= &2 pow 448 /\ abs(g) <= &2 pow 448 /\
     hinv_norm 16 [q16;q17;q18;q19;q20;q21;q22;q23] /\
     abs(hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0) <= B /\
     abs(hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1) <= B /\
     B + p <= &2 pow 480 /\
     finv < 2 EXP 32 /\
     (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
     gm < 2 EXP 32 /\
     (&gm == g div &2 pow 30 - g rem &2 pow 30 * &finv * f div &2 pow 30)
     (mod (&2 pow 30))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
               read PC s = word(pc + 0x380) /\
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
               read Q23 s = q23)
          (\s. read PC s = word(pc + 0xb1c) /\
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
                hinv_norm 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                              read Q4 s; read Q5 s; read Q6 s; read Q7 s] /\
                hinv_val 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s; read Q5 s; read Q6 s;
                             read Q7 s] 0 = f' /\
                hinv_val 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s; read Q5 s; read Q6 s;
                             read Q7 s] 1 = g' /\
                read (memory :> bytes128 stackpointer) s = read Q0 s /\
                read (memory :> bytes128 (word_add stackpointer (word 16))) s =
                read Q1 s) /\
               hinv_norm 16 [read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                             read Q20 s; read Q21 s; read Q22 s; read Q23 s] /\
               (let M = divstep_mat nb (d,f,g) in
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 16 [read Q16 s; read Q17 s;
                                               read Q18 s; read Q19 s;
                                               read Q20 s; read Q21 s;
                                               read Q22 s; read Q23 s] 0 =
                      &2 pow (30 - nb) *
                      (M$1$1 * hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0 +
                       M$1$2 * hinv_val 16
                         [q16;q17;q18;q19;q20;q21;q22;q23] 1) +
                      mu * p) /\
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 16 [read Q16 s; read Q17 s;
                                               read Q18 s; read Q19 s;
                                               read Q20 s; read Q21 s;
                                               read Q22 s; read Q23 s] 1 =
                      &2 pow (30 - nb) *
                      (M$2$1 * hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0 +
                       M$2$2 * hinv_val 16
                         [q16;q17;q18;q19;q20;q21;q22;q23] 1) +
                      mu * p)))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`;;

let hb_start = 0x380 and hb_end = 0xb1c;;
let hb_total,hb_cls = hinv_tables CORE_INV_P448_EXEC 0x1a8 hb_start hb_end;;

let HINV_BATCH_P448 = time prove
 (hb_goal,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--14) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 1 15 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (24--26) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 2 27 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (36--38) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 3 39 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (48--50) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 4 51 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (60--62) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  MP_TAC(SPEC `fn:int` HINV_NEWTON_X12) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fi:num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 5 63 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (72--74) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 6 75 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (84--86) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 7 87 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (96--98) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P448_EXEC hinv_dfg 8 99 THEN
  HNEON_STEP_TAC CORE_INV_P448_EXEC 108 THEN
  HNEON_STEP_TAC CORE_INV_P448_EXEC 109 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC [110] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_SXTW_ZX]) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [MATCH_MP HINV_SX_IVAL (ASSUME `ival(hu:int32) = su`)]) THEN
  HNEON_PREP_TAC 16 [`[q0:int128;q1;q2;q3;q4;q5;q6;q7]`;
                     `[q16:int128;q17;q18;q19;q20;q21;q22;q23]`] [] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     CONV_RULE(READ_MEMORY_SPLIT_CONV 2 THENC HINV_SUBWORD_CONV) o
     check (fun th -> let c = concl th in is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes128",_),_))),_) -> true
        | _ -> false)))) THEN
  HINV_STEPS_TAC CORE_INV_P448_EXEC hb_cls hinv_dfg
   [121,HINV_LOW60_HOOK_TAC; 139,HINV_LOW60_HOOK_TAC; 141,HINV_LOW60_HOOK_TAC;
    160,HINV_LOW60_HOOK_TAC; 161,HINV_LOW60_HOOK_TAC; 179,HINV_SXTW_HOOK_TAC;
    197,HINV_LOW60_HOOK_TAC; 199,HINV_LOW60_HOOK_TAC; 217,HINV_LOW60_HOOK_TAC;
    236,HINV_LOW60_HOOK_TAC; 237,HINV_LOW60_HOOK_TAC] 111 254 THEN
  HINV_STEPS_TAC CORE_INV_P448_EXEC hb_cls hinv_dfg [257,HINV_REC_HOOK_TAC]
    255 257 THEN
  HINV_VAL_IVAL_TAC THEN
  SUBGOAL_THEN (subst [hinv_zf,`zf:int`; hinv_zg,`zg:int`]
    `(zf:int == fn) (mod (&2 pow 60)) /\ (zg:int == gn) (mod (&2 pow 60))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN HINV_LOW60_TAC [`q0:int128`; `q1:int128`; `q2:int128`;
                                  `q3:int128`; `q4:int128`; `q5:int128`;
                                  `q6:int128`; `q7:int128`]; ALL_TAC] THEN
  MP_TAC(SPECL [hinv_zf; hinv_zg; `fn:int`; `gn:int`; `fi:num`] HINV_GAMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm':num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_STEPS_TAC CORE_INV_P448_EXEC hb_cls hinv_dfg [275,HINV_X23_HOOK_TAC]
    258 275 THEN
  HINV_STEPS_TAC CORE_INV_P448_EXEC hb_cls hinv_dfg [] 276 487 THEN
  HNEON_MAT_PREP_TAC 448
    (`[q0:int128;q1;q2;q3;q4;q5;q6;q7]`,`[q16:int128;q17;q18;q19;q20;
                                          q21;q22;q23]`)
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
  HNEON_FINISH_TAC ["Q0";"Q1";"Q2";"Q3";"Q4";"Q5";"Q6";"Q7"]
    ["Q16";"Q17";"Q18";"Q19";"Q20";"Q21";"Q22";"Q23"]
    `[q0:int128;q1;q2;q3;q4;q5;q6;q7]`
      `[q16:int128;q17;q18;q19;q20;q21;q22;q23]`
    (`hu:int32`,`hv:int32`,`hq:int32`,`hr:int32`) (`fn:int`,`gn:int`)
    `B:int` hb_pnum THEN
  EXISTS_TAC `fi:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant and one iteration of the loop.                         *)
(* ------------------------------------------------------------------------- *)

(* The loop invariant at the head of iteration i (0 <= i <= 34): the    *)
(* NEON registers have the state after k steps and the GPRs a further nb.  *)
let hinv_inv_p448 = `\i s.
   read SP s = stackpointer /\
   read X20 s = z /\
   read X21 s = word(34 - i) /\
   read X19 s = word 1073741824 /\
   (let nb = if i = 0 then 13 else 30
    and k = if i = 0 then 0 else 30 * i - 17 in
    let d = divstep_d k (&1,&p_448,&n rem &p_448)
    and f = divstep_f k (&1,&p_448,&n rem &p_448)
    and g = divstep_g k (&1,&p_448,&n rem &p_448) in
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
    hinv_norm 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                  read Q5 s; read Q6 s; read Q7 s] /\
    hinv_val 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                 read Q5 s; read Q6 s; read Q7 s] 0 = f /\
    hinv_val 16 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                 read Q5 s; read Q6 s; read Q7 s] 1 = g /\
    read (memory :> bytes128 stackpointer) s = read Q0 s /\
    read (memory :> bytes128 (word_add stackpointer (word 16))) s =
    read Q1 s /\
    hinv_norm 16 [read Q16 s; read Q17 s; read Q18 s; read Q19 s; read Q20 s;
                  read Q21 s; read Q22 s; read Q23 s] /\
    (&v0 * f == &n * hinv_val 16 [read Q16 s; read Q17 s; read Q18 s;
                                  read Q19 s; read Q20 s; read Q21 s;
                                  read Q22 s; read Q23 s] 0) (mod &p_448) /\
    (&v0 * g == &n * hinv_val 16 [read Q16 s; read Q17 s; read Q18 s;
                                  read Q19 s; read Q20 s; read Q21 s;
                                  read Q22 s; read Q23 s] 1) (mod &p_448) /\
    abs(hinv_val 16 [read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                     read Q20 s; read Q21 s; read Q22 s;
                     read Q23 s] 0) <= &(i + 1) * &p_448 /\
    abs(hinv_val 16 [read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                     read Q20 s; read Q21 s; read Q22 s;
                     read Q23 s] 1) <= &(i + 1) * &p_448 /\
    (p_448 divides n
     ==> &p_448 divides hinv_val 16 [read Q16 s; read Q17 s; read Q18 s;
                                     read Q19 s; read Q20 s; read Q21 s;
                                     read Q22 s; read Q23 s] 0))`;;

let hinv_loop_goal = list_mk_forall
 ([`i:num`; `n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p448,`invp:num->armstate->bool`]
 `i < 34 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3768) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
               read PC s = word(pc + 0x380) /\ invp i s)
          (\s. read PC s = word(pc + 0xb20) /\ invp (i + 1) s /\
               (read ZF s <=> i + 1 = 34))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`);;

let HINV_LOOP_P448 = time prove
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
    `q23:int128`,`read Q23`] THEN
  ABBREV_TAC `t = (&1:int,&p_448:int,&n rem &p_448:int)` THEN
  ABBREV_TAC `nb = if i = 0 then 13 else 30` THEN
  ABBREV_TAC `k = if i = 0 then 0 else 30 * i - 17` THEN
  SUBGOAL_THEN `nb <= 30 /\ nb + k = 30 * (i + 1) - 17 /\ k <= 1003`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nb"; "k"] THEN UNDISCH_TAC `i < 34` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_d (30 * (i + 1) - 17) t /\
    divstep_f nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_f (30 * (i + 1) - 17) t /\
    divstep_g nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_g (30 * (i + 1) - 17) t`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVSTEP_DFG_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d k t rem &2 = &1 /\
    abs(divstep_d k t) < &2 pow 61 /\
    divstep_f k t rem &2 = &1 /\
    abs(divstep_f k t) <= &2 pow 448 /\
    abs(divstep_g k t) <= &2 pow 448 /\
    (p_448 divides n ==> divstep_g k t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[HINV_DFG_BOUNDS_P448] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`k:num`; `&1:int`; `&p_448:int`; `&n rem &p_448:int`]
        DIVSTEP_D_BOUND) THEN
      SUBGOAL_THEN `&k:int <= &1003` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_448] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = divstep_d (30 * (i + 1) - 17) t` THEN
  ABBREV_TAC `f1 = divstep_f (30 * (i + 1) - 17) t` THEN
  ABBREV_TAC `g1 = divstep_g (30 * (i + 1) - 17) t` THEN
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
                `q16:int128`; `q17:int128`; `q18:int128`; `q19:int128`;
                `q20:int128`; `q21:int128`; `q22:int128`; `q23:int128`;
                `nb:num`; `&(i + 1) * &p_448:int`; `pc:num`;
                `stackpointer:int64`] HINV_BATCH_P448) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ASSUME `divstep_d nb (d0,f0,g0) = d1`;
              ASSUME `divstep_f nb (d0,f0,g0) = f1`;
              ASSUME `divstep_g nb (d0,f0,g0) = g1`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[p_448; INT_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `i < 34` THEN ARITH_TAC;
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s1"] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl))) THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC [2] THEN
  SUBGOAL_THEN `word_sub (word (34 - i)) (word 1):int64 = word(34 - (i + 1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `34 - (i + 1) = (34 - i) - 1`] THEN
    GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 34 ==> 1 <= 34 - i`];
    ALL_TAC] THEN
  VAL_INT64_TAC `34 - (i + 1)` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The invariant for i + 1 ***)

  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_448]) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `finv':num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
      `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
      `divstep_mat nb (d0,f0,g0)$1$1`;
      `divstep_mat nb (d0,f0,g0)$1$2`; `nb:num`; `mu:int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P448];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
      `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
      `divstep_mat nb (d0,f0,g0)$2$1`;
      `divstep_mat nb (d0,f0,g0)$2$2`; `nb:num`; `mu':int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P448];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_448 + &p_448:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
        `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
        `divstep_mat nb (d0,f0,g0)$1$1`;
        `divstep_mat nb (d0,f0,g0)$1$2`; `(&2:int) pow (30 - nb)`;
        `mu:int`] THEN
      ASM_SIMP_TAC[INT_POS; INT_POW_LE];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_448 + &p_448:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
        `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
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
     [`hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
      `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
      `divstep_mat nb (d0,f0,g0)$1$1`;
      `(&2:int) pow (30 - nb)`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_P448];
    UNDISCH_TAC `i < 34` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The initialization and the first batch.                                   *)
(* ------------------------------------------------------------------------- *)

let hinv_init_goal = list_mk_forall
 ([`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`],
  subst [subst [`1`,`v0:num`] hinv_inv_p448,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3768) (stackpointer,128)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
            read PC s = word pc /\
            read SP s = stackpointer /\
            C_ARGUMENTS [z; x] s /\
            bignum_from_memory (x,7) s = n)
       (\s. read PC s = word(pc + 0x380) /\ invp 0 s)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17; X19; X20; X21;
                   X22] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                   Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
        MAYCHANGE [memory :> bytes(stackpointer,128)])`);;

let hinv_init_pnum = num_of_string
  "726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439";;

let hinv_init_cls = snd(hinv_tables CORE_INV_P448_EXEC 0x1a8 0 0x380);;

let HINV_INIT_P448 = time prove
 (hinv_init_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[SUB_0; ADD_CLAUSES; CONJUNCT1 DIVSTEP_D; CONJUNCT1 DIVSTEP_F;
              CONJUNCT1 DIVSTEP_G] THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** Initial reduction of x modulo p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC [7;9;11;13;15;17;19] (1--26) THEN
  SUBGOAL_THEN
   `n MOD p_448 =
    bignum_of_wordlist
     [if ~carry_s19 then sum_s7 else n_0; if ~carry_s19 then sum_s9 else n_1;
      if ~carry_s19 then sum_s11 else n_2; if ~carry_s19 then sum_s13 else n_3;
      if ~carry_s19 then sum_s15 else n_4; if ~carry_s19 then sum_s17 else n_5;
      if ~carry_s19 then sum_s19 else n_6]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 7`; `if n < p_448 then &n else &n - &p_448:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_448] THEN ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `carry_s19 <=> n < p_448` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_448;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "n" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`g_0 = if ~carry_s19 then sum_s7 else n_0:int64`;
    `g_1 = if ~carry_s19 then sum_s9 else n_1:int64`;
    `g_2 = if ~carry_s19 then sum_s11 else n_2:int64`;
    `g_3 = if ~carry_s19 then sum_s13 else n_3:int64`;
    `g_4 = if ~carry_s19 then sum_s15 else n_4:int64`;
    `g_5 = if ~carry_s19 then sum_s17 else n_5:int64`;
    `g_6 = if ~carry_s19 then sum_s19 else n_6:int64`] THEN

  (*** Packing of the 30-bit limbs of f and g, and the setup ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (27--82) THEN
  HINV_Q_FROM_64_TAC "s82" [0;16;32;48;64;80;96;112] THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (83--86) THEN
  HINV_INIT_FG_TAC 16 ["Q0";"Q1";"Q2";"Q3";"Q4";"Q5";"Q6";"Q7"] hinv_init_pnum
    hinv_init_gtm7
    "s86" THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (87--106) THEN
  SUBGOAL_THEN `g_0:int64 = iword(&n rem &p_448)`
   (fun th -> HINV_GPR_RULE_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IWORD_BIGNUM_LOW]; ALL_TAC] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_AND_M30_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ORR_2E62]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32; HINV_USHR30_ZX]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_WORD_MULC_32]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_32_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32]) THEN
  MP_TAC(SPECL [`&n rem &p_448`;
                `(&n rem &p_448 rem &2 pow 30 * &1) rem &2 pow 32`;
                `&p_448:int`; `3221225471`; `1`] HINV_INIT_GAMMA) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_MOD_SELF] THEN
    REWRITE_TAC[p_448; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `read X1 s106 = iword(divstep_cw 0 (&1,&p_448,&n rem &p_448)) /\
    read X4 s106 = iword(divstep_hw 0 (&1,&p_448,&n rem &p_448)) /\
    read X5 s106 = iword(divstep_gw 0 (&1,&p_448,&n rem &p_448))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 DIVSTEP_CW; CONJUNCT1 DIVSTEP_HW;
                    CONJUNCT1 DIVSTEP_GW] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_IWORD];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
      is_eq c && mem (lhs c) [`read X1 s106`; `read X4 s106`;
                              `read X5 s106`]))) THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN `(&1:int) rem &2 = &1 /\ (&p_448:int) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN

  (*** The first batch of 13 divsteps, and the loop counter ***)

  HINV_STEPS_TAC CORE_INV_P448_EXEC hinv_init_cls
    (`&1:int`,`&p_448:int`,`&n rem &p_448`) [] 107 223 THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC [224] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The final mathematics ***)

  CONJ_TAC THENL
   [EXISTS_TAC `3221225471` THEN
    CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[p_448; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    EXISTS_TAC `gm:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_448]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[HINV_VAL_JOIN7; INT_OF_NUM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [`[word 4294967296; word 0; word 0; word 0; word 0; word 0; word 0;
             word 0]:int128 list`,
           `l:int128 list`]
     `hinv_norm 16 l /\ hinv_val 16 l 0 = &0 /\ hinv_val 16 l 1 = &1`)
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
   [SPEC_TAC(`&p_448:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[p_448; INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV]));;

(* ------------------------------------------------------------------------- *)
(* The final update of u, and the final reduction.                           *)
(* ------------------------------------------------------------------------- *)

let hf_goal = subst [hb_pnum,`p:int`]
 `!ma0 ma1 mb0 mb1 q16 q17 q18 q19 q20 q21 q22 q23 B pc.
     abs(ival(ma0:int32)) + abs(ival(mb0:int32)) <= &2 pow 30 /\
     abs(ival(ma1:int32)) + abs(ival(mb1:int32)) <= &2 pow 30 /\
     hinv_norm 16 [q16;q17;q18;q19;q20;q21;q22;q23] /\
     abs(hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0) <= B /\
     abs(hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1) <= B /\
     B + p <= &2 pow 480
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
               read PC s = word(pc + 0xb68) /\
               read Q24 s = word_join (word_join mb1 mb0:int64)
                                      (word_join ma1 ma0:int64) /\
               read Q16 s = q16 /\ read Q17 s = q17 /\ read Q18 s = q18 /\
               read Q19 s = q19 /\ read Q20 s = q20 /\ read Q21 s = q21 /\
               read Q22 s = q22 /\ read Q23 s = q23)
          (\s. read PC s = word(pc + 0xca4) /\
               hinv_norm 16 [read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                             read Q20 s; read Q21 s; read Q22 s; read Q23 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 16 [read Q16 s; read Q17 s;
                                              read Q18 s; read Q19 s;
                                              read Q20 s; read Q21 s;
                                              read Q22 s; read Q23 s] 0 =
                     (ival ma0 * hinv_val 16
                      [q16;q17;q18;q19;q20;q21;q22;q23] 0 +
                      ival mb0 * hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23]
                        1) + mu * p) /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 16 [read Q16 s; read Q17 s;
                                              read Q18 s; read Q19 s;
                                              read Q20 s; read Q21 s;
                                              read Q22 s; read Q23 s] 1 =
                     (ival ma1 * hinv_val 16
                      [q16;q17;q18;q19;q20;q21;q22;q23] 0 +
                      ival mb1 * hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23]
                        1) + mu * p))
          (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26;
                      Q27; Q28])`;;

let HINV_FINAL_UV_P448 = time prove
 (hf_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 16 [`[q16:int128;q17;q18;q19;q20;q21;q22;q23]`] [] THEN
  HNEON_PREP_UV_TAC (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun c -> HNEON_STEP_TAC CORE_INV_P448_EXEC c) (1--79) THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_UV_TAC 16 ["Q16";"Q17";"Q18";"Q19";"Q20";"Q21";"Q22";"Q23"]
    `[q16:int128;q17;q18;q19;q20;q21;q22;q23]`
    (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) `B:int` hb_pnum);;

let hinv_fred_goal =
 `!z q16 q17 q18 q19 q20 q21 q22 q23 pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3768) (stackpointer,128) /\
     nonoverlapping (word pc,3768) (z,56) /\
     nonoverlapping (z,56) (stackpointer,128) /\
     hinv_norm 16 [q16;q17;q18;q19;q20;q21;q22;q23] /\
     abs(hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0) <= &36 * &p_448
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
               read PC s = word(pc + 0xca4) /\
               read SP s = stackpointer /\ read X20 s = z /\
               read Q16 s = q16 /\ read Q17 s = q17 /\ read Q18 s = q18 /\
               read Q19 s = q19 /\ read Q20 s = q20 /\ read Q21 s = q21 /\
               read Q22 s = q22 /\ read Q23 s = q23)
          (\s. read PC s = word(pc + 3768) /\
               &(bignum_from_memory(z,7) s) =
               hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0 rem &p_448)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,128)])`;;

let HINV_PACK_16 = HINV_PACK_RULE 16;;

let hinv_fr_limbs = hinv_fr_limbs_of
 [`q16:int128`; `q17:int128`; `q18:int128`; `q19:int128`; `q20:int128`;
  `q21:int128`; `q22:int128`; `q23:int128`];;

let HINV_FRED_P448_TAC =
  let packth = INST (zip hinv_fr_limbs (hinv_pack_wvars 16)) HINV_PACK_16 in
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q16:int128`; `q17:int128`; `q18:int128`; `q19:int128`;
    `q20:int128`;
    `q21:int128`; `q22:int128`; `q23:int128`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  (*** Store the u row to the stack and reload it as 32-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--4) THEN
  HINV_W32_FROM_Q_TAC "s4" [0;16;32;48;64;80;96;112] THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (5--54) THEN

  (*** The packed words represent the signed radix-2^30 value ***)

  FIRST_ASSUM(MP_TAC o CONV_RULE HINV_NORM_CONV o
    check
      (fun th ->
        concl th =
          `hinv_norm 16 [q16:int128;q17;q18;q19;q20;q21;q22;q23]`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_conj (map (fun w -> mk_binop `(<):num->num->bool`
      (mk_comb(`val:int32->num`,w)) `2 EXP 30`) (butlast hinv_fr_limbs)))
  ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    ASM_SIMP_TAC[GSYM HINV_IVAL_NONNEG] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC packth THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_eq(`hinv_val 16 [q16:int128;q17;q18;q19;q20;q21;q22;q23] 0`,
                      rand(rand(concl packth))))
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV HNEON_VALC) THEN ASM_SIMP_TAC[HINV_IVAL_NONNEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (r,v) -> HINV_ABBREV_READ_TAC r `s54:armstate` v)
   [`X2`,"x2v"; `X3`,"x3v"; `X4`,"x4v"; `X5`,"x5v"; `X6`,"x6v"; `X7`,"x7v";
    `X8`,"x8v"; `X9`,"x9v"] THEN

  (*** Add 64 * p to make it nonnegative ***)

  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC [56;58;60;62;64;66;68;70] (55--70) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
      2 EXP 448 * val(sum_s70:int64)):int =
    hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0 + &64 * &p_448`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
      2 EXP 448 * val(sum_s70:int64) +
      2 EXP 512 * bitval carry_s70 =
      val(x2v:int64) + 2 EXP 64 * val(x3v:int64) +
      2 EXP 128 * val(x4v:int64) + 2 EXP 192 * val(x5v:int64) +
      2 EXP 256 * val(x6v:int64) + 2 EXP 320 * val(x7v:int64) +
      2 EXP 384 * val(x8v:int64) + 2 EXP 448 * val(x9v:int64) + 64 * p_448`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; p_448; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `x9v:int64` IVAL_VAL) THEN
    MP_TAC(ISPEC `sum_s70:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `[sum_s56:int64; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
              sum_s68]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 16 [q16:int128;q17;q18;q19;q20;q21;q22;q23] 0) <=
         &36 * &p_448`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) =
        `hinv_val 16 [q16:int128;q17;q18;q19;q20;q21;q22;q23] 0`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ival(x9v:int64)`))
        (concl th))) THEN
    REWRITE_TAC[p_448] THEN
    BOOL_CASES_TAC `carry_s70:bool` THEN
    BOOL_CASES_TAC `bit 63 (x9v:int64)` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** First fold of the top word ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
   [78;80;81;82;83;84;85;86;87;88] (71--89) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_NOCARRY0; BITVAL_CLAUSES]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s82; sum_s83; sum_s84; sum_s85; sum_s86; sum_s87;
                       sum_s88] +
    2 EXP 448 * bitval carry_s88 =
    bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
    val(sum_s70:int64) * (2 EXP 448 - p_448)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Second fold ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
   [97;99;100;101;102;103;104;105;106;107] (90--108) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_NOCARRY0; BITVAL_CLAUSES]) THEN
  SUBGOAL_THEN
   `2 EXP 64 <= val(sum_s82:int64) + bitval carry_s88 <=>
    carry_s101`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL; th])) THENL
   [MATCH_MP_TAC HINV_CARRY_LE THEN EXISTS_TAC `sum_s101:int64` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s101; sum_s102; sum_s103; sum_s104; sum_s105;
                       sum_s106; sum_s107] +
    2 EXP 448 * bitval carry_s107 =
    bignum_of_wordlist [sum_s82; sum_s83; sum_s84; sum_s85; sum_s86; sum_s87;
                       sum_s88] +
    bitval carry_s88 * (2 EXP 448 - p_448)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** After the two folds the value fits in 7 words ***)

  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
    2 EXP 448 * val(sum_s70:int64) <= 100 * p_448`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
       `&(bignum_of_wordlist [sum_s56:int64; sum_s58; sum_s60; sum_s62;
                              sum_s64; sum_s66;
              sum_s68] +
          2 EXP 448 * val(sum_s70:int64)):int`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 16 [q16:int128;q17;q18;q19;q20;q21;q22;q23] 0) <=
         &36 * &p_448`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s107` ASSUME_TAC THENL
   [MP_TAC(SPEC `[sum_s56:int64; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
              sum_s68]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    MP_TAC(SPEC `[sum_s82:int64; sum_s83; sum_s84; sum_s85; sum_s86; sum_s87;
              sum_s88]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    MP_TAC(SPEC `[sum_s101:int64; sum_s102; sum_s103; sum_s104; sum_s105;
              sum_s106; sum_s107]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
       `bignum_of_wordlist [sum_s101:int64; sum_s102; sum_s103;
                            sum_s104; sum_s105;
              sum_s106; sum_s107] +
        2 EXP 448 * bitval carry_s107`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
       `bignum_of_wordlist [sum_s82:int64; sum_s83; sum_s84; sum_s85;
                            sum_s86; sum_s87;
              sum_s88] +
        2 EXP 448 * bitval carry_s88`)) THEN
    UNDISCH_TAC
     `bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
      2 EXP 448 * val(sum_s70:int64) <= 100 * p_448` THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOOL_CASES_TAC `carry_s88:bool` THEN
    BOOL_CASES_TAC `carry_s107:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
    2 EXP 448 * val(sum_s70:int64) =
    bignum_of_wordlist [sum_s101; sum_s102; sum_s103; sum_s104; sum_s105;
                       sum_s106; sum_s107] +
    (val(sum_s70:int64) + bitval carry_s88) * p_448`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~carry_s107`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
       `bignum_of_wordlist [sum_s101:int64; sum_s102; sum_s103;
                            sum_s104; sum_s105;
              sum_s106; sum_s107] +
        2 EXP 448 * bitval carry_s107`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) =
       `bignum_of_wordlist [sum_s82:int64; sum_s83; sum_s84; sum_s85;
                            sum_s86; sum_s87;
              sum_s88] +
        2 EXP 448 * bitval carry_s88`)) THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    BOOL_CASES_TAC `carry_s88:bool` THEN
    BOOL_CASES_TAC `carry_s107:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Final conditional subtraction of p ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC [110;112;114;116;118;120;122]
    (109--129) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s101; sum_s102; sum_s103; sum_s104; sum_s105;
                       sum_s106; sum_s107] MOD p_448 =
    bignum_of_wordlist
     [if ~carry_s122 then sum_s110 else sum_s101;
      if ~carry_s122 then sum_s112 else sum_s102;
      if ~carry_s122 then sum_s114 else sum_s103;
      if ~carry_s122 then sum_s116 else sum_s104;
      if ~carry_s122 then sum_s118 else sum_s105;
      if ~carry_s122 then sum_s120 else sum_s106;
      if ~carry_s122 then sum_s122 else sum_s107]`
  ASSUME_TAC THENL
   [ABBREV_TAC
    `dd = bignum_of_wordlist [sum_s101; sum_s102; sum_s103; sum_s104; sum_s105;
                       sum_s106; sum_s107]` THEN
    SUBGOAL_THEN `dd < 2 EXP 448` ASSUME_TAC THENL
     [EXPAND_TAC "dd" THEN
      MP_TAC(SPEC `[sum_s101:int64; sum_s102; sum_s103; sum_s104; sum_s105;
              sum_s106; sum_s107]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
      REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 7`; `if dd < p_448 then &dd else &dd - &p_448:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_448] THEN
      UNDISCH_TAC `dd < 2 EXP 448` THEN ARITH_TAC] THEN
    SUBGOAL_THEN `carry_s122 <=> dd < p_448` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
      EXPAND_TAC "dd" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_448;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "dd" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN

  (*** Store the result and finish the arithmetic ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (130--133) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     is_binary "MOD" (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s101; sum_s102; sum_s103; sum_s104; sum_s105;
                       sum_s106; sum_s107] MOD p_448 =
    (bignum_of_wordlist [sum_s56; sum_s58; sum_s60; sum_s62; sum_s64; sum_s66;
                       sum_s68] +
     2 EXP 448 * val(sum_s70:int64)) MOD p_448`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_EQ] THEN MATCH_ACCEPT_TAC HINV_ADDKP_CONG;;

let HINV_FINAL_RED_P448 = time prove(hinv_fred_goal, HINV_FRED_P448_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final phase from the loop exit.                                       *)
(* ------------------------------------------------------------------------- *)

let hinv_final_goal = list_mk_forall
 ([`n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p448,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3768) (stackpointer,128) /\
  nonoverlapping (word pc,3768) (z,56) /\
  nonoverlapping (z,56) (stackpointer,128)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
            read PC s = word(pc + 0xb24) /\ invp 34 s)
       (\s. read PC s = word(pc + 3768) /\
            bignum_from_memory(z,7) s =
            (if p_448 divides n then 0
             else (v0 * inverse_mod p_448 n) MOD p_448))
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26;
                   Q27; Q28] ,,
        MAYCHANGE [memory :> bytes(z,8 * 7);
                   memory :> bytes(stackpointer,128)])`);;

let HINV_FINAL_P448 = time prove
 (hinv_final_goal,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARITH_RULE
   `~(34 = 0) /\ 30 * 34 - 17 = 1003 /\ 34 - 34 = 0 /\ 34 + 1 = 35`] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q16:int128`,`read Q16`; `q17:int128`,`read Q17`; `q18:int128`,`read Q18`;
    `q19:int128`,`read Q19`; `q20:int128`,`read Q20`; `q21:int128`,`read Q21`;
    `q22:int128`,`read Q22`; `q23:int128`,`read Q23`] THEN
  ABBREV_TAC `t = (&1:int,&p_448:int,&n rem &p_448:int)` THEN
  SUBGOAL_THEN
   `divstep_f 30 (divstep_d 1003 t,divstep_f 1003 t,divstep_g 1003 t) =
    divstep_f 1033 t`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 1003 t rem &2 = &1 /\
    abs(divstep_d 1003 t) < &2 pow 61 /\
    divstep_f 1003 t rem &2 = &1 /\
    (p_448 divides n ==> divstep_g 1003 t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`1003`; `&1:int`; `&p_448:int`; `&n rem &p_448:int`]
        DIVSTEP_D_BOUND) THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_448] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `f1 = divstep_f 1033 t` THEN
  ABBREV_TAC `d0 = divstep_d 1003 t` THEN
  ABBREV_TAC `f0 = divstep_f 1003 t` THEN
  ABBREV_TAC `g0 = divstep_g 1003 t` THEN

  (*** The hand-over of the last batch to the GPR recovery ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--7) THEN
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

  ARM_STEPS_TAC CORE_INV_P448_EXEC (8--10) THEN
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
  ARM_STEPS_TAC CORE_INV_P448_EXEC (11--17) THEN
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
                `q16:int128`; `q17:int128`; `q18:int128`; `q19:int128`;
                `q20:int128`; `q21:int128`; `q22:int128`; `q23:int128`;
                `&35 * &p_448:int`; `pc:num`] HINV_FINAL_UV_P448) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV;
    ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s18"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_448]) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> t = `mu:int` || t = `mu':int`)) (concl th)
    then REWRITE_RULE
     [ASSUME `ival(iword(if bsgn then --su else su):int32) =
              (if bsgn then --su else su)`;
      ASSUME `ival(iword(if bsgn then --sv else sv):int32) =
              (if bsgn then --sv else sv)`] th
    else th) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s18:armstate`))))
   [`uu16:int128`,`read Q16`; `uu17:int128`,`read Q17`;
    `uu18:int128`,`read Q18`; `uu19:int128`,`read Q19`;
    `uu20:int128`,`read Q20`; `uu21:int128`,`read Q21`;
    `uu22:int128`,`read Q22`; `uu23:int128`,`read Q23`] THEN
  MP_TAC(SPECL [`z:int64`; `uu16:int128`; `uu17:int128`; `uu18:int128`;
                `uu19:int128`; `uu20:int128`; `uu21:int128`; `uu22:int128`;
                `uu23:int128`; `pc:num`; `stackpointer:int64`]
               HINV_FINAL_RED_P448) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&35 * &p_448 + &p_448:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
        `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
        `if bsgn then --su else su:int`; `if bsgn then --sv else sv:int`;
        `&1:int`; `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS; INT_MUL_LID];
      INT_ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s19"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The mathematics of the result ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC `r = read (memory :> bytes (z,8 * 7)) s19` THEN
  ABBREV_TAC
    `uu = hinv_val 16 [uu16; uu17; uu18; uu19; uu20; uu21; uu22; uu23] 0` THEN
  SUBGOAL_THEN `r < p_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`uu:int`; `&p_448:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; p_448] THEN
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
     [`hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
      `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
      `if bsgn then --su else su:int`; `&1:int`; `mu:int`] THEN
    REWRITE_TAC[HINV_COPRIME2_P448; INT_MUL_LID] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        rand(concl th) =
          `&p_448 divides hinv_val 16
           [q16;q17;q18;q19;q20;q21;q22;q23] 0`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `(if bsgn then --sv else sv:int) = &0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          lhand(concl th) = `(sv:int) = &0`)) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          lhand(concl th) = `&2 pow 30 * uu:int`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC HINV_RESULT_FROM_CONG THEN ASM_REWRITE_TAC[PRIME_P448] THEN
  SUBGOAL_THEN `coprime(p_448,n)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(p_448 divides n)`) THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448]; ALL_TAC] THEN
  MP_TAC(SPECL [`&p_448:int`; `&n rem &p_448:int`; `448`; `1033`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[p_448] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `gcd(&p_448,&n rem &p_448) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    MP_TAC(ASSUME `coprime(p_448,n)`) THEN SIMP_TAC[GSYM num_coprime];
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
  MP_TAC(SPECL [`&p_448:int`; `&v0:int`; `&n:int`; `f0:int`; `g0:int`; `&1:int`;
                `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 0`;
                `hinv_val 16 [q16;q17;q18;q19;q20;q21;q22;q23] 1`;
                `uu:int`; `if bsgn then --su else su:int`;
                `if bsgn then --sv else sv:int`; `30`;
                `mu:int`] HINV_UV_CONG) THEN
  ASM_REWRITE_TAC[HINV_COPRIME2_P448; LE_REFL; INT_MUL_RID;
                  ARITH_RULE `30 - 30 = 0`; INT_POW; INT_MUL_LID] THEN
  DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`uu:int`; `&p_448:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&v0 == &n * uu:int) (mod &p_448)` THEN
  SPEC_TAC(`uu rem &p_448`,`w:int`) THEN SPEC_TAC(`&p_448:int`,`q:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The full correctness theorems.                                            *)
(* ------------------------------------------------------------------------- *)

let HINV_INIT_P448_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_INIT_P448);;

let HINV_LOOP_P448_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_LOOP_P448);;

let HINV_FINAL_P448_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_FINAL_P448);;

let hinv_core_iv =
  let iv = subst [`1`,`v0:num`] hinv_inv_p448 in
  let gvs,bod = strip_abs iv in
  list_mk_abs(gvs,mk_conj(bod,`read ZF s <=> i = 34`));;

let hinv_core_goal =
 `!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,3768); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,3768) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 3768) /\
                  bignum_from_memory(z,7) s =
                  (if p_448 divides n then 0 else inverse_mod p_448 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,128)])`;;

let CORE_INV_P448_CORRECT = time prove
 (hinv_core_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `34` `pc + 0x380` `pc + 0xb20` hinv_core_iv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: reduction, packing and the first batch ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[C_ARGUMENTS]
     (SPECL [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`]
            HINV_INIT_P448_B)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`i:num`; `n:num`; `1`; `z:int64`; `pc:num`;
                  `stackpointer:int64`] HINV_LOOP_P448_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P448_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** Loop exit and the final phase ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P448_EXEC [1] THEN
    MP_TAC(SPECL [`n:num`; `1`; `z:int64`; `pc:num`; `stackpointer:int64`]
                 HINV_FINAL_P448_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s2"] THEN
    SUBGOAL_THEN `(1 * inverse_mod p_448 n) MOD p_448 = inverse_mod p_448 n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC MOD_LT THEN
      REWRITE_TAC[INVERSE_MOD_BOUND; p_448] THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]]);;

let BIGNUM_INV_P448_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,0xed4); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,0xed4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0xec4) /\
                  bignum_from_memory(z,7) s =
                  (if p_448 divides n then 0 else inverse_mod p_448 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,128)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p448_mc,BIGNUM_INV_P448_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p448_mc`,
       CORE_INV_P448_CORRECT)
      [`read X0 s`; `read X1 s`;
       `read (memory :> bytes(read X1 s,8 * 7)) s`;
       `pc + 0xc`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 160),160))
            [word pc,0xed4; z,8 * 7; x,8 * 7] /\
        nonoverlapping (word pc,0xed4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory(x,7) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory(z,7) s =
                  (if p_448 divides n then 0 else inverse_mod p_448 n))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                    memory :> bytes(word_sub stackpointer (word 160),160)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P448_EXEC BIGNUM_INV_P448_CORRECT
   `[X19;X20;X21;X22]` 160);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The core is split at the loop as in the correctness proof: the            *)
(* initialization and the first batch of divsteps up to the loop head        *)
(* pc + 0x380, then 34 iterations of the loop body, which ends with the bne  *)
(* (whose fall-through is pc + 0xb24), then the final phase. All the code is *)
(* simulated directly. The invariant knows only SP, X20 (the result pointer) *)
(* and X21 (the loop counter), so the values of the other registers, which   *)
(* depend on the input, are dropped by the simulator as soon as they are     *)
(* computed; only the addresses of the memory accesses and the branches are  *)
(* tracked, and they depend only on x, z, pc, stackpointer and the loop      *)
(* counter.                                                                  *)

let CORE_INV_P448_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,128))
              [(word pc,0xeb8); (z,8 * 7); (x,8 * 7)] /\
          nonoverlapping (word pc,0xeb8) (z,8 * 7)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (12,16) bignum_inv_p448_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0xeb8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,56; z,56; stackpointer,128]
                          [z,56; stackpointer,128]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17;
                           X19; X20; X21; X22] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                           memory :> bytes(stackpointer,128)])`,

  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z pc stackpointer)
        (APPEND
          (ENUMERATEL 34 (f_ev_loop x z pc stackpointer))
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

  ENSURES_EVENTS_WHILE_UP2_TAC `34` `pc + 0x380` `pc + 0xb24`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(34 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initialization and the first batch of divsteps ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P448_EXEC (1--224) THEN
    REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body. Before the bne, the counter and the zero flag set
         by the subs are put in terms of i, so that the next PC and the
         event of the branch are functions of i only ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P448_EXEC (1--488) THEN
    SUBGOAL_THEN
     `word_sub (word (34 - i)) (word 1):int64 = word(34 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `34 - (i + 1) = (34 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 34 ==> 1 <= 34 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word(34 - (i + 1)):int64) = 34 - (i + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 34` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ARITH_RULE `34 - (i + 1) = 0 <=> ~(i + 1 < 34)`]) THEN
    ARM_STEPS_TAC CORE_INV_P448_EXEC [489] THEN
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
    ARM_STEPS_TAC CORE_INV_P448_EXEC (1--229) THEN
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

let BIGNUM_INV_P448_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,0xed4); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,0xed4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0xec4) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,56; z,56; stackpointer,128]
                                            [z,56; stackpointer,128]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,128)])`,
  ASSUME_CALLEE_SAFETY_TAC CORE_INV_P448_SAFE "H_CORE_SAFE" THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`]
   THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "H_CORE_SAFE" (fun safe_th -> ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p448_mc,BIGNUM_INV_P448_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p448_mc`,
       safe_th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       `pc + 0xc`; `stackpointer:int64`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_inv_p448" subroutine_signatures)
    BIGNUM_INV_P448_SUBROUTINE_CORRECT
    BIGNUM_INV_P448_EXEC;;

let BIGNUM_INV_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 160),160))
           [word pc,0xed4; z,8 * 7; x,8 * 7] /\
           nonoverlapping (word pc,0xed4) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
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
                         f_events x z pc (word_sub stackpointer (word 160))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; z,56;
                          word_sub stackpointer (word 160),160]
                         [z,56;
                          word_sub stackpointer (word 160),160]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 160),160)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P448_EXEC BIGNUM_INV_P448_SAFE
   `[X19;X20;X21;X22]` 160 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Restore the early rewrite rules saved by hinv_early_rewrites_begin().    *)

hinv_early_rewrites_end();;
