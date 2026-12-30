(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inversion modulo p_25519, the field characteristic for curve25519.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/hybrid_inverse.ml";;

(* The proofs below need 128-bit memory reads whole: see the comment on    *)
(* hinv_early_rewrites_begin in arm/proofs/utils/hybrid_inverse.ml.        *)

hinv_early_rewrites_begin();;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/curve25519/bignum_inv_p25519.o";;
 ****)

let bignum_inv_p25519_mc = define_assert_from_elf "bignum_inv_p25519_mc" "arm/curve25519/bignum_inv_p25519.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10143ff;       (* arm_SUB SP SP (rvalue (word 80)) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xd37ffcab;       (* arm_LSR X11 X5 63 *)
  0x9240f8a5;       (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  0xd280026e;       (* arm_MOV X14 (rvalue (word 19)) *)
  0x9b0e7d6c;       (* arm_MUL X12 X11 X14 *)
  0x9bce7d6d;       (* arm_UMULH X13 X11 X14 *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9280024b;       (* arm_MOVN X11 (word 18) 0 *)
  0xeb0b004b;       (* arm_SUBS X11 X2 X11 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xfa0c006c;       (* arm_SBCS X12 X3 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d008d;       (* arm_SBCS X13 X4 X13 *)
  0x92f0000e;       (* arm_MOVN X14 (word 32768) 48 *)
  0xfa0e00ae;       (* arm_SBCS X14 X5 X14 *)
  0x9a822162;       (* arm_CSEL X2 X11 X2 Condition_CS *)
  0x9a832183;       (* arm_CSEL X3 X12 X3 Condition_CS *)
  0x9a8421a4;       (* arm_CSEL X4 X13 X4 Condition_CS *)
  0x9a8521c5;       (* arm_CSEL X5 X14 X5 Condition_CS *)
  0xb24077ed;       (* arm_MOV X13 (rvalue (word 1073741823)) *)
  0xd29ffdac;       (* arm_MOV X12 (rvalue (word 65517)) *)
  0xf2a7ffec;       (* arm_MOVK X12 (word 16383) 16 *)
  0xd3407440;       (* arm_UBFM X0 X2 0 29 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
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
  0xd28fffec;       (* arm_MOV X12 (rvalue (word 32767)) *)
  0xd370fca0;       (* arm_LSR X0 X5 48 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90023e0;       (* arm_STR X0 SP (Immediate_Offset (word 64)) *)
  0xf90027ff;       (* arm_STR XZR SP (Immediate_Offset (word 72)) *)
  0xad4007e0;       (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  0xad410fe2;       (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  0x3dc013e4;       (* arm_LDR Q4 SP (Immediate_Offset (word 64)) *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9e670005;       (* arm_FMOV_ItoF Q5 X0 0 *)
  0x6f00e406;       (* arm_MOVI Q6 (word 0) *)
  0x6f00e407;       (* arm_MOVI Q7 (word 0) *)
  0x6f00e410;       (* arm_MOVI Q16 (word 0) *)
  0x6f00e411;       (* arm_MOVI Q17 (word 0) *)
  0xd2994360;       (* arm_MOV X0 (rvalue (word 51739)) *)
  0xf2a50d60;       (* arm_MOVK X0 (word 10347) 16 *)
  0xf2c00260;       (* arm_MOVK X0 (word 19) 32 *)
  0x9e67001f;       (* arm_FMOV_ItoF Q31 X0 0 *)
  0x92407443;       (* arm_AND X3 X2 (rvalue (word 1073741823)) *)
  0xd35efc48;       (* arm_LSR X8 X2 30 *)
  0xd2a80013;       (* arm_MOVZ X19 (word 16384) 16 *)
  0xd286bca2;       (* arm_MOV X2 (rvalue (word 13797)) *)
  0xf2b2f282;       (* arm_MOVK X2 (word 38804) 16 *)
  0xaa1f03e1;       (* arm_MOV X1 XZR *)
  0xd29ffec4;       (* arm_MOV X4 (rvalue (word 65526)) *)
  0xf2a3ffe4;       (* arm_MOVK X4 (word 8191) 16 *)
  0xb2420065;       (* arm_ORR X5 X3 (rvalue (word 4611686018427387904)) *)
  0xd2994369;       (* arm_MOV X9 (rvalue (word 51739)) *)
  0xf2b50d69;       (* arm_MOVK X9 (word 43115) 16 *)
  0x1b097c69;       (* arm_MUL W9 W3 W9 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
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
  0xd2800275;       (* arm_MOV X21 (rvalue (word 19)) *)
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
  0x9e670212;       (* arm_FMOV_ItoF Q18 X16 0 *)
  0x4e181e32;       (* arm_INS_GEN Q18 X17 64 64 *)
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
  0x0f80a253;       (* arm_SMULL_VEC Q19 Q18 (Q0 :> LANE_S 0) 32 *)
  0x4fa02253;       (* arm_SMLAL2_VEC Q19 Q18 (Q0 :> LANE_S 1) 32 *)
  0x0f80aa54;       (* arm_SMULL_VEC Q20 Q18 (Q0 :> LANE_S 2) 32 *)
  0x4fa02a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q0 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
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
  0x0f81a253;       (* arm_SMULL_VEC Q19 Q18 (Q1 :> LANE_S 0) 32 *)
  0x4fa12253;       (* arm_SMLAL2_VEC Q19 Q18 (Q1 :> LANE_S 1) 32 *)
  0x4f621693;       (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  0x4e931a80;       (* arm_UZP1 Q0 Q20 Q19 32 *)
  0x4f225400;       (* arm_SHL_VEC Q0 Q0 2 32 128 *)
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
  0x6f3e0400;       (* arm_USHR_VEC Q0 Q0 2 32 128 *)
  0x0f81aa54;       (* arm_SMULL_VEC Q20 Q18 (Q1 :> LANE_S 2) 32 *)
  0x4fa12a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q1 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x0f82a253;       (* arm_SMULL_VEC Q19 Q18 (Q2 :> LANE_S 0) 32 *)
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
  0x4fa22253;       (* arm_SMLAL2_VEC Q19 Q18 (Q2 :> LANE_S 1) 32 *)
  0x4f621693;       (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  0x4e931a81;       (* arm_UZP1 Q1 Q20 Q19 32 *)
  0x4f225421;       (* arm_SHL_VEC Q1 Q1 2 32 128 *)
  0x6f3e0421;       (* arm_USHR_VEC Q1 Q1 2 32 128 *)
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
  0x0f82aa54;       (* arm_SMULL_VEC Q20 Q18 (Q2 :> LANE_S 2) 32 *)
  0x4fa22a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q2 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x0f83a253;       (* arm_SMULL_VEC Q19 Q18 (Q3 :> LANE_S 0) 32 *)
  0x4fa32253;       (* arm_SMLAL2_VEC Q19 Q18 (Q3 :> LANE_S 1) 32 *)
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
  0x4f621693;       (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  0x4e931a82;       (* arm_UZP1 Q2 Q20 Q19 32 *)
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
  0x9b0e2929;       (* arm_MADD X9 X9 X14 X10 *)
  0x8b097969;       (* arm_ADD X9 X11 (Shiftedreg X9 LSL 30) *)
  0xd35efd29;       (* arm_LSR X9 X9 30 *)
  0x0f83aa54;       (* arm_SMULL_VEC Q20 Q18 (Q3 :> LANE_S 2) 32 *)
  0x4fa32a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q3 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x0f84a253;       (* arm_SMULL_VEC Q19 Q18 (Q4 :> LANE_S 0) 32 *)
  0x4fa42253;       (* arm_SMLAL2_VEC Q19 Q18 (Q4 :> LANE_S 1) 32 *)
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
  0x4f621693;       (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  0x4e931a83;       (* arm_UZP1 Q3 Q20 Q19 32 *)
  0x4f225463;       (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  0x6f3e0463;       (* arm_USHR_VEC Q3 Q3 2 32 128 *)
  0x0f84aa54;       (* arm_SMULL_VEC Q20 Q18 (Q4 :> LANE_S 2) 32 *)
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
  0x4fa42a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q4 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x4f620693;       (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  0x4f5e5675;       (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  0x6ef58694;       (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e931a84;       (* arm_UZP1 Q4 Q20 Q19 32 *)
  0x0f85a253;       (* arm_SMULL_VEC Q19 Q18 (Q5 :> LANE_S 0) 32 *)
  0x4fa52253;       (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 1) 32 *)
  0x4f625674;       (* arm_SHL_VEC Q20 Q19 34 64 128 *)
  0x6f5e0694;       (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0ea12a94;       (* arm_XTN Q20 Q20 32 *)
  0x2f9fa294;       (* arm_UMULL_VEC Q20 Q20 (Q31 :> LANE_S 0) 32 *)
  0x4f625694;       (* arm_SHL_VEC Q20 Q20 34 64 128 *)
  0x6f5e0694;       (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  0x0ea12a95;       (* arm_XTN Q21 Q20 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x2fbfa2b5;       (* arm_UMULL_VEC Q21 Q21 (Q31 :> LANE_S 1) 32 *)
  0x6ef58673;       (* arm_SUB_VEC Q19 Q19 Q21 64 128 *)
  0x0f85aa55;       (* arm_SMULL_VEC Q21 Q18 (Q5 :> LANE_S 2) 32 *)
  0x4fa52a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f86a253;       (* arm_SMULL_VEC Q19 Q18 (Q6 :> LANE_S 0) 32 *)
  0x4fa62253;       (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa5;       (* arm_UZP1 Q5 Q21 Q19 32 *)
  0x4f2254a5;       (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f3e04a5;       (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  0x0f86aa55;       (* arm_SMULL_VEC Q21 Q18 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f87a253;       (* arm_SMULL_VEC Q19 Q18 (Q7 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa72253;       (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa6;       (* arm_UZP1 Q6 Q21 Q19 32 *)
  0x4f2254c6;       (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f87aa55;       (* arm_SMULL_VEC Q21 Q18 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f90a253;       (* arm_SMULL_VEC Q19 Q18 (Q16 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb02253;       (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa7;       (* arm_UZP1 Q7 Q21 Q19 32 *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f90aa55;       (* arm_SMULL_VEC Q21 Q18 (Q16 :> LANE_S 2) 32 *)
  0x4fb02a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f91a253;       (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 0) 32 *)
  0x4fb12253;       (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f4f5694;       (* arm_SHL_VEC Q20 Q20 15 64 128 *)
  0x4ef48673;       (* arm_ADD_VEC Q19 Q19 Q20 64 128 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931ab0;       (* arm_UZP1 Q16 Q21 Q19 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f91aa54;       (* arm_SMULL_VEC Q20 Q18 (Q17 :> LANE_S 2) 32 *)
  0x4fb12a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q17 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x4f620693;       (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f5e5675;       (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  0x6ef58694;       (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  0x4e931a91;       (* arm_UZP1 Q17 Q20 Q19 32 *)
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
  0x54ffc941;       (* arm_BNE (word 2095400) *)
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
  0x9e670132;       (* arm_FMOV_ItoF Q18 X9 0 *)
  0x4e181d12;       (* arm_INS_GEN Q18 X8 64 64 *)
  0x0f85a253;       (* arm_SMULL_VEC Q19 Q18 (Q5 :> LANE_S 0) 32 *)
  0x4fa52253;       (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 1) 32 *)
  0x4f625674;       (* arm_SHL_VEC Q20 Q19 34 64 128 *)
  0x6f5e0694;       (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  0x0ea12a94;       (* arm_XTN Q20 Q20 32 *)
  0x2f9fa294;       (* arm_UMULL_VEC Q20 Q20 (Q31 :> LANE_S 0) 32 *)
  0x4f625694;       (* arm_SHL_VEC Q20 Q20 34 64 128 *)
  0x6f5e0694;       (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  0x0ea12a95;       (* arm_XTN Q21 Q20 32 *)
  0x2fbfa2b5;       (* arm_UMULL_VEC Q21 Q21 (Q31 :> LANE_S 1) 32 *)
  0x6ef58673;       (* arm_SUB_VEC Q19 Q19 Q21 64 128 *)
  0x0f85aa55;       (* arm_SMULL_VEC Q21 Q18 (Q5 :> LANE_S 2) 32 *)
  0x4fa52a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f86a253;       (* arm_SMULL_VEC Q19 Q18 (Q6 :> LANE_S 0) 32 *)
  0x4fa62253;       (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa5;       (* arm_UZP1 Q5 Q21 Q19 32 *)
  0x4f2254a5;       (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  0x6f3e04a5;       (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  0x0f86aa55;       (* arm_SMULL_VEC Q21 Q18 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f87a253;       (* arm_SMULL_VEC Q19 Q18 (Q7 :> LANE_S 0) 32 *)
  0x4fa72253;       (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa6;       (* arm_UZP1 Q6 Q21 Q19 32 *)
  0x4f2254c6;       (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0x0f87aa55;       (* arm_SMULL_VEC Q21 Q18 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f90a253;       (* arm_SMULL_VEC Q19 Q18 (Q16 :> LANE_S 0) 32 *)
  0x4fb02253;       (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa7;       (* arm_UZP1 Q7 Q21 Q19 32 *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0x0f90aa55;       (* arm_SMULL_VEC Q21 Q18 (Q16 :> LANE_S 2) 32 *)
  0x4fb02a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f91a253;       (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 0) 32 *)
  0x4fb12253;       (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 1) 32 *)
  0x4f4f5694;       (* arm_SHL_VEC Q20 Q20 15 64 128 *)
  0x4ef48673;       (* arm_ADD_VEC Q19 Q19 Q20 64 128 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931ab0;       (* arm_UZP1 Q16 Q21 Q19 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f91aa54;       (* arm_SMULL_VEC Q20 Q18 (Q17 :> LANE_S 2) 32 *)
  0x4fb12a54;       (* arm_SMLAL2_VEC Q20 Q18 (Q17 :> LANE_S 3) 32 *)
  0x4f621674;       (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  0x4f620693;       (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  0x4f5e5675;       (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  0x6ef58694;       (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  0x4e931a91;       (* arm_UZP1 Q17 Q20 Q19 32 *)
  0xad001be5;       (* arm_STP Q5 Q6 SP (Immediate_Offset (iword (&0))) *)
  0xad0143e7;       (* arm_STP Q7 Q16 SP (Immediate_Offset (iword (&32))) *)
  0x3d8013f1;       (* arm_STR Q17 SP (Immediate_Offset (word 64)) *)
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
  0x93407c00;       (* arm_SBFM X0 X0 0 31 *)
  0x937ffc01;       (* arm_ASR X1 X0 63 *)
  0xd372c40c;       (* arm_LSL X12 X0 14 *)
  0x93c0c820;       (* arm_EXTR X0 X1 X0 50 *)
  0xab0c00c6;       (* arm_ADDS X6 X6 X12 *)
  0x92804bec;       (* arm_MOVN X12 (word 607) 0 *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xd28001ec;       (* arm_MOV X12 (rvalue (word 15)) *)
  0x9a0c00c6;       (* arm_ADC X6 X6 X12 *)
  0x93c5fccc;       (* arm_EXTR X12 X6 X5 63 *)
  0x9240f8a5;       (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  0xaa1f03e6;       (* arm_MOV X6 XZR *)
  0xd280026f;       (* arm_MOV X15 (rvalue (word 19)) *)
  0x9b0f7d8d;       (* arm_MUL X13 X12 X15 *)
  0x9bcf7d8e;       (* arm_UMULH X14 X12 X15 *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0x93c5fccc;       (* arm_EXTR X12 X6 X5 63 *)
  0x9240f8a5;       (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  0xaa1f03e6;       (* arm_MOV X6 XZR *)
  0xd280026f;       (* arm_MOV X15 (rvalue (word 19)) *)
  0x9b0f7d8d;       (* arm_MUL X13 X12 X15 *)
  0x9bcf7d8e;       (* arm_UMULH X14 X12 X15 *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0x9280024c;       (* arm_MOVN X12 (word 18) 0 *)
  0xeb0c004c;       (* arm_SUBS X12 X2 X12 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xfa0d006d;       (* arm_SBCS X13 X3 X13 *)
  0x9280000e;       (* arm_MOVN X14 (word 0) 0 *)
  0xfa0e008e;       (* arm_SBCS X14 X4 X14 *)
  0x92f0000f;       (* arm_MOVN X15 (word 32768) 48 *)
  0xfa0f00af;       (* arm_SBCS X15 X5 X15 *)
  0x9a822182;       (* arm_CSEL X2 X12 X2 Condition_CS *)
  0x9a8321a3;       (* arm_CSEL X3 X13 X3 Condition_CS *)
  0x9a8421c4;       (* arm_CSEL X4 X14 X4 Condition_CS *)
  0x9a8521e5;       (* arm_CSEL X5 X15 X5 Condition_CS *)
  0xa9000e82;       (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  0xa9011684;       (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&16))) *)
  0x910143ff;       (* arm_ADD SP SP (rvalue (word 80)) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_INV_P25519_EXEC = ARM_MK_EXEC_RULE bignum_inv_p25519_mc;;

let CORE_INV_P25519_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (12,16) bignum_inv_p25519_mc`);;

(* ------------------------------------------------------------------------- *)
(* Constants and their basic properties.                                     *)
(* ------------------------------------------------------------------------- *)

let p_25519 = new_definition `p_25519 = 57896044618658097711785492504343953926634992332820282019728792003956564819949`;;

let PRIME_P25519 = prove
 (`prime p_25519`,
  REWRITE_TAC[p_25519] THEN (CONV_TAC o PRIME_RULE)
   ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31"; "37"; "41";
    "43"; "47"; "53"; "59"; "83"; "97"; "103"; "107"; "127"; "131"; "173";
    "223"; "239"; "353"; "419"; "479"; "487"; "991"; "1723"; "2437"; "3727";
    "4153"; "9463"; "32573"; "37853"; "57467"; "65147"; "75707"; "132049";
    "430751"; "569003"; "1923133"; "8574133"; "2773320623"; "72106336199";
    "1919519569386763"; "31757755568855353";
    "75445702479781427272750846543864801";
    "74058212732561358302231226437062788676166966415465897661863160754340907";
"57896044618658097711785492504343953926634992332820282019728792003956564819949"
]);;

let HINV_DFG_BOUNDS_P25519 = prove
 (`!k n. abs(divstep_f k (&1,&p_25519,&n rem &p_25519)) <= &2 pow 256 /\
         abs(divstep_g k (&1,&p_25519,&n rem &p_25519)) <= &2 pow 256`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `(--B <= x /\ x < B) /\ (--B <= y /\ y < B)
    ==> abs x <= B /\ abs y <= (B:int)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVSTEP_F_BOUNDS; MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
  REWRITE_TAC[INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`n:num`; `p_25519`] MOD_LT_EQ) THEN
  REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let HINV_COPRIME2_P25519 = prove
 (`coprime(&2:int,&p_25519)`,
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; p_25519] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The batch of 30 divsteps in the main loop.                                *)
(* ------------------------------------------------------------------------- *)

let hb_pnum = `&57896044618658097711785492504343953926634992332820282019728792003956564819949:int`;;

let hb_goal = subst [hb_pnum,`p:int`]
 `!d f g finv gm q0 q1 q2 q3 q4 q5 q6 q7 q16 q17 nb B pc stackpointer.
     nb <= 30 /\ d rem &2 = &1 /\ abs(d) < &2 pow 61 /\ f rem &2 = &1 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3364) (stackpointer,32) /\
     hinv_norm 10 [q0;q1;q2;q3;q4] /\
     hinv_val 10 [q0;q1;q2;q3;q4] 0 = f /\
     hinv_val 10 [q0;q1;q2;q3;q4] 1 = g /\
     abs(f) <= &2 pow 256 /\ abs(g) <= &2 pow 256 /\
     hinv_norm 10 [q5;q6;q7;q16;q17] /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= B /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 1) <= B /\
     B + p <= &2 pow 300 /\
     finv < 2 EXP 32 /\
     (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
     gm < 2 EXP 32 /\
     (&gm == g div &2 pow 30 - g rem &2 pow 30 * &finv * f div &2 pow 30)
     (mod (&2 pow 30))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0x3e0) /\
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
               read Q17 s = q17 /\
               read Q31 s = word 82282531355)
          (\s. read PC s = word(pc + 0xab4) /\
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
                hinv_norm 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                              read Q4 s] /\
                hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s] 0 = f' /\
                hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s] 1 = g' /\
                read (memory :> bytes128 stackpointer) s = read Q0 s /\
                read (memory :> bytes128 (word_add stackpointer (word 16))) s =
                read Q1 s) /\
               hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                             read Q17 s] /\
               (let M = divstep_mat nb (d,f,g) in
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                               read Q16 s; read Q17 s] 0 =
                      &2 pow (30 - nb) *
                      (M$1$1 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                       M$1$2 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                      mu * p) /\
                (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                      &2 pow 30 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                               read Q16 s; read Q17 s] 1 =
                      &2 pow (30 - nb) *
                      (M$2$1 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                       M$2$2 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                      mu * p)))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`;;

let hb_start = 0x3e0 and hb_end = 0xab4;;
let hb_total,hb_cls = hinv_tables CORE_INV_P25519_EXEC 0x150 hb_start hb_end;;

let HINV_BATCH_P25519 = time prove
 (hb_goal,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--14) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 1 15 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (24--26) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 2 27 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (36--38) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 3 39 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (48--50) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 4 51 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (60--62) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_NEWTON_RULES) THEN
  MP_TAC(SPEC `fn:int` HINV_NEWTON_X12) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fi:num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 5 63 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (72--74) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 6 75 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (84--86) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 7 87 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (96--98) THEN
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
  HINV_PACKED_DIVSTEP_GEN_TAC CORE_INV_P25519_EXEC hinv_dfg 8 99 THEN
  HNEON_STEP_TAC CORE_INV_P25519_EXEC 108 THEN
  HNEON_STEP_TAC CORE_INV_P25519_EXEC 109 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC [110] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_SXTW_ZX]) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [MATCH_MP HINV_SX_IVAL (ASSUME `ival(hu:int32) = su`)]) THEN
  HNEON_PREP_TAC 10 [`[q0:int128;q1;q2;q3;q4]`;
                     `[q5:int128;q6;q7;q16;q17]`] [] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
     CONV_RULE(READ_MEMORY_SPLIT_CONV 2 THENC HINV_SUBWORD_CONV) o
     check (fun th -> let c = concl th in is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
               Comb(Const("bytes128",_),_))),_) -> true
        | _ -> false)))) THEN
  HINV_STEPS_TAC CORE_INV_P25519_EXEC hb_cls hinv_dfg
   [121,HINV_LOW60_HOOK_TAC; 137,HINV_LOW60_HOOK_TAC; 139,HINV_LOW60_HOOK_TAC;
    155,HINV_LOW60_HOOK_TAC; 156,HINV_LOW60_HOOK_TAC; 172,HINV_SXTW_HOOK_TAC;
    188,HINV_LOW60_HOOK_TAC; 190,HINV_LOW60_HOOK_TAC; 206,HINV_LOW60_HOOK_TAC;
    221,HINV_LOW60_HOOK_TAC; 222,HINV_LOW60_HOOK_TAC] 111 237 THEN
  HINV_STEPS_TAC CORE_INV_P25519_EXEC hb_cls hinv_dfg [240,HINV_REC_HOOK_TAC]
    238 240 THEN
  HINV_VAL_IVAL_TAC THEN
  SUBGOAL_THEN (subst [hinv_zf,`zf:int`; hinv_zg,`zg:int`]
    `(zf:int == fn) (mod (&2 pow 60)) /\ (zg:int == gn) (mod (&2 pow 60))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN HINV_LOW60_TAC [`q0:int128`; `q1:int128`; `q2:int128`;
                                  `q3:int128`; `q4:int128`]; ALL_TAC] THEN
  MP_TAC(SPECL [hinv_zf; hinv_zg; `fn:int`; `gn:int`; `fi:num`] HINV_GAMMA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm':num` (CONJUNCTS_THEN2
    (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th])) STRIP_ASSUME_TAC)) THEN
  HINV_STEPS_TAC CORE_INV_P25519_EXEC hb_cls hinv_dfg [256,HINV_X23_HOOK_TAC]
    241 256 THEN
  HINV_STEPS_TAC CORE_INV_P25519_EXEC hb_cls hinv_dfg [] 257 437 THEN
  HNEON_MAT_PREP_TAC 256 (`[q0:int128;q1;q2;q3;q4]`,`[q5:int128;q6;q7;q16;q17]`)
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
  HNEON_FINISH_K_TAC (19,678152731) ["Q0";"Q1";"Q2";"Q3";"Q4"]
    ["Q5";"Q6";"Q7";"Q16";"Q17"]
    `[q0:int128;q1;q2;q3;q4]` `[q5:int128;q6;q7;q16;q17]`
    (`hu:int32`,`hv:int32`,`hq:int32`,`hr:int32`) (`fn:int`,`gn:int`)
    `B:int` hb_pnum THEN
  EXISTS_TAC `fi:num` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant and one iteration of the loop.                         *)
(* ------------------------------------------------------------------------- *)

(* The loop invariant at the head of iteration i (0 <= i <= 19): the    *)
(* NEON registers have the state after k steps and the GPRs a further nb.  *)
let hinv_inv_p25519 = `\i s.
   read SP s = stackpointer /\
   read X20 s = z /\
   read X21 s = word(19 - i) /\
   read X19 s = word 1073741824 /\
   read Q31 s = word 82282531355 /\
   (let nb = if i = 0 then 18 else 30
    and k = if i = 0 then 0 else 30 * i - 12 in
    let d = divstep_d k (&1,&p_25519,&n rem &p_25519)
    and f = divstep_f k (&1,&p_25519,&n rem &p_25519)
    and g = divstep_g k (&1,&p_25519,&n rem &p_25519) in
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
    hinv_norm 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] /\
    hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] 0 = f /\
    hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] 1 = g /\
    read (memory :> bytes128 stackpointer) s = read Q0 s /\
    read (memory :> bytes128 (word_add stackpointer (word 16))) s =
    read Q1 s /\
    hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s; read Q17 s] /\
    (&v0 * f == &n * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                                  read Q17 s] 0) (mod &p_25519) /\
    (&v0 * g == &n * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                                  read Q17 s] 1) (mod &p_25519) /\
    abs(hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                     read Q17 s] 0) <= &(i + 1) * &p_25519 /\
    abs(hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                     read Q17 s] 1) <= &(i + 1) * &p_25519 /\
    (p_25519 divides n
     ==> &p_25519 divides hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                       read Q16 s; read Q17 s] 0))`;;

let hinv_loop_goal = list_mk_forall
 ([`i:num`; `n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p25519,`invp:num->armstate->bool`]
 `i < 19 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3364) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0x3e0) /\ invp i s)
          (\s. read PC s = word(pc + 0xab8) /\ invp (i + 1) s /\
               (read ZF s <=> i + 1 = 19))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`);;

let HINV_LOOP_P25519 = time prove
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
    `q17:int128`,`read Q17`] THEN
  ABBREV_TAC `t = (&1:int,&p_25519:int,&n rem &p_25519:int)` THEN
  ABBREV_TAC `nb = if i = 0 then 18 else 30` THEN
  ABBREV_TAC `k = if i = 0 then 0 else 30 * i - 12` THEN
  SUBGOAL_THEN `nb <= 30 /\ nb + k = 30 * (i + 1) - 12 /\ k <= 558`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nb"; "k"] THEN UNDISCH_TAC `i < 19` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_d (30 * (i + 1) - 12) t /\
    divstep_f nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_f (30 * (i + 1) - 12) t /\
    divstep_g nb (divstep_d k t,divstep_f k t,divstep_g k t) =
    divstep_g (30 * (i + 1) - 12) t`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVSTEP_DFG_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d k t rem &2 = &1 /\
    abs(divstep_d k t) < &2 pow 61 /\
    divstep_f k t rem &2 = &1 /\
    abs(divstep_f k t) <= &2 pow 256 /\
    abs(divstep_g k t) <= &2 pow 256 /\
    (p_25519 divides n ==> divstep_g k t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[HINV_DFG_BOUNDS_P25519] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`k:num`; `&1:int`; `&p_25519:int`; `&n rem &p_25519:int`]
        DIVSTEP_D_BOUND) THEN
      SUBGOAL_THEN `&k:int <= &558` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = divstep_d (30 * (i + 1) - 12) t` THEN
  ABBREV_TAC `f1 = divstep_f (30 * (i + 1) - 12) t` THEN
  ABBREV_TAC `g1 = divstep_g (30 * (i + 1) - 12) t` THEN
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
                `q0:int128`; `q1:int128`; `q2:int128`; `q3:int128`; `q4:int128`;
                `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`;
                `q17:int128`; `nb:num`; `&(i + 1) * &p_25519:int`; `pc:num`;
                `stackpointer:int64`] HINV_BATCH_P25519) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ASSUME `divstep_d nb (d0,f0,g0) = d1`;
              ASSUME `divstep_f nb (d0,f0,g0) = f1`;
              ASSUME `divstep_g nb (d0,f0,g0) = g1`] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[p_25519; INT_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `i < 19` THEN ARITH_TAC;
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1"] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl))) THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC [2] THEN
  SUBGOAL_THEN `word_sub (word (19 - i)) (word 1):int64 = word(19 - (i + 1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `19 - (i + 1) = (19 - i) - 1`] THEN
    GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 19 ==> 1 <= 19 - i`];
    ALL_TAC] THEN
  VAL_INT64_TAC `19 - (i + 1)` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The invariant for i + 1 ***)

  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_25519]) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `finv':num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `gm':num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `divstep_mat nb (d0,f0,g0)$1$1`;
      `divstep_mat nb (d0,f0,g0)$1$2`; `nb:num`; `mu:int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P25519];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `divstep_mat nb (d0,f0,g0)$2$1`;
      `divstep_mat nb (d0,f0,g0)$2$2`; `nb:num`; `mu':int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P25519];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `divstep_mat nb (d0,f0,g0)$1$1`;
        `divstep_mat nb (d0,f0,g0)$1$2`; `(&2:int) pow (30 - nb)`;
        `mu:int`] THEN
      ASM_SIMP_TAC[INT_POS; INT_POW_LE];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `divstep_mat nb (d0,f0,g0)$2$1`;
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
     [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `divstep_mat nb (d0,f0,g0)$1$1`;
      `(&2:int) pow (30 - nb)`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_P25519];
    UNDISCH_TAC `i < 19` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The initialization and the first batch.                                   *)
(* ------------------------------------------------------------------------- *)

let hinv_init_goal = list_mk_forall
 ([`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`],
  subst [subst [`1`,`v0:num`] hinv_inv_p25519,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3364) (stackpointer,80)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
            read PC s = word pc /\
            read SP s = stackpointer /\
            C_ARGUMENTS [z; x] s /\
            bignum_from_memory (x,4) s = n)
       (\s. read PC s = word(pc + 0x3e0) /\ invp 0 s)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17; X19; X20; X21;
                   X22] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                   Q21; Q31] ,,
        MAYCHANGE [memory :> bytes(stackpointer,80)])`);;

let hinv_init_pnum = num_of_string
  "57896044618658097711785492504343953926634992332820282019728792003956564819949";;

let hinv_init_cls = snd(hinv_tables CORE_INV_P25519_EXEC 0x150 0 0x3e0);;

let HINV_INIT_P25519 = time prove
 (hinv_init_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[SUB_0; ADD_CLAUSES; CONJUNCT1 DIVSTEP_D; CONJUNCT1 DIVSTEP_F;
              CONJUNCT1 DIVSTEP_G] THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 4)) s0` THEN

  (*** Fold bit 255 into the bottom: nn = n MOD 2^255 + 19 * n DIV 2^255 ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--8) THEN
  ABBREV_TAC `hb = n DIV 2 EXP 255` THEN
  SUBGOAL_THEN `hb < 2 /\ val(word_ushr (n_3:int64) 63) = hb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hb" THEN CONJ_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      UNDISCH_TAC `n < 2 EXP (64 * 4)` THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      EXPAND_TAC "n" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[VAL_WORD_USHR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word(0 + val(word_ushr (n_3:int64) 63) * 19):int64 = word(19 * hb) /\
    word((val(word_ushr (n_3:int64) 63) * 19) DIV 2 EXP 64):int64 = word 0`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THEN AP_TERM_TAC THENL
     [ARITH_TAC;
      MATCH_MP_TAC DIV_LT THEN UNDISCH_TAC `hb < 2` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [9;10;11;12] (9--12) THEN
  ABBREV_TAC `nn = bignum_of_wordlist [sum_s9;sum_s10;sum_s11;sum_s12]` THEN
  SUBGOAL_THEN `nn < 2 * p_25519 /\ n MOD p_25519 = nn MOD p_25519`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN
    SUBGOAL_THEN
     `bignum_of_wordlist [sum_s9;sum_s10;sum_s11;sum_s12] =
      n MOD 2 EXP 255 + 19 * hb`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `bignum_of_wordlist [sum_s9;sum_s10;sum_s11;sum_s12] +
        2 EXP 256 * bitval carry_s12 + 2 EXP 255 * hb = n + 19 * hb`
      MP_TAC THENL
       [SUBGOAL_THEN `&(val(word(19 * hb):int64)):real = &19 * &hb`
        MP_TAC THENL
         [REWRITE_TAC[VAL_WORD; DIMINDEX_64; REAL_OF_NUM_CLAUSES] THEN
          MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `hb < 2` THEN
          CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `&(val(word_and (n_3:int64) (word 9223372036854775807))) +
          &2 pow 63 * &hb = &(val n_3):real`
        MP_TAC THENL
         [REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
          REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            concl th = `val(word_ushr (n_3:int64) 63) = hb`)) THEN
          REWRITE_TAC[VAL_WORD_USHR; REAL_OF_NUM_CLAUSES] THEN
          MP_TAC(SPECL [`val(n_3:int64)`; `2 EXP 63`] DIVISION) THEN
          CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "n" THEN
        REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
        ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPECL [`n:num`; `2 EXP 255`] DIVISION) THEN
      ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
      UNDISCH_TAC `hb < 2` THEN
      BOOL_CASES_TAC `carry_s12:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `2 EXP 255`] DIVISION) THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    ABBREV_TAC `r = n MOD 2 EXP 255` THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[p_25519] THEN UNDISCH_TAC `hb < 2` THEN
      UNDISCH_TAC `r < 2 EXP 255` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      SUBGOAL_THEN `hb * 2 EXP 255 + r = hb * p_25519 + (r + 19 * hb)`
      SUBST1_TAC THENL
       [REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
        REWRITE_TAC[MOD_MULT_ADD]]];
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN

  (*** Conditional subtraction of p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [14;16;18;20] (13--24) THEN
  SUBGOAL_THEN
   `nn MOD p_25519 =
    bignum_of_wordlist
     [if ~carry_s20 then sum_s14 else sum_s9;
      if ~carry_s20 then sum_s16 else sum_s10;
      if ~carry_s20 then sum_s18 else sum_s11;
      if ~carry_s20 then sum_s20 else sum_s12]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 4`; `if nn < p_25519 then &nn else &nn - &p_25519:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `carry_s20 <=> nn < p_25519` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      EXPAND_TAC "nn" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_25519;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "nn" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_25519] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `nn MOD p_25519`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     lhs(concl th) = `n MOD p_25519`)) THEN
  DISCH_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`g_0 = if ~carry_s20 then sum_s14 else sum_s9:int64`;
    `g_1 = if ~carry_s20 then sum_s16 else sum_s10:int64`;
    `g_2 = if ~carry_s20 then sum_s18 else sum_s11:int64`;
    `g_3 = if ~carry_s20 then sum_s20 else sum_s12:int64`] THEN

  (*** Packing of the 30-bit limbs of f and g, and the setup ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (25--59) THEN
  HINV_Q_FROM_64_TAC "s59" [0;16;32;48;64] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (60--62) THEN
  HINV_INIT_FG_TAC 10 ["Q0";"Q1";"Q2";"Q3";"Q4"] hinv_init_pnum hinv_init_gtm
    "s62" THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (63--84) THEN
  HINV_UV_CONST_TAC "s84" THEN
  SUBGOAL_THEN `g_0:int64 = iword(&n rem &p_25519)`
   (fun th -> HINV_GPR_RULE_TAC (REWRITE_RULE[th])) THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IWORD_BIGNUM_LOW]; ALL_TAC] THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_AND_M30_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ORR_2E62]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32; HINV_USHR30_ZX]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_WORD_MULC_32]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_32_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ZX_IWORD_64_32]) THEN
  SUBGOAL_THEN
   `read X1 s84 = iword(divstep_cw 0 (&1,&p_25519,&n rem &p_25519)) /\
    read X4 s84 = iword(divstep_hw 0 (&1,&p_25519,&n rem &p_25519)) /\
    read X5 s84 = iword(divstep_gw 0 (&1,&p_25519,&n rem &p_25519))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1 DIVSTEP_CW; CONJUNCT1 DIVSTEP_HW;
                    CONJUNCT1 DIVSTEP_GW] THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_IWORD];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
      is_eq c && mem (lhs c) [`read X1 s84`; `read X4 s84`;
                              `read X5 s84`]))) THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN `(&1:int) rem &2 = &1 /\ (&p_25519:int) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN

  (*** The first batch of 18 divsteps, and the loop counter ***)

  HINV_STEPS_TAC CORE_INV_P25519_EXEC hinv_init_cls
    (`&1:int`,`&p_25519:int`,`&n rem &p_25519`) [94,
     HINV_XREG_RULE_TAC "X22"
      (REWRITE_RULE[HINV_ZX_IWORD_64_32; HINV_USHR30_ZX]) THEN
     HINV_XREG_RULE_TAC "X22"
      (REWRITE_RULE[INT_ARITH `&1073741824:int = &2 pow 30`;
                    INT_ARITH `&4294967296:int = &2 pow 32`]) THEN
     MP_TAC(SPECL [`&n rem &p_25519`;
                   `(&n rem &p_25519 rem &2 pow 30 * &2825636379)
                    rem &2 pow 32`;
                   `&p_25519:int`; `2543072741`;
                   `2825636379`] HINV_INIT_GAMMA) THEN
     ANTS_TAC THENL
      [REWRITE_TAC[INT_REM_MOD_SELF] THEN
       REWRITE_TAC[p_25519; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
       ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `gm:num` (CONJUNCTS_THEN2
       (fun th -> HINV_GPR_RULE_TAC(REWRITE_RULE[th]))
         STRIP_ASSUME_TAC))] 85 247 THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC [248] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The final mathematics ***)

  CONJ_TAC THENL
   [EXISTS_TAC `2543072741` THEN
    CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[p_25519; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    EXISTS_TAC `gm:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_25519]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[HINV_VAL_JOIN4; INT_OF_NUM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hinv_norm 10 [word 4294967296; word 0; word 0; word 0; word 0] /\
    hinv_val 10 [word 4294967296; word 0; word 0; word 0; word 0] 0 = &0 /\
    hinv_val 10 [word 4294967296; word 0; word 0; word 0; word 0] 1 = &1`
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
   [SPEC_TAC(`&p_25519:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[p_25519; INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV]));;

(* ------------------------------------------------------------------------- *)
(* The final update of u, and the final reduction.                           *)
(* ------------------------------------------------------------------------- *)

let hf_goal = subst [hb_pnum,`p:int`]
 `!ma0 ma1 mb0 mb1 q5 q6 q7 q16 q17 B pc.
     abs(ival(ma0:int32)) + abs(ival(mb0:int32)) <= &2 pow 30 /\
     abs(ival(ma1:int32)) + abs(ival(mb1:int32)) <= &2 pow 30 /\
     hinv_norm 10 [q5;q6;q7;q16;q17] /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= B /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 1) <= B /\
     B + p <= &2 pow 300
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0xb00) /\
               read Q18 s = word_join (word_join mb1 mb0:int64)
                                      (word_join ma1 ma0:int64) /\
               read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7 /\
               read Q16 s = q16 /\ read Q17 s = q17 /\
               read Q31 s = word 82282531355)
          (\s. read PC s = word(pc + 0xbe0) /\
               hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                             read Q17 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 0 =
                     (ival ma0 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                      ival mb0 * hinv_val 10 [q5;q6;q7;q16;q17] 1) + mu * p) /\
               (?mu. &0 <= mu /\ mu < &2 pow 30 /\
                     &2 pow 30 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 1 =
                     (ival ma1 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                      ival mb1 * hinv_val 10 [q5;q6;q7;q16;q17] 1) + mu * p))
          (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21])`;;

let HINV_FINAL_UV_P25519 = time prove
 (hf_goal,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 10 [`[q5:int128;q6;q7;q16;q17]`] [] THEN
  HNEON_PREP_UV_TAC (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun c -> HNEON_STEP_TAC CORE_INV_P25519_EXEC c) (1--56) THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_UV_K_TAC (19,678152731) 10 ["Q5";"Q6";"Q7";"Q16";"Q17"]
    `[q5:int128;q6;q7;q16;q17]`
    (`ma0:int32`,`mb0:int32`,`ma1:int32`,`mb1:int32`) `B:int` hb_pnum);;

let hinv_fred_goal =
 `!z q5 q6 q7 q16 q17 pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,3364) (stackpointer,80) /\
     nonoverlapping (word pc,3364) (z,32) /\
     nonoverlapping (z,32) (stackpointer,80) /\
     hinv_norm 10 [q5;q6;q7;q16;q17] /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= &21 * &p_25519
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0xbe0) /\
               read SP s = stackpointer /\ read X20 s = z /\
               read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7 /\
               read Q16 s = q16 /\ read Q17 s = q17)
          (\s. read PC s = word(pc + 3364) /\
               &(bignum_from_memory(z,4) s) =
               hinv_val 10 [q5;q6;q7;q16;q17] 0 rem &p_25519)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,80)])`;;

let HINV_PACK_10 = HINV_PACK_RULE 10;;

let hinv_fr_limbs = hinv_fr_limbs_of
 [`q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`; `q17:int128`];;

(* ------------------------------------------------------------------------- *)
(* Folding the bits from 255 up back into the bottom (times 19).             *)
(* ------------------------------------------------------------------------- *)

let HINV_AND63 = prove
 (`!x:int64. val(word_and x (word 9223372036854775807)) = val x MOD 2 EXP 63`,
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD]);;

let HINV_EXTR63 = prove
 (`!h:int64 l:int64.
        val h < 2 EXP 63
        ==> val(word_subword (word_join h l:int128) (63,64):int64) =
            2 * val h + val l DIV 2 EXP 63`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ISPEC `l:int64` VAL_BOUND_64) THEN
  ABBREV_TAC `a = val(h:int64)` THEN ABBREV_TAC `b = val(l:int64)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(18446744073709551616 * a + b) MOD
    340282366920938463463374607431768211456 =
    (2 * a) * 9223372036854775808 + b`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `18446744073709551616 * a + b = (2 * a) * 9223372036854775808 + b`
    (fun th -> REWRITE_TAC[GSYM th]) THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `a < 2 EXP 63` THEN UNDISCH_TAC `b < 2 EXP 64` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; ARITH_EQ] THEN
  MATCH_MP_TAC MOD_LT THEN
  SUBGOAL_THEN `b DIV 9223372036854775808 < 2` MP_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN UNDISCH_TAC `b < 2 EXP 64` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    UNDISCH_TAC `a < 2 EXP 63` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let HINV_FOLD255_TAC ex a il q (asl,w as gl) =
  let tm s = parse_term s in
  let sn k = "sum_s" ^ string_of_int k in
  let ws l = "[" ^ String.concat ";" l ^ "]" in
  let ol = map sn ((a+6)--(a+9)) in
  let i0 = el 0 il and i1 = el 1 il and i2 = el 2 il and i3 = el 3 il in
  let i4 = if length il = 5 then el 4 il else "word 0" in
  let ct = "carry_s" ^ string_of_int (a+9) in
  let qe =
    "val(word_subword (word_join ("^i4^":int64) ("^i3^
      ":int64):int128) (63,64):int64)" in
  let qf = "2 * val("^i4^":int64) + val("^i3^":int64) DIV 2 EXP 63 = "^q in
  (ARM_STEPS_TAC ex (a--(a+5)) THEN
   ABBREV_TAC (tm (q^" = "^qe)) THEN
   SUBGOAL_THEN (tm qf) ASSUME_TAC THENL
    [EXPAND_TAC q THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC HINV_EXTR63 THEN
     UNDISCH_TAC (tm ("val("^i4^":int64) < 2 EXP 58")) THEN
     CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN (tm (q^" < 2 EXP 59")) ASSUME_TAC THENL
    [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = tm qf)) THEN
     SUBGOAL_THEN (tm ("val("^i3^":int64) DIV 2 EXP 63 < 2")) MP_TAC THENL
      [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
       MP_TAC(ISPEC (tm (i3^":int64")) VAL_BOUND_64) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
       UNDISCH_TAC (tm ("val("^i4^":int64) < 2 EXP 58")) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
     ALL_TAC] THEN
   SUBGOAL_THEN
    (tm ("word(0 + "^q^" * 19):int64 = word(19 * "^q^") /\\ "^
         "word(("^q^" * 19) DIV 2 EXP 64):int64 = word 0"))
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
    [CONJ_TAC THEN AP_TERM_TAC THENL
      [ARITH_TAC;
       MATCH_MP_TAC DIV_LT THEN UNDISCH_TAC (tm (q^" < 2 EXP 59")) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
     ALL_TAC] THEN
   ARM_ACCSTEPS_TAC ex ((a+6)--(a+9)) ((a+6)--(a+10)) THEN
   SUBGOAL_THEN
    (tm ("~"^ct^" /\\ "^
         "bignum_of_wordlist "^ws ol^" + p_25519 * "^q^" = "^
         "bignum_of_wordlist "^ws [i0;i1;i2;i3;i4]^" /\\ "^
         "bignum_of_wordlist "^ws ol^" < 2 EXP 255 + 19 * "^q))
   STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN
      (tm ("&(bignum_of_wordlist "^ws ol^") + &2 pow 256 * &(bitval "^ct^") = "^
           "&(val("^i0^":int64)) + &2 pow 64 * &(val("^i1^":int64)) + "^
           "&2 pow 128 * &(val("^i2^":int64)) + "^
           "&2 pow 192 * &(val("^i3^
             ":int64) MOD 2 EXP 63) + &19 * &"^q^":real"))
     MP_TAC THENL
      [SUBGOAL_THEN (tm ("&(val(word(19 * "^q^"):int64)):real = &19 * &"^q))
       MP_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64; REAL_OF_NUM_CLAUSES] THEN
         MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC (tm (q^" < 2 EXP 59")) THEN
         CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
         ALL_TAC] THEN
       RULE_ASSUM_TAC(REWRITE_RULE[HINV_AND63]) THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
       REWRITE_TAC[VAL_WORD_0] THEN REAL_ARITH_TAC;
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o REWRITE_RULE[REAL_OF_NUM_CLAUSES]) THEN
     MP_TAC(SPECL [tm ("val("^i3^":int64)"); `2 EXP 63`] DIVISION) THEN
     MAP_EVERY (fun t -> MP_TAC(ISPEC (tm (t^":int64")) VAL_BOUND_64))
      [i0; i1; i2] THEN
     FIRST_ASSUM(MP_TAC o check (fun th -> concl th = tm qf)) THEN
     UNDISCH_TAC (tm (q^" < 2 EXP 59")) THEN
     BOOL_CASES_TAC (tm (ct^":bool")) THEN
     REWRITE_TAC[BITVAL_CLAUSES; bignum_of_wordlist; p_25519; VAL_WORD_0] THEN
     CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
     ALL_TAC] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[ASSUME (tm ("~"^ct)); BITVAL_CLAUSES]) THEN
   ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)) gl;;

let HINV_FRED_P25519_TAC =
  let packth = INST (zip hinv_fr_limbs (hinv_pack_wvars 10)) HINV_PACK_10 in
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`;
    `q17:int128`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  (*** Store the u row to the stack and reload it as 32-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--3) THEN
  HINV_W32_FROM_Q_TAC "s3" [0;16;32;48;64] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (4--35) THEN

  (*** The packed words represent the signed radix-2^30 value ***)

  FIRST_ASSUM(MP_TAC o CONV_RULE HINV_NORM_CONV o
    check (fun th -> concl th = `hinv_norm 10 [q5:int128;q6;q7;q16;q17]`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_conj (map (fun w -> mk_binop `(<):num->num->bool`
      (mk_comb(`val:int32->num`,w)) `2 EXP 30`) (butlast hinv_fr_limbs)))
  ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    ASM_SIMP_TAC[GSYM HINV_IVAL_NONNEG] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC packth THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (mk_eq(`hinv_val 10 [q5:int128;q6;q7;q16;q17] 0`,
                      rand(rand(concl packth))))
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV HNEON_VALC) THEN ASM_SIMP_TAC[HINV_IVAL_NONNEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (r,v) -> HINV_ABBREV_READ_TAC r `s35:armstate` v)
   [`X2`,"x2v"; `X3`,"x3v"; `X4`,"x4v"; `X5`,"x5v"; `X6`,"x6v"] THEN

  (*** Add 32 * p to make it nonnegative ***)

  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [37;39;41;43;45] (36--45) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45]):int =
    hinv_val 10 [q5;q6;q7;q16;q17] 0 + &32 * &p_25519`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45] +
      2 EXP 320 * bitval carry_s45 =
      val(x2v:int64) + 2 EXP 64 * val(x3v:int64) + 2 EXP 128 * val(x4v:int64) +
      2 EXP 192 * val(x5v:int64) + 2 EXP 256 * val(x6v:int64) + 32 * p_25519`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `x6v:int64` IVAL_VAL) THEN
    MP_TAC(SPEC `[sum_s37:int64; sum_s39; sum_s41; sum_s43; sum_s45]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 10 [q5:int128;q6;q7;q16;q17] 0) <= &21 * &p_25519`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) =
        `hinv_val 10 [q5:int128;q6;q7;q16;q17] 0`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ival(x6v:int64)`))
        (concl th))) THEN
    REWRITE_TAC[p_25519] THEN
    BOOL_CASES_TAC `carry_s45:bool` THEN
    BOOL_CASES_TAC `bit 63 (x6v:int64)` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** Bound the value, then fold the bits from 255 up twice ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45] <=
    53 * p_25519`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(fun th -> if can (term_match []
       `&(bignum_of_wordlist l):int = x`) (concl th)
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 10 [q5:int128;q6;q7;q16;q17] 0) <= &21 * &p_25519`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sum_s45:int64) < 2 EXP 58` ASSUME_TAC THENL
   [UNDISCH_TAC
    `bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45] <=
     53 * p_25519` THEN
    REWRITE_TAC[bignum_of_wordlist; p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  HINV_FOLD255_TAC CORE_INV_P25519_EXEC 46
    ["sum_s37";"sum_s39";"sum_s41";"sum_s43";"sum_s45"] "q1" THEN
  SUBGOAL_THEN `val(word 0:int64) < 2 EXP 58` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  HINV_FOLD255_TAC CORE_INV_P25519_EXEC 57
    ["sum_s52";"sum_s53";"sum_s54";"sum_s55"] "q2" THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66] < 2 * p_25519 /\
    bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45] =
    bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66] +
      (q1 + q2) * p_25519`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o check (fun th -> concl th = t)))
     [`bignum_of_wordlist [sum_s52; sum_s53; sum_s54; sum_s55] + p_25519 * q1 =
       bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43; sum_s45]`;
      `bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66] + p_25519 * q2 =
       bignum_of_wordlist [sum_s52; sum_s53; sum_s54; sum_s55; word 0]`;
      `bignum_of_wordlist [sum_s63; sum_s64; sum_s65;
                           sum_s66] < 2 EXP 255 + 19 * q2`;
      `2 * val(word 0:int64) + val(sum_s55:int64) DIV 2 EXP 63 = q2`] THEN
    SUBGOAL_THEN `val(sum_s55:int64) DIV 2 EXP 63 < 2` MP_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      MP_TAC(ISPEC `sum_s55:int64` VAL_BOUND_64) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; p_25519] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Final conditional subtraction of p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [69;71;73;75] (68--79) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66] MOD p_25519 =
    bignum_of_wordlist
     [if ~carry_s75 then sum_s69 else sum_s63;
      if ~carry_s75 then sum_s71 else sum_s64;
      if ~carry_s75 then sum_s73 else sum_s65;
      if ~carry_s75 then sum_s75 else sum_s66]`
  ASSUME_TAC THENL
   [ABBREV_TAC
    `dd = bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66]` THEN
    SUBGOAL_THEN `dd < 2 EXP 256` ASSUME_TAC THENL
     [EXPAND_TAC "dd" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64))
       [`sum_s63:int64`; `sum_s64:int64`; `sum_s65:int64`; `sum_s66:int64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 4`; `if dd < p_25519 then &dd else &dd - &p_25519:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      REWRITE_TAC[p_25519] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `carry_s75 <=> dd < p_25519` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      EXPAND_TAC "dd" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_25519;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "dd" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_25519] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN

  (*** Store the result and finish the arithmetic ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (80--81) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     is_binary "MOD" (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s63; sum_s64; sum_s65; sum_s66] MOD p_25519 =
    bignum_of_wordlist [sum_s37; sum_s39; sum_s41; sum_s43;
                        sum_s45] MOD p_25519`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_EQ] THEN MATCH_ACCEPT_TAC HINV_ADDKP_CONG;;

let HINV_FINAL_RED_P25519 = time prove(hinv_fred_goal, HINV_FRED_P25519_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final phase from the loop exit.                                       *)
(* ------------------------------------------------------------------------- *)

let hinv_final_goal = list_mk_forall
 ([`n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p25519,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,3364) (stackpointer,80) /\
  nonoverlapping (word pc,3364) (z,32) /\
  nonoverlapping (z,32) (stackpointer,80)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
            read PC s = word(pc + 0xabc) /\ invp 19 s)
       (\s. read PC s = word(pc + 3364) /\
            bignum_from_memory(z,4) s =
            (if p_25519 divides n then 0
             else (v0 * inverse_mod p_25519 n) MOD p_25519))
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21] ,,
        MAYCHANGE [memory :> bytes(z,8 * 4);
                   memory :> bytes(stackpointer,80)])`);;

let HINV_FINAL_P25519 = time prove
 (hinv_final_goal,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARITH_RULE
   `~(19 = 0) /\ 30 * 19 - 12 = 558 /\ 19 - 19 = 0 /\ 19 + 1 = 20`] THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q5:int128`,`read Q5`; `q6:int128`,`read Q6`; `q7:int128`,`read Q7`;
    `q16:int128`,`read Q16`; `q17:int128`,`read Q17`] THEN
  ABBREV_TAC `t = (&1:int,&p_25519:int,&n rem &p_25519:int)` THEN
  SUBGOAL_THEN
   `divstep_f 30 (divstep_d 558 t,divstep_f 558 t,divstep_g 558 t) =
    divstep_f 588 t`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 558 t rem &2 = &1 /\
    abs(divstep_d 558 t) < &2 pow 61 /\
    divstep_f 558 t rem &2 = &1 /\
    (p_25519 divides n ==> divstep_g 558 t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`558`; `&1:int`; `&p_25519:int`; `&n rem &p_25519:int`]
        DIVSTEP_D_BOUND) THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `f1 = divstep_f 588 t` THEN
  ABBREV_TAC `d0 = divstep_d 558 t` THEN
  ABBREV_TAC `f0 = divstep_f 558 t` THEN
  ABBREV_TAC `g0 = divstep_g 558 t` THEN

  (*** The hand-over of the last batch to the GPR recovery ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--7) THEN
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

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (8--10) THEN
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
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (11--17) THEN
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
                `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`;
                `q17:int128`; `&20 * &p_25519:int`;
                `pc:num`] HINV_FINAL_UV_P25519) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s18"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_25519]) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> t = `mu:int` || t = `mu':int`)) (concl th)
    then REWRITE_RULE
     [ASSUME `ival(iword(if bsgn then --su else su):int32) =
              (if bsgn then --su else su)`;
      ASSUME `ival(iword(if bsgn then --sv else sv):int32) =
              (if bsgn then --sv else sv)`] th
    else th) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s18:armstate`))))
   [`uu5:int128`,`read Q5`; `uu6:int128`,`read Q6`; `uu7:int128`,`read Q7`;
    `uu16:int128`,`read Q16`; `uu17:int128`,`read Q17`] THEN
  MP_TAC(SPECL [`z:int64`; `uu5:int128`; `uu6:int128`; `uu7:int128`;
                `uu16:int128`; `uu17:int128`; `pc:num`; `stackpointer:int64`]
               HINV_FINAL_RED_P25519) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&20 * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`;
        `if bsgn then --su else su:int`; `if bsgn then --sv else sv:int`;
        `&1:int`; `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS; INT_MUL_LID];
      INT_ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s19"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The mathematics of the result ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC `r = read (memory :> bytes (z,8 * 4)) s19` THEN
  ABBREV_TAC `uu = hinv_val 10 [uu5; uu6; uu7; uu16; uu17] 0` THEN
  SUBGOAL_THEN `r < p_25519` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`uu:int`; `&p_25519:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; p_25519] THEN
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
     [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`;
      `if bsgn then --su else su:int`; `&1:int`; `mu:int`] THEN
    REWRITE_TAC[HINV_COPRIME2_P25519; INT_MUL_LID] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
        rand(concl th) =
          `&p_25519 divides hinv_val 10 [q5;q6;q7;q16;q17] 0`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `(if bsgn then --sv else sv:int) = &0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          lhand(concl th) = `(sv:int) = &0`)) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          lhand(concl th) = `&2 pow 30 * uu:int`)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC HINV_RESULT_FROM_CONG THEN ASM_REWRITE_TAC[PRIME_P25519] THEN
  SUBGOAL_THEN `coprime(p_25519,n)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `~(p_25519 divides n)`) THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519]; ALL_TAC] THEN
  MP_TAC(SPECL [`&p_25519:int`; `&n rem &p_25519:int`; `255`; `588`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `gcd(&p_25519,&n rem &p_25519) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    MP_TAC(ASSUME `coprime(p_25519,n)`) THEN SIMP_TAC[GSYM num_coprime];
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
  MP_TAC(SPECL [`&p_25519:int`; `&v0:int`; `&n:int`; `f0:int`;
                `g0:int`; `&1:int`;
                `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
                `hinv_val 10 [q5;q6;q7;q16;q17] 1`;
                `uu:int`; `if bsgn then --su else su:int`;
                `if bsgn then --sv else sv:int`; `30`;
                `mu:int`] HINV_UV_CONG) THEN
  ASM_REWRITE_TAC[HINV_COPRIME2_P25519; LE_REFL; INT_MUL_RID;
                  ARITH_RULE `30 - 30 = 0`; INT_POW; INT_MUL_LID] THEN
  DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`uu:int`; `&p_25519:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&v0 == &n * uu:int) (mod &p_25519)` THEN
  SPEC_TAC(`uu rem &p_25519`,`w:int`) THEN SPEC_TAC(`&p_25519:int`,`q:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The full correctness theorems.                                            *)
(* ------------------------------------------------------------------------- *)

let HINV_INIT_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_INIT_P25519);;

let HINV_LOOP_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_LOOP_P25519);;

let HINV_FINAL_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_FINAL_P25519);;

let hinv_core_iv =
  let iv = subst [`1`,`v0:num`] hinv_inv_p25519 in
  let gvs,bod = strip_abs iv in
  list_mk_abs(gvs,mk_conj(bod,`read ZF s <=> i = 19`));;

let hinv_core_goal =
 `!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,80))
            [(word pc,3364); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,3364) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read PC s = word (pc + 3364) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,80)])`;;

let CORE_INV_P25519_CORRECT = time prove
 (hinv_core_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `19` `pc + 0x3e0` `pc + 0xab8` hinv_core_iv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: reduction, packing and the first batch ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[C_ARGUMENTS]
     (SPECL [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`]
            HINV_INIT_P25519_B)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN
      ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`i:num`; `n:num`; `1`; `z:int64`; `pc:num`;
                  `stackpointer:int64`] HINV_LOOP_P25519_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN
      ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P25519_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** Loop exit and the final phase ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P25519_EXEC [1] THEN
    MP_TAC(SPECL [`n:num`; `1`; `z:int64`; `pc:num`; `stackpointer:int64`]
                 HINV_FINAL_P25519_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN
      ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s2"] THEN
    SUBGOAL_THEN
      `(1 * inverse_mod p_25519 n) MOD p_25519 = inverse_mod p_25519 n`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC MOD_LT THEN
      REWRITE_TAC[INVERSE_MOD_BOUND; p_25519] THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]]);;

let BIGNUM_INV_P25519_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,80))
            [(word pc,0xd40); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0xd40) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read PC s = word (pc + 0xd30) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,80)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p25519_mc,BIGNUM_INV_P25519_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p25519_mc`,
       CORE_INV_P25519_CORRECT)
      [`read X0 s`; `read X1 s`;
       `read (memory :> bytes(read X1 s,8 * 4)) s`;
       `pc + 0xc`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P25519_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 112),112))
            [word pc,0xd40; z,8 * 4; x,8 * 4] /\
        nonoverlapping (word pc,0xd40) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory(x,4) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 4);
                    memory :> bytes(word_sub stackpointer (word 112),112)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P25519_EXEC BIGNUM_INV_P25519_CORRECT
   `[X19;X20;X21;X22]` 112);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The core is split at the loop as in the correctness proof: the            *)
(* initialization and the first batch of divsteps up to the loop head        *)
(* pc + 0x3e0, then 19 iterations of the loop body, which ends with the bne  *)
(* (whose fall-through is pc + 0xabc), then the final phase. All the code is *)
(* simulated directly. The invariant knows only SP, X20 (the result pointer) *)
(* and X21 (the loop counter), so the values of the other registers, which   *)
(* depend on the input, are dropped by the simulator as soon as they are     *)
(* computed; only the addresses of the memory accesses and the branches are  *)
(* tracked, and they depend only on x, z, pc, stackpointer and the loop      *)
(* counter.                                                                  *)

let CORE_INV_P25519_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,80))
              [(word pc,0xd24); (z,8 * 4); (x,8 * 4)] /\
          nonoverlapping (word pc,0xd24) (z,8 * 4)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0xd24) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,32; z,32; stackpointer,80]
                          [z,32; stackpointer,80]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17;
                           X19; X20; X21; X22] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q31] ,,
                MAYCHANGE [memory :> bytes(z,8 * 4);
                           memory :> bytes(stackpointer,80)])`,

  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z pc stackpointer)
        (APPEND
          (ENUMERATEL 19 (f_ev_loop x z pc stackpointer))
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

  ENSURES_EVENTS_WHILE_UP2_TAC `19` `pc + 0x3e0` `pc + 0xabc`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(19 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initialization and the first batch of divsteps ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P25519_EXEC (1--248) THEN
    REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body. Before the bne, the counter and the zero flag set
         by the subs are put in terms of i, so that the next PC and the
         event of the branch are functions of i only ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--438) THEN
    SUBGOAL_THEN
     `word_sub (word (19 - i)) (word 1):int64 = word(19 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `19 - (i + 1) = (19 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 19 ==> 1 <= 19 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word(19 - (i + 1)):int64) = 19 - (i + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 19` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ARITH_RULE `19 - (i + 1) = 0 <=> ~(i + 1 < 19)`]) THEN
    ARM_STEPS_TAC CORE_INV_P25519_EXEC [439] THEN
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
    ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--154) THEN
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

let BIGNUM_INV_P25519_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,80))
            [(word pc,0xd40); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0xd40) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0xd30) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,32; z,32; stackpointer,80]
                                            [z,32; stackpointer,80]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,80)])`,
  ASSUME_CALLEE_SAFETY_TAC CORE_INV_P25519_SAFE "H_CORE_SAFE" THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`]
   THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "H_CORE_SAFE" (fun safe_th -> ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p25519_mc,BIGNUM_INV_P25519_EXEC,0xc,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (12,16) bignum_inv_p25519_mc`,
       safe_th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       `pc + 0xc`; `stackpointer:int64`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_inv_p25519" subroutine_signatures)
    BIGNUM_INV_P25519_SUBROUTINE_CORRECT
    BIGNUM_INV_P25519_EXEC;;

let BIGNUM_INV_P25519_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 112),112))
           [word pc,0xd40; z,8 * 4; x,8 * 4] /\
           nonoverlapping (word pc,0xd40) (z,8 * 4)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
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
                         f_events x z pc (word_sub stackpointer (word 112))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,32; z,32;
                          word_sub stackpointer (word 112),112]
                         [z,32;
                          word_sub stackpointer (word 112),112]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 4);
                 memory :> bytes (word_sub stackpointer (word 112),112)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P25519_EXEC BIGNUM_INV_P25519_SAFE
   `[X19;X20;X21;X22]` 112 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Restore the early rewrite rules saved by hinv_early_rewrites_begin().    *)

hinv_early_rewrites_end();;
