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
  0xd10203ff;       (* arm_SUB SP SP (rvalue (word 128)) *)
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
  0x92800240;       (* arm_MOVN X0 (word 18) 0 *)
  0xa9000be0;       (* arm_STP X0 X2 SP (Immediate_Offset (iword (&0))) *)
  0x92800000;       (* arm_MOVN X0 (word 0) 0 *)
  0xa9010fe0;       (* arm_STP X0 X3 SP (Immediate_Offset (iword (&16))) *)
  0xb24077ed;       (* arm_MOV X13 (rvalue (word 1073741823)) *)
  0xd29ffdac;       (* arm_MOV X12 (rvalue (word 65517)) *)
  0xf2a7ffec;       (* arm_MOVK X12 (word 16383) 16 *)
  0xd3407440;       (* arm_UBFM X0 X2 0 29 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90013e0;       (* arm_STR X0 SP (Immediate_Offset (word 32)) *)
  0xd35eec40;       (* arm_UBFM X0 X2 30 59 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90017e0;       (* arm_STR X0 SP (Immediate_Offset (word 40)) *)
  0x93c2f060;       (* arm_EXTR X0 X3 X2 60 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9001be0;       (* arm_STR X0 SP (Immediate_Offset (word 48)) *)
  0xd35adc60;       (* arm_UBFM X0 X3 26 55 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9001fe0;       (* arm_STR X0 SP (Immediate_Offset (word 56)) *)
  0x93c3e080;       (* arm_EXTR X0 X4 X3 56 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90023e0;       (* arm_STR X0 SP (Immediate_Offset (word 64)) *)
  0xd356cc80;       (* arm_UBFM X0 X4 22 51 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90027e0;       (* arm_STR X0 SP (Immediate_Offset (word 72)) *)
  0x93c4d0a0;       (* arm_EXTR X0 X5 X4 52 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9002be0;       (* arm_STR X0 SP (Immediate_Offset (word 80)) *)
  0xd352bca0;       (* arm_UBFM X0 X5 18 47 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9002fe0;       (* arm_STR X0 SP (Immediate_Offset (word 88)) *)
  0xd28fffec;       (* arm_MOV X12 (rvalue (word 32767)) *)
  0xd370fca0;       (* arm_LSR X0 X5 48 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90033e0;       (* arm_STR X0 SP (Immediate_Offset (word 96)) *)
  0xf90037ff;       (* arm_STR XZR SP (Immediate_Offset (word 104)) *)
  0x910083e0;       (* arm_ADD X0 SP (rvalue (word 32)) *)
  0xad400400;       (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  0xad410c02;       (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  0x3dc01004;       (* arm_LDR Q4 X0 (Immediate_Offset (word 64)) *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9e670005;       (* arm_FMOV_ItoF Q5 X0 0 *)
  0x6f00e406;       (* arm_MOVI Q6 (word 0) *)
  0x6f00e407;       (* arm_MOVI Q7 (word 0) *)
  0x6f00e410;       (* arm_MOVI Q16 (word 0) *)
  0x6f00e411;       (* arm_MOVI Q17 (word 0) *)
  0xd2994360;       (* arm_MOV X0 (rvalue (word 51739)) *)
  0xf2a50d60;       (* arm_MOVK X0 (word 10347) 16 *)
  0xf2d0d780;       (* arm_MOVK X0 (word 34492) 32 *)
  0xf2e35e40;       (* arm_MOVK X0 (word 6898) 48 *)
  0x9e67001f;       (* arm_FMOV_ItoF Q31 X0 0 *)
  0xd2800260;       (* arm_MOV X0 (rvalue (word 19)) *)
  0x4e181c1f;       (* arm_INS_GEN Q31 X0 64 64 *)
  0xd2800021;       (* arm_MOV X1 (rvalue (word 1)) *)
  0xaa0203e3;       (* arm_MOV X3 X2 *)
  0x92800242;       (* arm_MOVN X2 (word 18) 0 *)
  0x9341fc21;       (* arm_ASR X1 X1 1 *)
  0xd2a00111;       (* arm_MOVZ X17 (word 8) 16 *)
  0x8b115631;       (* arm_ADD X17 X17 (Shiftedreg X17 LSL 21) *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  0x91420088;       (* arm_ADD X8 X4 (rvalue (word 524288)) *)
  0x9354a108;       (* arm_SBFM X8 X8 20 40 *)
  0x8b110089;       (* arm_ADD X9 X4 X17 *)
  0x9369fd29;       (* arm_ASR X9 X9 41 *)
  0x914400aa;       (* arm_ADD X10 X5 (rvalue (word 1048576)) *)
  0x9355a54a;       (* arm_SBFM X10 X10 21 41 *)
  0x8b1104ab;       (* arm_ADD X11 X5 (Shiftedreg X17 LSL 1) *)
  0x936afd6b;       (* arm_ASR X11 X11 42 *)
  0x9b027d06;       (* arm_MUL X6 X8 X2 *)
  0x9b037d27;       (* arm_MUL X7 X9 X3 *)
  0x9b027d42;       (* arm_MUL X2 X10 X2 *)
  0x9b037d63;       (* arm_MUL X3 X11 X3 *)
  0x8b0700c4;       (* arm_ADD X4 X6 X7 *)
  0x8b030045;       (* arm_ADD X5 X2 X3 *)
  0x9354fc82;       (* arm_ASR X2 X4 20 *)
  0x9354fca3;       (* arm_ASR X3 X5 20 *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  0x9142008c;       (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  0x9354a18c;       (* arm_SBFM X12 X12 20 40 *)
  0x8b11008d;       (* arm_ADD X13 X4 X17 *)
  0x9369fdad;       (* arm_ASR X13 X13 41 *)
  0x914400ae;       (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  0x9355a5ce;       (* arm_SBFM X14 X14 21 41 *)
  0x8b1104af;       (* arm_ADD X15 X5 (Shiftedreg X17 LSL 1) *)
  0x936afdef;       (* arm_ASR X15 X15 42 *)
  0x9b027d86;       (* arm_MUL X6 X12 X2 *)
  0x9b037da7;       (* arm_MUL X7 X13 X3 *)
  0x9b027dc2;       (* arm_MUL X2 X14 X2 *)
  0x9b037de3;       (* arm_MUL X3 X15 X3 *)
  0x8b0700c4;       (* arm_ADD X4 X6 X7 *)
  0x8b030045;       (* arm_ADD X5 X2 X3 *)
  0x9354fc82;       (* arm_ASR X2 X4 20 *)
  0x9354fca3;       (* arm_ASR X3 X5 20 *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  0x9b087d82;       (* arm_MUL X2 X12 X8 *)
  0x9b097d83;       (* arm_MUL X3 X12 X9 *)
  0x9b087dc6;       (* arm_MUL X6 X14 X8 *)
  0x9b097dc7;       (* arm_MUL X7 X14 X9 *)
  0x9b0a09a8;       (* arm_MADD X8 X13 X10 X2 *)
  0x9b0b0da9;       (* arm_MADD X9 X13 X11 X3 *)
  0x9b0a19f0;       (* arm_MADD X16 X15 X10 X6 *)
  0x9b0b1df1;       (* arm_MADD X17 X15 X11 X7 *)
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
  0x9142008c;       (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  0x9355a58c;       (* arm_SBFM X12 X12 21 41 *)
  0xd2a0010f;       (* arm_MOVZ X15 (word 8) 16 *)
  0x8b0f55ef;       (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  0x8b0f008d;       (* arm_ADD X13 X4 X15 *)
  0x936afdad;       (* arm_ASR X13 X13 42 *)
  0x914400ae;       (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  0x9356a9ce;       (* arm_SBFM X14 X14 22 42 *)
  0x8b0f04af;       (* arm_ADD X15 X5 (Shiftedreg X15 LSL 1) *)
  0x936bfdef;       (* arm_ASR X15 X15 43 *)
  0x9b08fd82;       (* arm_MNEG X2 X12 X8 *)
  0x9b09fd83;       (* arm_MNEG X3 X12 X9 *)
  0x9b08fdc4;       (* arm_MNEG X4 X14 X8 *)
  0x9b09fdc5;       (* arm_MNEG X5 X14 X9 *)
  0x9b1089aa;       (* arm_MSUB X10 X13 X16 X2 *)
  0x9b118dab;       (* arm_MSUB X11 X13 X17 X3 *)
  0x9b1091ec;       (* arm_MSUB X12 X15 X16 X4 *)
  0x9b1195ed;       (* arm_MSUB X13 X15 X17 X5 *)
  0x9a010021;       (* arm_ADC X1 X1 X1 *)
  0xaa0103f6;       (* arm_MOV X22 X1 *)
  0xd2800135;       (* arm_MOV X21 (rvalue (word 9)) *)
  0x9e670152;       (* arm_FMOV_ItoF Q18 X10 0 *)
  0x4e181d92;       (* arm_INS_GEN Q18 X12 64 64 *)
  0x9e670173;       (* arm_FMOV_ItoF Q19 X11 0 *)
  0x4e181db3;       (* arm_INS_GEN Q19 X13 64 64 *)
  0xa9401fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&0))) *)
  0xa94127e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&16))) *)
  0xeb1f015f;       (* arm_CMP X10 XZR *)
  0xda9f53ee;       (* arm_CSETM X14 Condition_MI *)
  0xda8a554a;       (* arm_CNEG X10 X10 Condition_MI *)
  0xeb1f017f;       (* arm_CMP X11 XZR *)
  0xda9f53ef;       (* arm_CSETM X15 Condition_MI *)
  0xda8b556b;       (* arm_CNEG X11 X11 Condition_MI *)
  0xeb1f019f;       (* arm_CMP X12 XZR *)
  0xda9f53f0;       (* arm_CSETM X16 Condition_MI *)
  0xda8c558c;       (* arm_CNEG X12 X12 Condition_MI *)
  0xeb1f01bf;       (* arm_CMP X13 XZR *)
  0xda9f53f1;       (* arm_CSETM X17 Condition_MI *)
  0xda8d55ad;       (* arm_CNEG X13 X13 Condition_MI *)
  0x8a0e0144;       (* arm_AND X4 X10 X14 *)
  0x8a0f0160;       (* arm_AND X0 X11 X15 *)
  0x8b000084;       (* arm_ADD X4 X4 X0 *)
  0x8a100185;       (* arm_AND X5 X12 X16 *)
  0x8a1101a0;       (* arm_AND X0 X13 X17 *)
  0x8b0000a5;       (* arm_ADD X5 X5 X0 *)
  0xca0e00c1;       (* arm_EOR X1 X6 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xca0f00e1;       (* arm_EOR X1 X7 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xca1000c1;       (* arm_EOR X1 X6 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xca1100e1;       (* arm_EOR X1 X7 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xca0e0101;       (* arm_EOR X1 X8 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x8b000042;       (* arm_ADD X2 X2 X0 *)
  0xca0f0121;       (* arm_EOR X1 X9 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x8b000042;       (* arm_ADD X2 X2 X0 *)
  0xca100101;       (* arm_EOR X1 X8 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x8b000063;       (* arm_ADD X3 X3 X0 *)
  0xca110121;       (* arm_EOR X1 X9 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x8b000063;       (* arm_ADD X3 X3 X0 *)
  0x93c4ec42;       (* arm_EXTR X2 X2 X4 59 *)
  0x93c5ec63;       (* arm_EXTR X3 X3 X5 59 *)
  0xa9000fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  0xaa1603e1;       (* arm_MOV X1 X22 *)
  0x9341fc21;       (* arm_ASR X1 X1 1 *)
  0xd2a00111;       (* arm_MOVZ X17 (word 8) 16 *)
  0x8b115631;       (* arm_ADD X17 X17 (Shiftedreg X17 LSL 21) *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  0x4e931a54;       (* arm_UZP1 Q20 Q18 Q19 32 *)
  0x4f215694;       (* arm_SHL_VEC Q20 Q20 1 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x4f630652;       (* arm_SSHR_VEC Q18 Q18 29 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f630673;       (* arm_SSHR_VEC Q19 Q19 29 64 128 *)
  0x4e931a52;       (* arm_UZP1 Q18 Q18 Q19 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f80a293;       (* arm_SMULL_VEC Q19 Q20 (Q0 :> LANE_S 0) 32 *)
  0x4fa02293;       (* arm_SMLAL2_VEC Q19 Q20 (Q0 :> LANE_S 1) 32 *)
  0x0f80aa95;       (* arm_SMULL_VEC Q21 Q20 (Q0 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa02a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q0 :> LANE_S 3) 32 *)
  0x0f802255;       (* arm_SMLAL_VEC Q21 Q18 (Q0 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa02255;       (* arm_SMLAL2_VEC Q21 Q18 (Q0 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f81a293;       (* arm_SMULL_VEC Q19 Q20 (Q1 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12293;       (* arm_SMLAL2_VEC Q19 Q20 (Q1 :> LANE_S 1) 32 *)
  0x0f802a53;       (* arm_SMLAL_VEC Q19 Q18 (Q0 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa02a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q0 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f81aa95;       (* arm_SMULL_VEC Q21 Q20 (Q1 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q1 :> LANE_S 3) 32 *)
  0x0f812255;       (* arm_SMLAL_VEC Q21 Q18 (Q1 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12255;       (* arm_SMLAL2_VEC Q21 Q18 (Q1 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a60;       (* arm_UZP1 Q0 Q19 Q21 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225400;       (* arm_SHL_VEC Q0 Q0 2 32 128 *)
  0x6f3e0400;       (* arm_USHR_VEC Q0 Q0 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f82a293;       (* arm_SMULL_VEC Q19 Q20 (Q2 :> LANE_S 0) 32 *)
  0x4fa22293;       (* arm_SMLAL2_VEC Q19 Q20 (Q2 :> LANE_S 1) 32 *)
  0x0f812a53;       (* arm_SMLAL_VEC Q19 Q18 (Q1 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q1 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f82aa95;       (* arm_SMULL_VEC Q21 Q20 (Q2 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa22a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q2 :> LANE_S 3) 32 *)
  0x0f822255;       (* arm_SMLAL_VEC Q21 Q18 (Q2 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa22255;       (* arm_SMLAL2_VEC Q21 Q18 (Q2 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a61;       (* arm_UZP1 Q1 Q19 Q21 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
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
  0x0f83a296;       (* arm_SMULL_VEC Q22 Q20 (Q3 :> LANE_S 0) 32 *)
  0x4fa32296;       (* arm_SMLAL2_VEC Q22 Q20 (Q3 :> LANE_S 1) 32 *)
  0x0f822a56;       (* arm_SMLAL_VEC Q22 Q18 (Q2 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa22a56;       (* arm_SMLAL2_VEC Q22 Q18 (Q2 :> LANE_S 3) 32 *)
  0x4f6216b6;       (* arm_SSRA_VEC Q22 Q21 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f625673;       (* arm_SHL_VEC Q19 Q19 34 64 128 *)
  0x6f5a0673;       (* arm_USHR_VEC Q19 Q19 38 64 128 *)
  0x6f5a56b3;       (* arm_SLI_VEC Q19 Q21 26 128 64 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f7856d3;       (* arm_SLI_VEC Q19 Q22 56 128 64 *)
  0x3d8007f3;       (* arm_STR Q19 SP (Immediate_Offset (word 16)) *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f83aa93;       (* arm_SMULL_VEC Q19 Q20 (Q3 :> LANE_S 2) 32 *)
  0x4fa32a93;       (* arm_SMLAL2_VEC Q19 Q20 (Q3 :> LANE_S 3) 32 *)
  0x0f832253;       (* arm_SMLAL_VEC Q19 Q18 (Q3 :> LANE_S 0) 32 *)
  0x91420088;       (* arm_ADD X8 X4 (rvalue (word 524288)) *)
  0x9354a108;       (* arm_SBFM X8 X8 20 40 *)
  0x8b110089;       (* arm_ADD X9 X4 X17 *)
  0x9369fd29;       (* arm_ASR X9 X9 41 *)
  0x914400aa;       (* arm_ADD X10 X5 (rvalue (word 1048576)) *)
  0x9355a54a;       (* arm_SBFM X10 X10 21 41 *)
  0x8b1104ab;       (* arm_ADD X11 X5 (Shiftedreg X17 LSL 1) *)
  0x936afd6b;       (* arm_ASR X11 X11 42 *)
  0x9b027d06;       (* arm_MUL X6 X8 X2 *)
  0x9b037d27;       (* arm_MUL X7 X9 X3 *)
  0x9b027d42;       (* arm_MUL X2 X10 X2 *)
  0x9b037d63;       (* arm_MUL X3 X11 X3 *)
  0x8b0700c4;       (* arm_ADD X4 X6 X7 *)
  0x8b030045;       (* arm_ADD X5 X2 X3 *)
  0x9354fc82;       (* arm_ASR X2 X4 20 *)
  0x9354fca3;       (* arm_ASR X3 X5 20 *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  0x4fa32253;       (* arm_SMLAL2_VEC Q19 Q18 (Q3 :> LANE_S 1) 32 *)
  0x4f6216d3;       (* arm_SSRA_VEC Q19 Q22 30 64 128 *)
  0x4e931ac2;       (* arm_UZP1 Q2 Q22 Q19 32 *)
  0x4f225442;       (* arm_SHL_VEC Q2 Q2 2 32 128 *)
  0x6f3e0442;       (* arm_USHR_VEC Q2 Q2 2 32 128 *)
  0x0f84a295;       (* arm_SMULL_VEC Q21 Q20 (Q4 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa42295;       (* arm_SMLAL2_VEC Q21 Q20 (Q4 :> LANE_S 1) 32 *)
  0x0f832a55;       (* arm_SMLAL_VEC Q21 Q18 (Q3 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa32a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q3 :> LANE_S 3) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f84aa93;       (* arm_SMULL_VEC Q19 Q20 (Q4 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa42a93;       (* arm_SMLAL2_VEC Q19 Q20 (Q4 :> LANE_S 3) 32 *)
  0x0f842253;       (* arm_SMLAL_VEC Q19 Q18 (Q4 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa42253;       (* arm_SMLAL2_VEC Q19 Q18 (Q4 :> LANE_S 1) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4e931aa3;       (* arm_UZP1 Q3 Q21 Q19 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225463;       (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  0x6f3e0463;       (* arm_USHR_VEC Q3 Q3 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f84aa55;       (* arm_SMULL_VEC Q21 Q18 (Q4 :> LANE_S 2) 32 *)
  0x4fa42a55;       (* arm_SMLAL2_VEC Q21 Q18 (Q4 :> LANE_S 3) 32 *)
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
  0x4f6206b3;       (* arm_SSHR_VEC Q19 Q21 30 64 128 *)
  0x4f5e5676;       (* arm_SHL_VEC Q22 Q19 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6ef686b5;       (* arm_SUB_VEC Q21 Q21 Q22 64 128 *)
  0x4e931aa4;       (* arm_UZP1 Q4 Q21 Q19 32 *)
  0x0f85a293;       (* arm_SMULL_VEC Q19 Q20 (Q5 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa52293;       (* arm_SMLAL2_VEC Q19 Q20 (Q5 :> LANE_S 1) 32 *)
  0x0f85aa95;       (* arm_SMULL_VEC Q21 Q20 (Q5 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa52a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q5 :> LANE_S 3) 32 *)
  0x0f852255;       (* arm_SMLAL_VEC Q21 Q18 (Q5 :> LANE_S 0) 32 *)
  0x4fa52255;       (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f625676;       (* arm_SHL_VEC Q22 Q19 34 64 128 *)
  0x6f5e06d6;       (* arm_USHR_VEC Q22 Q22 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f620677;       (* arm_SSHR_VEC Q23 Q19 30 64 128 *)
  0x4ef786b7;       (* arm_ADD_VEC Q23 Q21 Q23 64 128 *)
  0x4f6256f7;       (* arm_SHL_VEC Q23 Q23 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f5e06f7;       (* arm_USHR_VEC Q23 Q23 34 64 128 *)
  0x0ea12ad6;       (* arm_XTN Q22 Q22 32 *)
  0x0ea12af7;       (* arm_XTN Q23 Q23 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x2f9fa2d8;       (* arm_UMULL_VEC Q24 Q22 (Q31 :> LANE_S 0) 32 *)
  0x4f625719;       (* arm_SHL_VEC Q25 Q24 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f5e0739;       (* arm_USHR_VEC Q25 Q25 34 64 128 *)
  0x2fbfa2d6;       (* arm_UMULL_VEC Q22 Q22 (Q31 :> LANE_S 1) 32 *)
  0x6f621716;       (* arm_USRA_VEC Q22 Q24 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x2f9fa2f7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 0) 32 *)
  0x4ef786d6;       (* arm_ADD_VEC Q22 Q22 Q23 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6256d6;       (* arm_SHL_VEC Q22 Q22 34 64 128 *)
  0x6f5e06d6;       (* arm_USHR_VEC Q22 Q22 34 64 128 *)
  0x0ea12b37;       (* arm_XTN Q23 Q25 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x2f9faaf7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 2) 32 *)
  0x6ef78673;       (* arm_SUB_VEC Q19 Q19 Q23 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0ea12ad7;       (* arm_XTN Q23 Q22 32 *)
  0x2f9faaf7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 2) 32 *)
  0x6ef786b5;       (* arm_SUB_VEC Q21 Q21 Q23 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f86a293;       (* arm_SMULL_VEC Q19 Q20 (Q6 :> LANE_S 0) 32 *)
  0x9142008c;       (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  0x9354a18c;       (* arm_SBFM X12 X12 20 40 *)
  0x8b11008d;       (* arm_ADD X13 X4 X17 *)
  0x9369fdad;       (* arm_ASR X13 X13 41 *)
  0x914400ae;       (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  0x9355a5ce;       (* arm_SBFM X14 X14 21 41 *)
  0x8b1104af;       (* arm_ADD X15 X5 (Shiftedreg X17 LSL 1) *)
  0x936afdef;       (* arm_ASR X15 X15 42 *)
  0x9b027d86;       (* arm_MUL X6 X12 X2 *)
  0x9b037da7;       (* arm_MUL X7 X13 X3 *)
  0x9b027dc2;       (* arm_MUL X2 X14 X2 *)
  0x9b037de3;       (* arm_MUL X3 X15 X3 *)
  0x8b0700c4;       (* arm_ADD X4 X6 X7 *)
  0x8b030045;       (* arm_ADD X5 X2 X3 *)
  0x9354fc82;       (* arm_ASR X2 X4 20 *)
  0x9354fca3;       (* arm_ASR X3 X5 20 *)
  0xd3414c44;       (* arm_UBFM X4 X2 1 19 *)
  0xb2585c84;       (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  0x92404c65;       (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  0xb24204a5;       (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  0x4fa62293;       (* arm_SMLAL2_VEC Q19 Q20 (Q6 :> LANE_S 1) 32 *)
  0x0f852a53;       (* arm_SMLAL_VEC Q19 Q18 (Q5 :> LANE_S 2) 32 *)
  0x4fa52a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f86aa95;       (* arm_SMULL_VEC Q21 Q20 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q6 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f862255;       (* arm_SMLAL_VEC Q21 Q18 (Q6 :> LANE_S 0) 32 *)
  0x4fa62255;       (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 1) 32 *)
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
  0x4e951a65;       (* arm_UZP1 Q5 Q19 Q21 32 *)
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
  0x0f87a293;       (* arm_SMULL_VEC Q19 Q20 (Q7 :> LANE_S 0) 32 *)
  0x4fa72293;       (* arm_SMLAL2_VEC Q19 Q20 (Q7 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f862a53;       (* arm_SMLAL_VEC Q19 Q18 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f87aa95;       (* arm_SMULL_VEC Q21 Q20 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q7 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f872255;       (* arm_SMLAL_VEC Q21 Q18 (Q7 :> LANE_S 0) 32 *)
  0x4fa72255;       (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a66;       (* arm_UZP1 Q6 Q19 Q21 32 *)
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
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0x0f90a293;       (* arm_SMULL_VEC Q19 Q20 (Q16 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb02293;       (* arm_SMLAL2_VEC Q19 Q20 (Q16 :> LANE_S 1) 32 *)
  0x0f872a53;       (* arm_SMLAL_VEC Q19 Q18 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f90aa95;       (* arm_SMULL_VEC Q21 Q20 (Q16 :> LANE_S 2) 32 *)
  0x9b087d82;       (* arm_MUL X2 X12 X8 *)
  0x9b097d83;       (* arm_MUL X3 X12 X9 *)
  0x9b087dc6;       (* arm_MUL X6 X14 X8 *)
  0x9b097dc7;       (* arm_MUL X7 X14 X9 *)
  0x9b0a09a8;       (* arm_MADD X8 X13 X10 X2 *)
  0x9b0b0da9;       (* arm_MADD X9 X13 X11 X3 *)
  0x9b0a19f0;       (* arm_MADD X16 X15 X10 X6 *)
  0x9b0b1df1;       (* arm_MADD X17 X15 X11 X7 *)
  0x4fb02a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q16 :> LANE_S 3) 32 *)
  0x0f902255;       (* arm_SMLAL_VEC Q21 Q18 (Q16 :> LANE_S 0) 32 *)
  0x4fb02255;       (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a67;       (* arm_UZP1 Q7 Q19 Q21 32 *)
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
  0x0f91a293;       (* arm_SMULL_VEC Q19 Q20 (Q17 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb12293;       (* arm_SMLAL2_VEC Q19 Q20 (Q17 :> LANE_S 1) 32 *)
  0x0f902a53;       (* arm_SMLAL_VEC Q19 Q18 (Q16 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb02a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 3) 32 *)
  0x4f4f5737;       (* arm_SHL_VEC Q23 Q25 15 64 128 *)
  0x4ef78673;       (* arm_ADD_VEC Q19 Q19 Q23 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f91aa95;       (* arm_SMULL_VEC Q21 Q20 (Q17 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb12a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q17 :> LANE_S 3) 32 *)
  0x0f912255;       (* arm_SMLAL_VEC Q21 Q18 (Q17 :> LANE_S 0) 32 *)
  0x4fb12255;       (* arm_SMLAL2_VEC Q21 Q18 (Q17 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f4f56d4;       (* arm_SHL_VEC Q20 Q22 15 64 128 *)
  0x4ef486b5;       (* arm_ADD_VEC Q21 Q21 Q20 64 128 *)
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
  0x4e951a70;       (* arm_UZP1 Q16 Q19 Q21 32 *)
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
  0x0f91aa53;       (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 2) 32 *)
  0x4fb12a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 3) 32 *)
  0x9142008c;       (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  0x9355a58c;       (* arm_SBFM X12 X12 21 41 *)
  0xd2a0010f;       (* arm_MOVZ X15 (word 8) 16 *)
  0x8b0f55ef;       (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  0x8b0f008d;       (* arm_ADD X13 X4 X15 *)
  0x936afdad;       (* arm_ASR X13 X13 42 *)
  0x914400ae;       (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  0x9356a9ce;       (* arm_SBFM X14 X14 22 42 *)
  0x8b0f04af;       (* arm_ADD X15 X5 (Shiftedreg X15 LSL 1) *)
  0x936bfdef;       (* arm_ASR X15 X15 43 *)
  0x9b08fd82;       (* arm_MNEG X2 X12 X8 *)
  0x9b09fd83;       (* arm_MNEG X3 X12 X9 *)
  0x9b08fdc4;       (* arm_MNEG X4 X14 X8 *)
  0x9b09fdc5;       (* arm_MNEG X5 X14 X9 *)
  0x9b1089aa;       (* arm_MSUB X10 X13 X16 X2 *)
  0x9b118dab;       (* arm_MSUB X11 X13 X17 X3 *)
  0x9b1091ec;       (* arm_MSUB X12 X15 X16 X4 *)
  0x9b1195ed;       (* arm_MSUB X13 X15 X17 X5 *)
  0x9a010021;       (* arm_ADC X1 X1 X1 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4f620672;       (* arm_SSHR_VEC Q18 Q19 30 64 128 *)
  0x4f5e5654;       (* arm_SHL_VEC Q20 Q18 30 64 128 *)
  0x6ef48673;       (* arm_SUB_VEC Q19 Q19 Q20 64 128 *)
  0x4e921a71;       (* arm_UZP1 Q17 Q19 Q18 32 *)
  0xaa0103f6;       (* arm_MOV X22 X1 *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ff9741;       (* arm_BNE (word 2093800) *)
  0xa9401fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&0))) *)
  0x9b0a7cc0;       (* arm_MUL X0 X6 X10 *)
  0x9b0b00e1;       (* arm_MADD X1 X7 X11 X0 *)
  0x937ffc20;       (* arm_ASR X0 X1 63 *)
  0xca00014a;       (* arm_EOR X10 X10 X0 *)
  0xcb00014a;       (* arm_SUB X10 X10 X0 *)
  0xca00016b;       (* arm_EOR X11 X11 X0 *)
  0xcb00016b;       (* arm_SUB X11 X11 X0 *)
  0x9e670152;       (* arm_FMOV_ItoF Q18 X10 0 *)
  0x4e181d92;       (* arm_INS_GEN Q18 X12 64 64 *)
  0x9e670173;       (* arm_FMOV_ItoF Q19 X11 0 *)
  0x4e181db3;       (* arm_INS_GEN Q19 X13 64 64 *)
  0x4e931a54;       (* arm_UZP1 Q20 Q18 Q19 32 *)
  0x4f215694;       (* arm_SHL_VEC Q20 Q20 1 32 128 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x4f630652;       (* arm_SSHR_VEC Q18 Q18 29 64 128 *)
  0x4f630673;       (* arm_SSHR_VEC Q19 Q19 29 64 128 *)
  0x4e931a52;       (* arm_UZP1 Q18 Q18 Q19 32 *)
  0x0f85a293;       (* arm_SMULL_VEC Q19 Q20 (Q5 :> LANE_S 0) 32 *)
  0x4fa52293;       (* arm_SMLAL2_VEC Q19 Q20 (Q5 :> LANE_S 1) 32 *)
  0x0f85aa95;       (* arm_SMULL_VEC Q21 Q20 (Q5 :> LANE_S 2) 32 *)
  0x4fa52a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q5 :> LANE_S 3) 32 *)
  0x0f852255;       (* arm_SMLAL_VEC Q21 Q18 (Q5 :> LANE_S 0) 32 *)
  0x4fa52255;       (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 1) 32 *)
  0x4f625676;       (* arm_SHL_VEC Q22 Q19 34 64 128 *)
  0x6f5e06d6;       (* arm_USHR_VEC Q22 Q22 34 64 128 *)
  0x4f620677;       (* arm_SSHR_VEC Q23 Q19 30 64 128 *)
  0x4ef786b7;       (* arm_ADD_VEC Q23 Q21 Q23 64 128 *)
  0x4f6256f7;       (* arm_SHL_VEC Q23 Q23 34 64 128 *)
  0x6f5e06f7;       (* arm_USHR_VEC Q23 Q23 34 64 128 *)
  0x0ea12ad6;       (* arm_XTN Q22 Q22 32 *)
  0x0ea12af7;       (* arm_XTN Q23 Q23 32 *)
  0x2f9fa2d8;       (* arm_UMULL_VEC Q24 Q22 (Q31 :> LANE_S 0) 32 *)
  0x4f625719;       (* arm_SHL_VEC Q25 Q24 34 64 128 *)
  0x6f5e0739;       (* arm_USHR_VEC Q25 Q25 34 64 128 *)
  0x2fbfa2d6;       (* arm_UMULL_VEC Q22 Q22 (Q31 :> LANE_S 1) 32 *)
  0x6f621716;       (* arm_USRA_VEC Q22 Q24 30 64 128 *)
  0x2f9fa2f7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 0) 32 *)
  0x4ef786d6;       (* arm_ADD_VEC Q22 Q22 Q23 64 128 *)
  0x4f6256d6;       (* arm_SHL_VEC Q22 Q22 34 64 128 *)
  0x6f5e06d6;       (* arm_USHR_VEC Q22 Q22 34 64 128 *)
  0x0ea12b37;       (* arm_XTN Q23 Q25 32 *)
  0x2f9faaf7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 2) 32 *)
  0x6ef78673;       (* arm_SUB_VEC Q19 Q19 Q23 64 128 *)
  0x0ea12ad7;       (* arm_XTN Q23 Q22 32 *)
  0x2f9faaf7;       (* arm_UMULL_VEC Q23 Q23 (Q31 :> LANE_S 2) 32 *)
  0x6ef786b5;       (* arm_SUB_VEC Q21 Q21 Q23 64 128 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x0f86a293;       (* arm_SMULL_VEC Q19 Q20 (Q6 :> LANE_S 0) 32 *)
  0x4fa62293;       (* arm_SMLAL2_VEC Q19 Q20 (Q6 :> LANE_S 1) 32 *)
  0x0f852a53;       (* arm_SMLAL_VEC Q19 Q18 (Q5 :> LANE_S 2) 32 *)
  0x4fa52a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f86aa95;       (* arm_SMULL_VEC Q21 Q20 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q6 :> LANE_S 3) 32 *)
  0x0f862255;       (* arm_SMLAL_VEC Q21 Q18 (Q6 :> LANE_S 0) 32 *)
  0x4fa62255;       (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a65;       (* arm_UZP1 Q5 Q19 Q21 32 *)
  0x4f2254a5;       (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  0x6f3e04a5;       (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  0x0f87a293;       (* arm_SMULL_VEC Q19 Q20 (Q7 :> LANE_S 0) 32 *)
  0x4fa72293;       (* arm_SMLAL2_VEC Q19 Q20 (Q7 :> LANE_S 1) 32 *)
  0x0f862a53;       (* arm_SMLAL_VEC Q19 Q18 (Q6 :> LANE_S 2) 32 *)
  0x4fa62a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f87aa95;       (* arm_SMULL_VEC Q21 Q20 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q7 :> LANE_S 3) 32 *)
  0x0f872255;       (* arm_SMLAL_VEC Q21 Q18 (Q7 :> LANE_S 0) 32 *)
  0x4fa72255;       (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a66;       (* arm_UZP1 Q6 Q19 Q21 32 *)
  0x4f2254c6;       (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  0x6f3e04c6;       (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  0x0f90a293;       (* arm_SMULL_VEC Q19 Q20 (Q16 :> LANE_S 0) 32 *)
  0x4fb02293;       (* arm_SMLAL2_VEC Q19 Q20 (Q16 :> LANE_S 1) 32 *)
  0x0f872a53;       (* arm_SMLAL_VEC Q19 Q18 (Q7 :> LANE_S 2) 32 *)
  0x4fa72a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f90aa95;       (* arm_SMULL_VEC Q21 Q20 (Q16 :> LANE_S 2) 32 *)
  0x4fb02a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q16 :> LANE_S 3) 32 *)
  0x0f902255;       (* arm_SMLAL_VEC Q21 Q18 (Q16 :> LANE_S 0) 32 *)
  0x4fb02255;       (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 1) 32 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a67;       (* arm_UZP1 Q7 Q19 Q21 32 *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0x0f91a293;       (* arm_SMULL_VEC Q19 Q20 (Q17 :> LANE_S 0) 32 *)
  0x4fb12293;       (* arm_SMLAL2_VEC Q19 Q20 (Q17 :> LANE_S 1) 32 *)
  0x0f902a53;       (* arm_SMLAL_VEC Q19 Q18 (Q16 :> LANE_S 2) 32 *)
  0x4fb02a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 3) 32 *)
  0x4f4f5737;       (* arm_SHL_VEC Q23 Q25 15 64 128 *)
  0x4ef78673;       (* arm_ADD_VEC Q19 Q19 Q23 64 128 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x0f91aa95;       (* arm_SMULL_VEC Q21 Q20 (Q17 :> LANE_S 2) 32 *)
  0x4fb12a95;       (* arm_SMLAL2_VEC Q21 Q20 (Q17 :> LANE_S 3) 32 *)
  0x0f912255;       (* arm_SMLAL_VEC Q21 Q18 (Q17 :> LANE_S 0) 32 *)
  0x4fb12255;       (* arm_SMLAL2_VEC Q21 Q18 (Q17 :> LANE_S 1) 32 *)
  0x4f4f56d4;       (* arm_SHL_VEC Q20 Q22 15 64 128 *)
  0x4ef486b5;       (* arm_ADD_VEC Q21 Q21 Q20 64 128 *)
  0x4f621675;       (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  0x4e951a70;       (* arm_UZP1 Q16 Q19 Q21 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f91aa53;       (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 2) 32 *)
  0x4fb12a53;       (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 3) 32 *)
  0x4f6216b3;       (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  0x4f620672;       (* arm_SSHR_VEC Q18 Q19 30 64 128 *)
  0x4f5e5654;       (* arm_SHL_VEC Q20 Q18 30 64 128 *)
  0x6ef48673;       (* arm_SUB_VEC Q19 Q19 Q20 64 128 *)
  0x4e921a71;       (* arm_UZP1 Q17 Q19 Q18 32 *)
  0x910083e0;       (* arm_ADD X0 SP (rvalue (word 32)) *)
  0xad001805;       (* arm_STP Q5 Q6 X0 (Immediate_Offset (iword (&0))) *)
  0xad014007;       (* arm_STP Q7 Q16 X0 (Immediate_Offset (iword (&32))) *)
  0x3d801011;       (* arm_STR Q17 X0 (Immediate_Offset (word 64)) *)
  0xb94023e0;       (* arm_LDR W0 SP (Immediate_Offset (word 32)) *)
  0xd340fc02;       (* arm_LSR X2 X0 0 *)
  0xb9402be0;       (* arm_LDR W0 SP (Immediate_Offset (word 40)) *)
  0xaa007842;       (* arm_ORR X2 X2 (Shiftedreg X0 LSL 30) *)
  0xb94033e0;       (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  0xaa00f042;       (* arm_ORR X2 X2 (Shiftedreg X0 LSL 60) *)
  0xb94033e0;       (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  0xd344fc03;       (* arm_LSR X3 X0 4 *)
  0xb9403be0;       (* arm_LDR W0 SP (Immediate_Offset (word 56)) *)
  0xaa006863;       (* arm_ORR X3 X3 (Shiftedreg X0 LSL 26) *)
  0xb94043e0;       (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  0xaa00e063;       (* arm_ORR X3 X3 (Shiftedreg X0 LSL 56) *)
  0xb94043e0;       (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  0xd348fc04;       (* arm_LSR X4 X0 8 *)
  0xb9404be0;       (* arm_LDR W0 SP (Immediate_Offset (word 72)) *)
  0xaa005884;       (* arm_ORR X4 X4 (Shiftedreg X0 LSL 22) *)
  0xb94053e0;       (* arm_LDR W0 SP (Immediate_Offset (word 80)) *)
  0xaa00d084;       (* arm_ORR X4 X4 (Shiftedreg X0 LSL 52) *)
  0xb94053e0;       (* arm_LDR W0 SP (Immediate_Offset (word 80)) *)
  0xd34cfc05;       (* arm_LSR X5 X0 12 *)
  0xb9405be0;       (* arm_LDR W0 SP (Immediate_Offset (word 88)) *)
  0xaa0048a5;       (* arm_ORR X5 X5 (Shiftedreg X0 LSL 18) *)
  0xb94063e0;       (* arm_LDR W0 SP (Immediate_Offset (word 96)) *)
  0xaa00c0a5;       (* arm_ORR X5 X5 (Shiftedreg X0 LSL 48) *)
  0xb94063e0;       (* arm_LDR W0 SP (Immediate_Offset (word 96)) *)
  0xd350fc06;       (* arm_LSR X6 X0 16 *)
  0xb9406be0;       (* arm_LDR W0 SP (Immediate_Offset (word 104)) *)
  0x93407c00;       (* arm_SBFM X0 X0 0 31 *)
  0x937ffc01;       (* arm_ASR X1 X0 63 *)
  0xd372c40c;       (* arm_LSL X12 X0 14 *)
  0x93c0c820;       (* arm_EXTR X0 X1 X0 50 *)
  0xab0c00c6;       (* arm_ADDS X6 X6 X12 *)
  0x928025ec;       (* arm_MOVN X12 (word 303) 0 *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xd28000ec;       (* arm_MOV X12 (rvalue (word 7)) *)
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
  0x910203ff;       (* arm_ADD SP SP (rvalue (word 128)) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_INV_P25519_EXEC = ARM_MK_EXEC_RULE bignum_inv_p25519_mc;;

let CORE_INV_P25519_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (12,16) bignum_inv_p25519_mc`);;

let PACKED_DIVSTEP_TAC n s =
  let s' = s + 8 in
  let k = mk_small_numeral(n-1) in
  let tm_c = subst [k,`k:num`] `divstep_cvec k (d,f,g)`
  and tm_g = subst [k,`k:num`] `divstep_gvec k (d,f,g)` in
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (s--s') THEN
  SUBGOAL_THEN
   (subst [k,`n:num`;
           mk_var("s"^string_of_int s',`:armstate`),`s:armstate`]
     `read X1 s = iword(divstep_cvec (SUC n) (d,f,g)) /\
      read X4 s = iword(divstep_hvec (SUC n) (d,f,g)) /\
      read X5 s = iword(divstep_gvec (SUC n) (d,f,g))`)
  MP_TAC THENL
   [ASM_SIMP_TAC(ARITH::DIVSTEP_GVEC_H::
                 map CONJUNCT2 [DIVSTEP_CVEC; DIVSTEP_HVEC]) THEN
    REWRITE_TAC[WORD_SUB_0; INT_SUB_RZERO; WORD_AND_1_IWORD] THEN
    REWRITE_TAC[COND_ID; NOT_CLAUSES] THEN
    REWRITE_TAC[TAUT `(if p then x else T) <=> p ==> x`] THEN
    MP_TAC(SPECL [k; `d:int`; `f:int`; `g:int`] DIVSTEP_CVEC_BOUND) THEN
    MP_TAC(SPECL [k; `d:int`; `f:int`; `g:int`] DIVSTEP_GVEC_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     (subst [tm_c,`c:int`; tm_g,`y:int`]
       `ival(iword c:int64) = c /\
        word_ishr (iword c:int64) 63 = iword(if c < &0 then -- &1 else &0) /\
        word_ishr (iword y:int64) 1 = iword(y div &2)`)
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN
      FIRST (map MATCH_MP_TAC
        [IVAL_IWORD_64; WORD_ISHR_63_IWORD; WORD_ISHR_1_IWORD]) THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[WORD_XOR_SIGNMASK_IWORD] THEN
    ASM_CASES_TAC (subst [tm_g,`y:int`] `y rem &2 = &1`) THEN
    ASM_CASES_TAC (subst [tm_c,`c:int`] `c:int < &0`) THEN
    ASM_REWRITE_TAC[INT_ARITH `x:int >= &0 <=> ~(x < &0)`] THEN
    REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_SUB; IWORD_INT_NEG;
                GSYM WORD_IWORD; WORD_SUB_0];
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X5 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X4 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X1 s = x`) o concl)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUC_CONV)) THEN
    STRIP_TAC];;

(* ------------------------------------------------------------------------- *)
(* The interleaving of the batch in the main loop.                           *)
(* ------------------------------------------------------------------------- *)

let hb_start = 0xbb8;;
let hb_end = 0x17d8;;

let hb_total,hb_gpos,hb_isneon =
  hinv_batch_tables CORE_INV_P25519_EXEC hb_start hb_end;;

let hb_pnum = `&57896044618658097711785492504343953926634992332820282019728792003956564819949:int`;;

let HSTEPS execth a b =
  let c0 = hb_gpos.(a-1) + 1 and c1 = hb_gpos.(b) in
  MAP_EVERY (fun c -> if hb_isneon.(c) then HNEON_STEP_TAC execth c
                      else ARM_STEPS_TAC execth [c]) (c0--c1);;

let HSTEPS_TAIL execth =
  let c0 = hb_gpos.(Array.length hb_gpos - 1) + 1 in
  MAP_EVERY (fun c -> HNEON_STEP_TAC execth c) (c0--hb_total);;

let HPACKED_DIVSTEP_TAC n s =
  let s' = hb_gpos.(s + 8) in
  let k = mk_small_numeral(n-1) in
  let tm_c = subst [k,`k:num`] `divstep_cvec k (d,f,g)`
  and tm_g = subst [k,`k:num`] `divstep_gvec k (d,f,g)` in
  HSTEPS CORE_INV_P25519_EXEC s (s + 8) THEN
  SUBGOAL_THEN
   (subst [k,`n:num`;
           mk_var("s"^string_of_int s',`:armstate`),`s:armstate`]
     `read X1 s = iword(divstep_cvec (SUC n) (d,f,g)) /\
      read X4 s = iword(divstep_hvec (SUC n) (d,f,g)) /\
      read X5 s = iword(divstep_gvec (SUC n) (d,f,g))`)
  MP_TAC THENL
   [ASM_SIMP_TAC(ARITH::DIVSTEP_GVEC_H::
                 map CONJUNCT2 [DIVSTEP_CVEC; DIVSTEP_HVEC]) THEN
    REWRITE_TAC[WORD_SUB_0; INT_SUB_RZERO; WORD_AND_1_IWORD] THEN
    REWRITE_TAC[COND_ID; NOT_CLAUSES] THEN
    REWRITE_TAC[TAUT `(if p then x else T) <=> p ==> x`] THEN
    MP_TAC(SPECL [k; `d:int`; `f:int`; `g:int`] DIVSTEP_CVEC_BOUND) THEN
    MP_TAC(SPECL [k; `d:int`; `f:int`; `g:int`] DIVSTEP_GVEC_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     (subst [tm_c,`c:int`; tm_g,`y:int`]
       `ival(iword c:int64) = c /\
        word_ishr (iword c:int64) 63 = iword(if c < &0 then -- &1 else &0) /\
        word_ishr (iword y:int64) 1 = iword(y div &2)`)
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN
      FIRST (map MATCH_MP_TAC
        [IVAL_IWORD_64; WORD_ISHR_63_IWORD; WORD_ISHR_1_IWORD]) THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[WORD_XOR_SIGNMASK_IWORD] THEN
    ASM_CASES_TAC (subst [tm_g,`y:int`] `y rem &2 = &1`) THEN
    ASM_CASES_TAC (subst [tm_c,`c:int`] `c:int < &0`) THEN
    ASM_REWRITE_TAC[INT_ARITH `x:int >= &0 <=> ~(x < &0)`] THEN
    REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_SUB; IWORD_INT_NEG;
                GSYM WORD_IWORD; WORD_SUB_0];
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X5 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X4 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X1 s = x`) o concl)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUC_CONV)) THEN
    STRIP_TAC];;

let hb_goal =
  `!d f g m00 m01 m10 m11 q0 q1 q2 q3 q4 q5 q6 q7 q16 q17 y0 y1 B pc
   stackpointer.
     ival d rem &2 = &1 /\ ival f rem &2 = &1 /\ abs(ival d) < &2 pow 62 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1aec) (stackpointer,32) /\
     abs(ival(m00:int64)) + abs(ival(m01:int64)) <= &2 pow 59 /\
     abs(ival(m10:int64)) + abs(ival(m11:int64)) <= &2 pow 59 /\
     hinv_norm 10 [q0;q1;q2;q3;q4] /\ hinv_norm 10 [q5;q6;q7;q16;q17] /\
     &2 * (ival m00 * hinv_val 10 [q0;q1;q2;q3;q4] 0 +
           ival m01 * hinv_val 10 [q0;q1;q2;q3;q4] 1) = &2 pow 60 * y0 /\
     &2 * (ival m10 * hinv_val 10 [q0;q1;q2;q3;q4] 0 +
           ival m11 * hinv_val 10 [q0;q1;q2;q3;q4] 1) = &2 pow 60 * y1 /\
     abs(y0) <= &2 pow 300 /\ abs(y1) <= &2 pow 300 /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= B /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 1) <= B /\
     B + &57896044618658097711785492504343953926634992332820282019728792003956564819949 <= &2 pow 300
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0xbb8) /\
               read SP s = stackpointer /\
               read X1 s = d /\ read X2 s = f /\ read X3 s = g /\
               read Q18 s = word_join m10 m00 /\
               read Q19 s = word_join m11 m01 /\
               read Q0 s = q0 /\ read Q1 s = q1 /\ read Q2 s = q2 /\
               read Q3 s = q3 /\ read Q4 s = q4 /\
               read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7 /\
               read Q16 s = q16 /\ read Q17 s = q17 /\
               read Q31 s = word 352429899932521712155)
          (\s. read PC s = word(pc + 0x17d8) /\
               read X1 s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
               (let M = divstep_mat 59 (ival d,ival f,ival g) in
                read X10 s = iword(M$1$1) /\
                read X11 s = iword(M$1$2) /\
                read X12 s = iword(M$2$1) /\
                read X13 s = iword(M$2$2)) /\
               hinv_norm 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s] /\
               hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                            read Q4 s] 0 = y0 /\
               hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                            read Q4 s] 1 = y1 /\
               read (memory :> bytes128 (word_add stackpointer (word 16))) s =
               word_join (iword(y1 div &2 pow 64):int64)
                 (iword(y0 div &2 pow 64):int64) /\
               hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                             read Q17 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 0 =
                     &2 * (ival m00 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                           ival m01 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                     mu * &57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 1 =
                     &2 * (ival m10 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                           ival m11 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                     mu * &57896044618658097711785492504343953926634992332820282019728792003956564819949))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 16))])`;;

let HB_TAC =
  MAP_EVERY
    (fun t -> GEN_REWRITE_TAC I [FORALL_IVAL_GEN] THEN
              X_GEN_TAC t THEN STRIP_TAC)
    [`d:int`; `f:int`; `g:int`] THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 10 [`[q0:int128;q1;q2;q3;q4]`; `[q5:int128;q6;q7;q16;q17]`]
    [`m00:int64`,`m01:int64`; `m10:int64`,`m11:int64`] THEN

  (*** The conversion of d, the extraction constant and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  HSTEPS CORE_INV_P25519_EXEC 1 7 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN

  (*** The first block of 20 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n-1)) (1--20) THEN

  (*** The unpacking of the first block ***)

  HSTEPS CORE_INV_P25519_EXEC 188 195 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of first update matrix to f and g ***)

  HSTEPS CORE_INV_P25519_EXEC 196 203 THEN
   HB_RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word(0 + val(iword(--x):int64) * val(iword g:int64)):int64 =
    iword(--(x * g))`]) THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[word_ishr; GSYM IWORD_INT_ADD]) THEN

  (*** Renaming new values and checking d bound and parity ***)

  SUBGOAL_THEN
    `abs(divstep_d 20 (d,f,g)) < &2 pow 62 + &40 /\
     divstep_d 20 (d,f,g) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    MP_TAC(SPECL [`20`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 62` THEN CONV_TAC INT_ARITH;
    ALL_TAC] THEN
  RENAME_DFG_TAC `d0:int` `f0:int` `g0:int` THEN

  (*** Get congruences on the new f and g, and prove oddness ***)

  SUBGOAL_THEN
   `(divstep_f 20 (d0,f0,g0) == --f) (mod (&2 pow 40)) /\
    (divstep_g 20 (d0,f0,g0) == --g) (mod (&2 pow 40))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `20`] DIVSTEP_MAT) THEN
    ASM_SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul;
                 DIMINDEX_2; LAMBDA_BETA; ISUM_2] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    SIMP_TAC[GSYM IWORD_INT_NEG; GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL] THEN
    REWRITE_TAC[GSYM INT_NEG_ADD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(a:int == --b) (mod p) <=> (b == --a) (mod p)`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_DIV THEN
    (CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
    EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
    REWRITE_TAC[IVAL_IWORD_CONG; GSYM INT_POW_ADD] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `f rem &2 = &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_REM_2_NEG] THEN
    TRANS_TAC EQ_TRANS `divstep_f 20 (d0,f0,g0) rem &2` THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SIMP_TAC[DIVSTEP_F_ODD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(d:int == f) (mod p) ==> q pow 1 divides p ==> (f == d) (mod q)`)) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The second packing ***)

  HSTEPS CORE_INV_P25519_EXEC 204 207 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The second block of 20 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+199)) (1--20) THEN

  (*** The unpacking of the second block ***)

  HSTEPS CORE_INV_P25519_EXEC 388 395 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of second update matrix to f and g ***)

  HSTEPS CORE_INV_P25519_EXEC 396 403 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word(0 + val(iword(--x):int64) * val(iword g:int64)):int64 =
    iword(--(x * g))`]) THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[word_ishr; GSYM IWORD_INT_ADD]) THEN

  (*** Renaming new values and checking d bound and parity ***)

  SUBGOAL_THEN
    `abs(divstep_d 20 (d,f,g)) < &2 pow 62 + &80 /\
     divstep_d 20 (d,f,g) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    MP_TAC(SPECL [`20`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 62 + &40` THEN CONV_TAC INT_ARITH;
    ALL_TAC] THEN
  RENAME_DFG_TAC `d1:int` `f1:int` `g1:int` THEN

  (*** Get congruences on the new f and g, and prove oddness ***)

  SUBGOAL_THEN
   `(divstep_f 20 (d1,f1,g1) == --f) (mod (&2 pow 40)) /\
    (divstep_g 20 (d1,f1,g1) == --g) (mod (&2 pow 40))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d1:int`; `f1:int`; `g1:int`; `20`] DIVSTEP_MAT) THEN
    ASM_SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul;
                 DIMINDEX_2; LAMBDA_BETA; ISUM_2] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    SIMP_TAC[GSYM IWORD_INT_NEG; GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL] THEN
    REWRITE_TAC[GSYM INT_NEG_ADD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(a:int == --b) (mod p) <=> (b == --a) (mod p)`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_DIV THEN
    (CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
    EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
    REWRITE_TAC[IVAL_IWORD_CONG; GSYM INT_POW_ADD] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `f rem &2 = &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_REM_2_NEG] THEN
    TRANS_TAC EQ_TRANS `divstep_f 20 (d1,f1,g1) rem &2` THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SIMP_TAC[DIVSTEP_F_ODD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(d:int == f) (mod p) ==> q pow 1 divides p ==> (f == d) (mod q)`)) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The third and final packing ***)

  HSTEPS CORE_INV_P25519_EXEC 404 407 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The first 10 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+399)) (1--10) THEN

  (*** The interspersed matrix multiplication ***)

  HSTEPS CORE_INV_P25519_EXEC 498 505 THEN

  (*** The final 9 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+407)) (11--19) THEN

  (*** The final unpacking is a little different as it's 19 not 20 ***)

  HSTEPS CORE_INV_P25519_EXEC 587 596 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_19H; DIVSTEP_MAT_UNPACK_19]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** The final matrix multiplication and recovery of d ***)

  HSTEPS CORE_INV_P25519_EXEC 597 605 THEN
  HSTEPS_TAIL CORE_INV_P25519_EXEC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [WORD_SUB_0; INT_SUB_RZERO; COND_ID; BITVAL_CLAUSES] o
    check (can (term_match [] `read X1 s = x`) o concl)) THEN
  ASM_SIMP_TAC[WORD_DIVSTEP_D_RECOVER] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_K_TAC (Some(678152731,452101820,-19,0)) 10
    ["Q0";"Q1";"Q2";"Q3";"Q4"] ["Q5";"Q6";"Q7";"Q16";"Q17"]
    `[q0:int128;q1;q2;q3;q4]` `[q5:int128;q6;q7;q16;q17]`
    (`m00:int64`,`m01:int64`,`m10:int64`,`m11:int64`) (`y0:int`,`y1:int`)
      `B:int` hb_pnum
    `memory :> bytes128 (word_add stackpointer (word 16))` THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s"^string_of_int hb_total) THEN

  (*** The ending mathematics ***)

  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[IWORD_IVAL; IWORD_INT_SUB; IWORD_INT_NEG; IWORD_INT_ADD;
           IWORD_INT_MUL; WORD_ADD; WORD_MUL; ADD_CLAUSES; WORD_VAL] THEN
  REWRITE_TAC[WORD_IWORD] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD;
              GSYM IWORD_INT_SUB; GSYM IWORD_INT_NEG] THEN
  SUBGOAL_THEN
   `divstep_d 59 (d0,f0,g0) = divstep_d 19 (d,f,g) /\
    divstep_mat 59 (d0,f0,g0) =
    imat_mul (divstep_mat 19 (d,f,g))
             (imat_mul (divstep_mat 20 (d1,f1,g1))
                       (divstep_mat 20 (d0,f0,g0)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ARITH_RULE `59 = 19 + 40`; DIVSTEP_MAT_ADD; DIVSTEP_DFG_ADD];
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2] THEN
    INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 40 (d0,f0,g0) = d /\
    (divstep_f 40 (d0,f0,g0) == f) (mod (&2 pow 19)) /\
    (divstep_g 40 (d0,f0,g0) == g) (mod (&2 pow 19)) /\
    divstep_mat 40 (d0,f0,g0) =
    imat_mul (divstep_mat 20 (d1,f1,g1))
             (divstep_mat 20 (d0,f0,g0))`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `59 = 19 + 40`;
                    DIVSTEP_MAT_ADD; DIVSTEP_DFG_ADD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_D_CONGRUENCE;
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL
   [`40`; `d1:int`; `divstep_f 20 (d0,f0,g0)`; `divstep_g 20 (d0,f0,g0)`;
    `f1:int`; `g1:int`; `20`]
   DIVSTEP_CONGRUENCE_NEG) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DIVSTEP_F_ODD]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `40 = 20 + 20`;
                  DIVSTEP_DFG_ADD; DIVSTEP_MAT_ADD] THEN
  CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(x:int == y) (mod p) ==> (y == z) (mod p) /\ q divides p
    ==> (x == z) (mod q)`)) THEN
  ASM_REWRITE_TAC[INTEGER_RULE
   `(--x:int == y) (mod p) <=> (x == --y) (mod p)`] THEN
  SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(x:int == y) (mod p) ==> q divides p ==> (x == y) (mod q)`)) THEN
  SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT];;

let HINV_BATCH_P25519 = time prove(hb_goal, HB_TAC);;

let HINV_DIVSTEP59_P25519 = prove
 (`!d f g pc.
       ensures arm
        (\s. aligned_bytes_loaded s (word pc)
                 (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
             read PC s = word(pc + 0x14c) /\
             read X1 s = d /\
             read X2 s = f /\
             read X3 s = g)
        (\s. read PC s = word(pc + 0xac0) /\
             (ival d rem &2 = &1 /\
              ival f rem &2 = &1 /\
              abs(ival d) < &2 pow 62 ==>
              read X1 s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
              let M = divstep_mat 59 (ival d,ival f,ival g) in
              read X10 s = iword(M$1$1) /\
              read X11 s = iword(M$1$2) /\
              read X12 s = iword(M$2$1) /\
              read X13 s = iword(M$2$2)))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY
    (fun t -> GEN_REWRITE_TAC I [FORALL_IVAL_GEN] THEN
              X_GEN_TAC t THEN STRIP_TAC)
    [`d:int`; `f:int`; `g:int`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]) THEN
  X_GEN_TAC `pc:num` THEN REWRITE_TAC[SOME_FLAGS] THEN

  (*** Globalize the odd(d), odd(f) and |d| < 2^62 assumption ***)

  ASM_CASES_TAC `d rem &2 = &1 /\ f rem &2 = &1 /\ abs(d:int) < &2 pow 62` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ARM_QUICKSIM_TAC CORE_INV_P25519_EXEC [`read X0 s = x`] (1--605)] THEN

  (*** The conversion of d, the extraction constant and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--7) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN

  (*** The first block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n-1)) (1--20) THEN

  (*** The unpacking of the first block ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (188--195) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of first update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (196--203) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word(0 + val(iword(--x):int64) * val(iword g:int64)):int64 =
    iword(--(x * g))`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[word_ishr; GSYM IWORD_INT_ADD]) THEN

  (*** Renaming new values and checking d bound and parity ***)

  SUBGOAL_THEN
    `abs(divstep_d 20 (d,f,g)) < &2 pow 62 + &40 /\
     divstep_d 20 (d,f,g) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    MP_TAC(SPECL [`20`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 62` THEN CONV_TAC INT_ARITH;
    ALL_TAC] THEN
  RENAME_DFG_TAC `d0:int` `f0:int` `g0:int` THEN

  (*** Get congruences on the new f and g, and prove oddness ***)

  SUBGOAL_THEN
   `(divstep_f 20 (d0,f0,g0) == --f) (mod (&2 pow 40)) /\
    (divstep_g 20 (d0,f0,g0) == --g) (mod (&2 pow 40))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `20`] DIVSTEP_MAT) THEN
    ASM_SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul;
                 DIMINDEX_2; LAMBDA_BETA; ISUM_2] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    SIMP_TAC[GSYM IWORD_INT_NEG; GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL] THEN
    REWRITE_TAC[GSYM INT_NEG_ADD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(a:int == --b) (mod p) <=> (b == --a) (mod p)`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_DIV THEN
    (CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
    EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
    REWRITE_TAC[IVAL_IWORD_CONG; GSYM INT_POW_ADD] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `f rem &2 = &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_REM_2_NEG] THEN
    TRANS_TAC EQ_TRANS `divstep_f 20 (d0,f0,g0) rem &2` THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SIMP_TAC[DIVSTEP_F_ODD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(d:int == f) (mod p) ==> q pow 1 divides p ==> (f == d) (mod q)`)) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The second packing ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (204--207) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The second block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+199)) (1--20) THEN

  (*** The unpacking of the second block ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (388--395) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of second update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (396--403) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
   `word(0 + val(iword(--x):int64) * val(iword g:int64)):int64 =
    iword(--(x * g))`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[word_ishr; GSYM IWORD_INT_ADD]) THEN

  (*** Renaming new values and checking d bound and parity ***)

  SUBGOAL_THEN
    `abs(divstep_d 20 (d,f,g)) < &2 pow 62 + &80 /\
     divstep_d 20 (d,f,g) rem &2 = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    MP_TAC(SPECL [`20`; `d:int`; `f:int`; `g:int`] DIVSTEP_D_BOUND) THEN
    UNDISCH_TAC `abs(d:int) < &2 pow 62 + &40` THEN CONV_TAC INT_ARITH;
    ALL_TAC] THEN
  RENAME_DFG_TAC `d1:int` `f1:int` `g1:int` THEN

  (*** Get congruences on the new f and g, and prove oddness ***)

  SUBGOAL_THEN
   `(divstep_f 20 (d1,f1,g1) == --f) (mod (&2 pow 40)) /\
    (divstep_g 20 (d1,f1,g1) == --g) (mod (&2 pow 40))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d1:int`; `f1:int`; `g1:int`; `20`] DIVSTEP_MAT) THEN
    ASM_SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul;
                 DIMINDEX_2; LAMBDA_BETA; ISUM_2] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    SIMP_TAC[GSYM IWORD_INT_NEG; GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL] THEN
    REWRITE_TAC[GSYM INT_NEG_ADD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(a:int == --b) (mod p) <=> (b == --a) (mod p)`] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_CONG_DIV THEN
    (CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[INT_MUL_RNEG] THEN MATCH_MP_TAC(INTEGER_RULE
     `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
    EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN
    REWRITE_TAC[IVAL_IWORD_CONG; GSYM INT_POW_ADD] THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `f rem &2 = &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_REM_2_NEG] THEN
    TRANS_TAC EQ_TRANS `divstep_f 20 (d1,f1,g1) rem &2` THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_SIMP_TAC[DIVSTEP_F_ODD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(d:int == f) (mod p) ==> q pow 1 divides p ==> (f == d) (mod q)`)) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The third and final packing ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (404--407) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The first 10 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+399)) (1--10) THEN

  (*** The interspersed matrix multiplication ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (498--505) THEN

  (*** The final 9 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+407)) (11--19) THEN

  (*** The final unpacking is a little different as it's 19 not 20 ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (587--596) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_19H; DIVSTEP_MAT_UNPACK_19]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** The final matrix multiplication and recovery of d ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (597--605) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [WORD_SUB_0; INT_SUB_RZERO; COND_ID; BITVAL_CLAUSES] o
    check (can (term_match [] `read X1 s = x`) o concl)) THEN
  ASM_SIMP_TAC[WORD_DIVSTEP_D_RECOVER] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s605" THEN

  (*** The ending mathematics ***)

  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[IWORD_IVAL; IWORD_INT_SUB; IWORD_INT_NEG; IWORD_INT_ADD;
           IWORD_INT_MUL; WORD_ADD; WORD_MUL; ADD_CLAUSES; WORD_VAL] THEN
  REWRITE_TAC[WORD_IWORD] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_ADD;
              GSYM IWORD_INT_SUB; GSYM IWORD_INT_NEG] THEN
  SUBGOAL_THEN
   `divstep_d 59 (d0,f0,g0) = divstep_d 19 (d,f,g) /\
    divstep_mat 59 (d0,f0,g0) =
    imat_mul (divstep_mat 19 (d,f,g))
             (imat_mul (divstep_mat 20 (d1,f1,g1))
                       (divstep_mat 20 (d0,f0,g0)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ARITH_RULE `59 = 19 + 40`; DIVSTEP_MAT_ADD; DIVSTEP_DFG_ADD];
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2] THEN
    INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 40 (d0,f0,g0) = d /\
    (divstep_f 40 (d0,f0,g0) == f) (mod (&2 pow 19)) /\
    (divstep_g 40 (d0,f0,g0) == g) (mod (&2 pow 19)) /\
    divstep_mat 40 (d0,f0,g0) =
    imat_mul (divstep_mat 20 (d1,f1,g1))
             (divstep_mat 20 (d0,f0,g0))`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `59 = 19 + 40`;
                    DIVSTEP_MAT_ADD; DIVSTEP_DFG_ADD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_D_CONGRUENCE;
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL
   [`40`; `d1:int`; `divstep_f 20 (d0,f0,g0)`; `divstep_g 20 (d0,f0,g0)`;
    `f1:int`; `g1:int`; `20`]
   DIVSTEP_CONGRUENCE_NEG) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DIVSTEP_F_ODD]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `40 = 20 + 20`;
                  DIVSTEP_DFG_ADD; DIVSTEP_MAT_ADD] THEN
  CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(x:int == y) (mod p) ==> (y == z) (mod p) /\ q divides p
    ==> (x == z) (mod q)`)) THEN
  ASM_REWRITE_TAC[INTEGER_RULE
   `(--x:int == y) (mod p) <=> (x == --y) (mod p)`] THEN
  SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `(x:int == y) (mod p) ==> q divides p ==> (x == y) (mod q)`)) THEN
  SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT]);;

let dig_goal = `!m00 m01 m10 m11 f g f' g' pc stackpointer.
     abs(m00) <= &2 pow 59 /\ abs(m01) <= &2 pow 59 /\
     abs(m10) <= &2 pow 59 /\ abs(m11) <= &2 pow 59 /\
     m00 * f + m01 * g = &2 pow 59 * f' /\
     m10 * f + m11 * g = &2 pow 59 * g' /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1aec) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0xad8) /\
               read SP s = stackpointer /\
               read X10 s = iword m00 /\ read X11 s = iword m01 /\
               read X12 s = iword m10 /\ read X13 s = iword m11 /\
               read (memory :> bytes64 stackpointer) s = iword f /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
               iword g /\
               read (memory :> bytes64 (word_add stackpointer (word 16))) s =
               iword(f div &2 pow 64) /\
               read (memory :> bytes64 (word_add stackpointer (word 24))) s =
               iword(g div &2 pow 64))
          (\s. read PC s = word(pc + 0xbb4) /\
               read X2 s = iword f' /\ read X3 s = iword g' /\
               read (memory :> bytes64 stackpointer) s = iword f' /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
               iword g')
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,16)])`;;

let HINV_DIGITS_P25519_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--14) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; COND_SWAP]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  SUBGOAL_THEN
   `ival(iword m00:int64) = m00 /\ ival(iword m01:int64) = m01 /\
    ival(iword m10:int64) = m10 /\ ival(iword m11:int64) = m11`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IWORD_CASES_ABS]) THEN
  SUBGOAL_THEN
   `val(iword(abs m00):int64) <= 2 EXP 59 /\
    val(iword(abs m01):int64) <= 2 EXP 59 /\
    val(iword(abs m10):int64) <= 2 EXP 59 /\
    val(iword(abs m11):int64) <= 2 EXP 59`
  (STRIP_ASSUME_TAC o CONV_RULE NUM_REDUCE_CONV) THENL
   [REWRITE_TAC[iword] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC VAL_WORD_LE THEN
    SIMP_TAC[GSYM INT_OF_NUM_CLAUSES; INT_OF_NUM_OF_INT; INT_ABS_POS;
             INT_REM_POS_EQ] THEN
    REWRITE_TAC[DIMINDEX_64] THEN MATCH_MP_TAC INT_REM_LE THEN
    ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC
   [17;20;22;23;24;25;27;28;29;30;32;33;34;35;37;38;39;40;
    42;43;45;46;48;49;51;52] (15--55) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~carry_s17 /\ ~carry_s20`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; BITVAL_CLAUSES])) THENL
   [CONJ_TAC THENL
     [HINV_NOCARRY_TAC `carry_s17:bool`; HINV_NOCARRY_TAC `carry_s20:bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_AND_MASK; WORD_XOR_MASK;
                              GSYM INT_OF_NUM_POW]) THEN
  HINV_DIGITS_ROW_TAC (`sum_s29:int64`,`sum_s46:int64`) (`m00:int`,`m01:int`)
    (`f:int`,`g:int`) THEN
  HINV_DIGITS_ROW_TAC (`sum_s39:int64`,`sum_s52:int64`) (`m10:int`,`m11:int`)
    (`f:int`,`g:int`) THEN
  SUBGOAL_THEN
   `word_subword (word_join (sum_s46:int64) (sum_s29:int64):int128)
                 (59,64):int64 = iword f' /\
    word_subword (word_join (sum_s52:int64) (sum_s39:int64):int128)
                 (59,64):int64 = iword g'`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC HINV_EXTR59 THENL
   [UNDISCH_THEN `(m00:int) * f + m01 * g = &2 pow 59 * f'` (SUBST1_TAC o SYM);
    UNDISCH_THEN `(m10:int) * f + m11 * g = &2 pow 59 * g'`
      (SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[];;

let HINV_DIGITS_P25519 = time prove(dig_goal, HINV_DIGITS_P25519_TAC);;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_25519 = new_definition `p_25519 = 57896044618658097711785492504343953926634992332820282019728792003956564819949`;;

(* The loop invariant at the head (and, with the flag, at the bne). *)
let hinv_inv_p25519 = `\i s.
   read SP s = stackpointer /\
   read Q31 s = word 352429899932521712155 /\
   read X20 s = z /\
   read X21 s = word(9 - i) /\
   read X22 s = iword(divstep_d (59 * (i + 1)) (&1,&p_25519,&n rem &p_25519)) /\
   (let M = divstep_mat 59
             (divstep_d (59 * i) (&1,&p_25519,&n rem &p_25519),
              divstep_f (59 * i) (&1,&p_25519,&n rem &p_25519),
              divstep_g (59 * i) (&1,&p_25519,&n rem &p_25519)) in
    read X10 s = iword(M$1$1) /\ read X11 s = iword(M$1$2) /\
    read X12 s = iword(M$2$1) /\ read X13 s = iword(M$2$2)) /\
   read (memory :> bytes64 stackpointer) s =
   iword(divstep_f (59 * i) (&1,&p_25519,&n rem &p_25519)) /\
   read (memory :> bytes64 (word_add stackpointer (word 8))) s =
   iword(divstep_g (59 * i) (&1,&p_25519,&n rem &p_25519)) /\
   read (memory :> bytes64 (word_add stackpointer (word 16))) s =
   iword(divstep_f (59 * i) (&1,&p_25519,&n rem &p_25519) div &2 pow 64) /\
   read (memory :> bytes64 (word_add stackpointer (word 24))) s =
   iword(divstep_g (59 * i) (&1,&p_25519,&n rem &p_25519) div &2 pow 64) /\
   hinv_norm 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] /\
   hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] 0 =
   divstep_f (59 * i) (&1,&p_25519,&n rem &p_25519) /\
   hinv_val 10 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s] 1 =
   divstep_g (59 * i) (&1,&p_25519,&n rem &p_25519) /\
   hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s; read Q17 s] /\
   (&v0 * divstep_f (59 * i) (&1,&p_25519,&n rem &p_25519) ==
    &n * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                      read Q17 s] 0)
   (mod &p_25519) /\
   (&v0 * divstep_g (59 * i) (&1,&p_25519,&n rem &p_25519) ==
    &n * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                      read Q17 s] 1)
   (mod &p_25519) /\
   abs(hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s; read Q17 s] 0)
   <= &(i + 1) * &p_25519 /\
   abs(hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s; read Q17 s] 1)
   <= &(i + 1) * &p_25519 /\
   (p_25519 divides n
    ==> &p_25519 divides
        hinv_val 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                     read Q17 s] 0)`;;

let hinv_loop_goal = list_mk_forall
 ([`i:num`; `n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p25519,`invp:num->armstate->bool`]
 `i < 9 /\ coprime(v0,p_25519) /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1aec) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0xac8) /\ invp i s)
          (\s. read PC s = word(pc + 0x17e0) /\ invp (i + 1) s /\
               (read ZF s <=> i + 1 = 9))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`);;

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

let hinv_batch_inst =
  REWRITE_RULE[GSYM p_25519; HINV_IVAL_IWORD_REM2;
     ASSUME `ival(iword m00:int64) = m00`; ASSUME `ival(iword m01:int64) = m01`;
     ASSUME `ival(iword m10:int64) = m10`; ASSUME `ival(iword m11:int64) = m11`;
     ASSUME `ival(iword d1:int64) = d1`;
     ASSUME `divstep_d 59 (d1,ival(iword f1:int64),ival(iword g1:int64)) =
             divstep_d 59 (d1,f1,g1)`;
     ASSUME `divstep_mat 59 (d1,ival(iword f1:int64),ival(iword g1:int64)) =
             divstep_mat 59 (d1,f1,g1)`]
  (CONV_RULE(ONCE_DEPTH_CONV let_CONV)
   (SPECL
    [`iword d1:int64`; `iword f1:int64`; `iword g1:int64`;
     `iword m00:int64`; `iword m01:int64`; `iword m10:int64`; `iword m11:int64`;
     `q0:int128`; `q1:int128`; `q2:int128`; `q3:int128`; `q4:int128`;
     `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`; `q17:int128`;
     `f1:int`; `g1:int`; `&(i + 1) * &p_25519:int`; `pc:num`;
     `stackpointer:int64`]
    HINV_BATCH_P25519));;

let HINV_LOOP_P25519_TAC =
(REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
    `q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q5:int128`,`read Q5`;
    `q6:int128`,`read Q6`; `q7:int128`,`read Q7`; `q16:int128`,`read Q16`;
    `q17:int128`,`read Q17`] THEN
  ABBREV_TAC `t = (&1:int,&p_25519:int,&n rem &p_25519:int)`) THEN

(SUBGOAL_THEN
   `divstep_d (59 * ((i + 1) + 1)) t =
    divstep_d 59 (divstep_d (59 * (i + 1)) t,divstep_f (59 * (i + 1)) t,
                  divstep_g (59 * (i + 1)) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_f 59
    (divstep_d (59 * i) t,divstep_f (59 * i) t,divstep_g (59 * i) t) =
    divstep_f (59 * (i + 1)) t /\
    divstep_g 59
      (divstep_d (59 * i) t,divstep_f (59 * i) t,divstep_g (59 * i) t) =
    divstep_g (59 * (i + 1)) t`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN CONJ_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC]) THEN

(SUBGOAL_THEN
   `divstep_f (59 * i) t rem &2 = &1 /\
    divstep_f (59 * (i + 1)) t rem &2 = &1 /\
    divstep_d (59 * (i + 1)) t rem &2 = &1 /\
    abs(divstep_d (59 * (i + 1)) t) < &2 pow 62 /\
    abs(divstep_f (59 * i) t) <= &2 pow 256 /\
    abs(divstep_g (59 * i) t) <= &2 pow 256 /\
    abs(divstep_f (59 * (i + 1)) t) <= &2 pow 256 /\
    abs(divstep_g (59 * (i + 1)) t) <= &2 pow 256 /\
    (p_25519 divides n ==> divstep_g (59 * i) t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[HINV_DFG_BOUNDS_P25519] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`59 * (i + 1)`; `&1:int`; `&p_25519:int`;
                    `&n rem &p_25519:int`]
        DIVSTEP_D_BOUND) THEN
      SUBGOAL_THEN `&(59 * (i + 1)):int <= &531` MP_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN UNDISCH_TAC `i < 9` THEN ARITH_TAC;
        ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC]) THEN

(ABBREV_TAC `d1 = divstep_d (59 * (i + 1)) t` THEN
  ABBREV_TAC `f1 = divstep_f (59 * (i + 1)) t` THEN
  ABBREV_TAC `g1 = divstep_g (59 * (i + 1)) t` THEN
  ABBREV_TAC `d0 = divstep_d (59 * i) t` THEN
  ABBREV_TAC `f0 = divstep_f (59 * i) t` THEN
  ABBREV_TAC `g0 = divstep_g (59 * i) t` THEN
  ABBREV_TAC `m00 = divstep_mat 59 (d0,f0,g0)$1$1` THEN
  ABBREV_TAC `m01 = divstep_mat 59 (d0,f0,g0)$1$2` THEN
  ABBREV_TAC `m10 = divstep_mat 59 (d0,f0,g0)$2$1` THEN
  ABBREV_TAC `m11 = divstep_mat 59 (d0,f0,g0)$2$2`) THEN

(SUBGOAL_THEN
   `(m00:int) * f0 + m01 * g0 = &2 pow 59 * f1 /\
    (m10:int) * f0 + m11 * g0 = &2 pow 59 * g1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `59`] DIVSTEP_MAT) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul; DIMINDEX_2;
             LAMBDA_BETA; ISUM_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`59`; `(d0:int,f0:int,g0:int)`] DIVSTEP_MAT_ABS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN

(SUBGOAL_THEN
   `ival(iword m00:int64) = m00 /\ ival(iword m01:int64) = m01 /\
    ival(iword m10:int64) = m10 /\ ival(iword m11:int64) = m11 /\
    ival(iword d1:int64) = d1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_d 59 (d1,ival(iword f1:int64),ival(iword g1:int64)) =
    divstep_d 59 (d1,f1,g1) /\
    divstep_mat 59 (d1,ival(iword f1:int64),ival(iword g1:int64)) =
    divstep_mat 59 (d1,f1,g1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_D_CONGRUENCE;
      MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE] THEN
    REWRITE_TAC[HINV_IVAL_IWORD_CONG59];
    ALL_TAC]) THEN

(ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_INSERT_ZX])) THEN

(MP_TAC(SPECL [`m00:int`; `m01:int`; `m10:int`; `m11:int`; `f0:int`; `g0:int`;
                `f1:int`; `g1:int`; `pc:num`; `stackpointer:int64`]
               HINV_DIGITS_P25519) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s5"]) THEN

(ARM_STEPS_TAC CORE_INV_P25519_EXEC [6]) THEN

(MP_TAC hinv_batch_inst THEN ANTS_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_MUL_ASSOC] THEN CONV_TAC INT_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 256` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 256` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[p_25519; INT_OF_NUM_CLAUSES] THEN
      UNDISCH_TAC `i < 9` THEN ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s7"]) THEN

(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HINV_BYTES128_SPLIT16) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s7:armstate`))))
   [`fg0:int128`,`read Q0`; `fg1:int128`,`read Q1`; `fg2:int128`,`read Q2`;
    `fg3:int128`,`read Q3`; `fg4:int128`,`read Q4`; `uv0:int128`,`read Q5`;
    `uv1:int128`,`read Q6`; `uv2:int128`,`read Q7`; `uv3:int128`,`read Q16`;
    `uv4:int128`,`read Q17`] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (8--9)) THEN

(SUBGOAL_THEN `word_sub (word (9 - i)) (word 1):int64 = word(9 - (i + 1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `9 - (i + 1) = (9 - i) - 1`] THEN
    GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 9 ==> 1 <= 9 - i`];
    ALL_TAC] THEN
  VAL_INT64_TAC `9 - (i + 1)` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) THEN

(REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `m00:int`; `m01:int`; `mu:int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P25519];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `m10:int`; `m11:int`; `mu':int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_P25519];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `m00:int`; `m01:int`; `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `m10:int`; `m11:int`;
        `mu':int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `divstep_mat 59 (d0,f0,g0)$1$2 = &0` MP_TAC THENL
     [MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MATCH_MP_TAC HINV_UV_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `m00:int`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_P25519];
    UNDISCH_TAC `i < 9` THEN ARITH_TAC]);;

let HINV_LOOP_P25519 = prove(hinv_loop_goal, HINV_LOOP_P25519_TAC);;

let hinv_init_goal = list_mk_forall
 ([`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p25519,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,0x1aec) (stackpointer,128)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
            read PC s = word pc /\
            read SP s = stackpointer /\
            C_ARGUMENTS [z; x] s /\
            bignum_from_memory (x,4) s = n)
       (\s. read PC s = word(pc + 0xac8) /\ invp 0 s)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17; X20; X21; X22] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                   Q21; Q22; Q23; Q24; Q25; Q31] ,,
        MAYCHANGE [memory :> bytes(stackpointer,128)])`);;

let hinv_init_goal = subst [`1`,`v0:num`] hinv_init_goal;;

let hinv_init_pnum = num_of_string
  "57896044618658097711785492504343953926634992332820282019728792003956564819949";;

let HINV_INIT_FG_TAC (asl,w as gl) =
  let qexprs = map (fun i -> hinv_qval asl `s67:armstate`
                     (mk_const("Q"^string_of_int i,[]))) (0--4) in
  ASSUME_TAC(HINV_INIT_FG_FACTS 10 qexprs hinv_init_pnum hinv_init_gtm) gl;;

let HINV_INIT_P25519_TAC =
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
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

  (*** Stores of the low f and g words and packing of the 30-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (25--64) THEN
  HINV_Q_FROM_64_TAC "s64" [32;48;64;80;96] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (65--67) THEN
  HINV_INIT_FG_TAC THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (68--83) THEN
  HINV_UV_CONST_TAC "s83" THEN

  (*** The first batch of 59 divsteps ***)

  MP_TAC(SPECL [`word 1:int64`; `word 18446744073709551597:int64`;
                `g_0:int64`; `pc:num`] HINV_DIVSTEP59_P25519) THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s84" THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term ((=) `ival(word 1:int64)`)) (concl th))) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IVAL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (85--86) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The final mathematics ***)

  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; CONJUNCT1 DIVSTEP_D;
              CONJUNCT1 DIVSTEP_F; CONJUNCT1 DIVSTEP_G] THEN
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
  SUBGOAL_THEN
   `divstep_d 59 (&1,-- &19,ival(g_0:int64)) =
    divstep_d 59 (&1,&p_25519,&n rem &p_25519) /\
    divstep_mat 59 (&1,-- &19,ival(g_0:int64)) =
    divstep_mat 59 (&1,&p_25519,&n rem &p_25519)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_D_CONGRUENCE;
      MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE] THEN
    (CONJ_TAC THENL
     [REWRITE_TAC[p_25519; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IVAL_LOW_CONG]]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV WORD_IWORD_CONV) THEN CONV_TAC WORD_REDUCE_CONV;
    ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IWORD_BIGNUM_LOW];
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_DIV] THEN
    SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 EXP 64`)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_DIV; HINV_IWORD_BIGNUM_LOW];
    REWRITE_TAC[p_25519];
    ASM_REWRITE_TAC[HINV_VAL_JOIN4; INT_OF_NUM_REM];
    SPEC_TAC(`&p_25519:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[p_25519; INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV]);;

let HINV_INIT_P25519 = prove(hinv_init_goal, HINV_INIT_P25519_TAC);;

(* The final update of u and v (both rows, v unused). *)

let hf_goal = `!m00 m01 m10 m11 q5 q6 q7 q16 q17 B pc.
     abs(ival(m00:int64)) + abs(ival(m01:int64)) <= &2 pow 59 /\
     abs(ival(m10:int64)) + abs(ival(m11:int64)) <= &2 pow 59 /\
     hinv_norm 10 [q5;q6;q7;q16;q17] /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= B /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 1) <= B /\
     B + &57896044618658097711785492504343953926634992332820282019728792003956564819949 <= &2 pow 300
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0x1814) /\
               read Q18 s = word_join m10 m00 /\
               read Q19 s = word_join m11 m01 /\
               read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7 /\
               read Q16 s = q16 /\ read Q17 s = q17 /\
               read Q31 s = word 352429899932521712155)
          (\s. read PC s = word(pc + 0x19a4) /\
               hinv_norm 10 [read Q5 s; read Q6 s; read Q7 s; read Q16 s;
                             read Q17 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 0 =
                     &2 * (ival m00 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                           ival m01 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                     mu * &57896044618658097711785492504343953926634992332820282019728792003956564819949) /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 10 [read Q5 s; read Q6 s; read Q7 s;
                                              read Q16 s; read Q17 s] 1 =
                     &2 * (ival m10 * hinv_val 10 [q5;q6;q7;q16;q17] 0 +
                           ival m11 * hinv_val 10 [q5;q6;q7;q16;q17] 1) +
                     mu * &57896044618658097711785492504343953926634992332820282019728792003956564819949))
          (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24;
                      Q25])`;;

let HF_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 10 [`[q5:int128;q6;q7;q16;q17]`]
    [`m00:int64`,`m01:int64`; `m10:int64`,`m11:int64`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun c -> HNEON_STEP_TAC CORE_INV_P25519_EXEC c) (1--100) THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_UV_K_TAC (Some(678152731,452101820,-19,0)) 10
    ["Q5";"Q6";"Q7";"Q16";"Q17"] `[q5:int128;q6;q7;q16;q17]`
    (`m00:int64`,`m01:int64`,`m10:int64`,`m11:int64`) `B:int` hb_pnum THEN
  ASM_REWRITE_TAC[];;

let HINV_FINAL_UV_P25519 = prove(hf_goal, HF_TAC);;

let hinv_fred_goal = `!z q5 q6 q7 q16 q17 pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1aec) (stackpointer,128) /\
     nonoverlapping (word pc,0x1aec) (z,32) /\
     nonoverlapping (z,32) (stackpointer,128) /\
     hinv_norm 10 [q5;q6;q7;q16;q17] /\
     abs(hinv_val 10 [q5;q6;q7;q16;q17] 0) <= &11 * &p_25519
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
               read PC s = word(pc + 0x19a4) /\
               read SP s = stackpointer /\ read X20 s = z /\
               read Q5 s = q5 /\ read Q6 s = q6 /\ read Q7 s = q7 /\
               read Q16 s = q16 /\ read Q17 s = q17)
          (\s. read PC s = word(pc + 0x1aec) /\
               &(bignum_from_memory(z,4) s) =
               hinv_val 10 [q5;q6;q7;q16;q17] 0 rem &p_25519)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,128)])`;;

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

let HINV_PACK_10 = HINV_PACK_RULE 10;;

let hinv_fr_limbs = hinv_fr_limbs_of
 [`q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`; `q17:int128`];;

let HINV_FRED_TAC =
  let packth = INST (zip hinv_fr_limbs (hinv_pack_wvars 10)) HINV_PACK_10 in
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`;
    `q17:int128`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  (*** Store the u row to the stack and reload it as 32-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--4) THEN
  HINV_W32_FROM_Q_TAC "s4" [32;48;64;80;96] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (5--36) THEN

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
  MAP_EVERY (fun (r,v) -> HINV_ABBREV_READ_TAC r `s36:armstate` v)
   [`X2`,"x2v"; `X3`,"x3v"; `X4`,"x4v"; `X5`,"x5v"; `X6`,"x6v"] THEN

  (*** Add 16 * p to make it nonnegative ***)

  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [38;40;42;44;46] (37--46) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46]):int =
    hinv_val 10 [q5;q6;q7;q16;q17] 0 + &16 * &p_25519`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46] +
      2 EXP 320 * bitval carry_s46 =
      val(x2v:int64) + 2 EXP 64 * val(x3v:int64) + 2 EXP 128 * val(x4v:int64) +
      2 EXP 192 * val(x5v:int64) + 2 EXP 256 * val(x6v:int64) + 16 * p_25519`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `x6v:int64` IVAL_VAL) THEN
    MP_TAC(SPEC `[sum_s38:int64; sum_s40; sum_s42; sum_s44; sum_s46]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 10 [q5:int128;q6;q7;q16;q17] 0) <= &11 * &p_25519`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) =
        `hinv_val 10 [q5:int128;q6;q7;q16;q17] 0`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ival(x6v:int64)`))
        (concl th))) THEN
    REWRITE_TAC[p_25519] THEN
    BOOL_CASES_TAC `carry_s46:bool` THEN
    BOOL_CASES_TAC `bit 63 (x6v:int64)` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** Bound the value, then fold the bits from 255 up twice ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46] <=
    27 * p_25519`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(fun th -> if can (term_match []
       `&(bignum_of_wordlist l):int = x`) (concl th)
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
        `abs(hinv_val 10 [q5:int128;q6;q7;q16;q17] 0) <= &11 * &p_25519`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(sum_s46:int64) < 2 EXP 58` ASSUME_TAC THENL
   [UNDISCH_TAC
    `bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46] <=
     27 * p_25519` THEN
    REWRITE_TAC[bignum_of_wordlist; p_25519] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC] THEN
  HINV_FOLD255_TAC CORE_INV_P25519_EXEC 47
    ["sum_s38";"sum_s40";"sum_s42";"sum_s44";"sum_s46"] "q1" THEN
  SUBGOAL_THEN `val(word 0:int64) < 2 EXP 58` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  HINV_FOLD255_TAC CORE_INV_P25519_EXEC 58
    ["sum_s53";"sum_s54";"sum_s55";"sum_s56"] "q2" THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67] < 2 * p_25519 /\
    bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46] =
    bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67] +
      (q1 + q2) * p_25519`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o check (fun th -> concl th = t)))
     [`bignum_of_wordlist [sum_s53; sum_s54; sum_s55; sum_s56] + p_25519 * q1 =
       bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44; sum_s46]`;
      `bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67] + p_25519 * q2 =
       bignum_of_wordlist [sum_s53; sum_s54; sum_s55; sum_s56; word 0]`;
      `bignum_of_wordlist [sum_s64; sum_s65; sum_s66;
                           sum_s67] < 2 EXP 255 + 19 * q2`;
      `2 * val(word 0:int64) + val(sum_s56:int64) DIV 2 EXP 63 = q2`] THEN
    SUBGOAL_THEN `val(sum_s56:int64) DIV 2 EXP 63 < 2` MP_TAC THENL
     [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      MP_TAC(ISPEC `sum_s56:int64` VAL_BOUND_64) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; p_25519] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Final conditional subtraction of p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P25519_EXEC [70;72;74;76] (69--80) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67] MOD p_25519 =
    bignum_of_wordlist
     [if ~carry_s76 then sum_s70 else sum_s64;
      if ~carry_s76 then sum_s72 else sum_s65;
      if ~carry_s76 then sum_s74 else sum_s66;
      if ~carry_s76 then sum_s76 else sum_s67]`
  ASSUME_TAC THENL
   [ABBREV_TAC
    `dd = bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67]` THEN
    SUBGOAL_THEN `dd < 2 EXP 256` ASSUME_TAC THENL
     [EXPAND_TAC "dd" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64))
       [`sum_s64:int64`; `sum_s65:int64`; `sum_s66:int64`; `sum_s67:int64`] THEN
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
    SUBGOAL_THEN `carry_s76 <=> dd < p_25519` (SUBST1_TAC o SYM) THENL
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

  ARM_STEPS_TAC CORE_INV_P25519_EXEC (81--82) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     is_binary "MOD" (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s64; sum_s65; sum_s66; sum_s67] MOD p_25519 =
    bignum_of_wordlist [sum_s38; sum_s40; sum_s42; sum_s44;
                        sum_s46] MOD p_25519`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_EQ] THEN MATCH_ACCEPT_TAC HINV_ADD16P_CONG;;

let HINV_FINAL_RED_P25519 = time prove(hinv_fred_goal, HINV_FRED_TAC);;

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

let hinv_final_goal = list_mk_forall
 ([`n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_p25519,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,0x1aec) (stackpointer,128) /\
  nonoverlapping (word pc,0x1aec) (z,32) /\
  nonoverlapping (z,32) (stackpointer,128)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
            read PC s = word(pc + 0x17e4) /\ invp 9 s)
       (\s. read PC s = word(pc + 0x1aec) /\
            bignum_from_memory(z,4) s =
            (if p_25519 divides n then 0
             else (v0 * inverse_mod p_25519 n) MOD p_25519))
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24;
                   Q25] ,,
        MAYCHANGE [memory :> bytes(z,8 * 4);
                   memory :> bytes(stackpointer,128)])`);;

let HINV_FINAL_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q5:int128`,`read Q5`; `q6:int128`,`read Q6`; `q7:int128`,`read Q7`;
    `q16:int128`,`read Q16`; `q17:int128`,`read Q17`] THEN
  ABBREV_TAC `t = (&1:int,&p_25519:int,&n rem &p_25519:int)` THEN
  REWRITE_TAC[ARITH_RULE `59 * (9 + 1) = 590 /\ 59 * 10 = 590 /\ 59 * 9 = 531 /\
                          9 + 1 = 10 /\ 9 - 9 = 0`] THEN

  (*** The divstep facts and the last matrix ***)

  SUBGOAL_THEN
   `divstep_f 59 (divstep_d 531 t,divstep_f 531 t,divstep_g 531 t) =
    divstep_f 590 t`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_f 531 t rem &2 = &1 /\
    (p_25519 divides n ==> divstep_g 531 t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `f1 = divstep_f 590 t` THEN
  ABBREV_TAC `d0 = divstep_d 531 t` THEN
  ABBREV_TAC `f0 = divstep_f 531 t` THEN
  ABBREV_TAC `g0 = divstep_g 531 t` THEN
  ABBREV_TAC `m00 = divstep_mat 59 (d0,f0,g0)$1$1` THEN
  ABBREV_TAC `m01 = divstep_mat 59 (d0,f0,g0)$1$2` THEN
  ABBREV_TAC `m10 = divstep_mat 59 (d0,f0,g0)$2$1` THEN
  ABBREV_TAC `m11 = divstep_mat 59 (d0,f0,g0)$2$2` THEN
  SUBGOAL_THEN `(m00:int) * f0 + m01 * g0 = &2 pow 59 * f1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`d0:int`; `f0:int`; `g0:int`; `59`] DIVSTEP_MAT) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul; DIMINDEX_2;
             LAMBDA_BETA; ISUM_2] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`59`; `(d0:int,f0:int,g0:int)`] DIVSTEP_MAT_ABS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ival(iword m00:int64) = m00 /\ ival(iword m01:int64) = m01 /\
    ival(iword m10:int64) = m10 /\ ival(iword m11:int64) = m11 /\
    ival(iword(--m00):int64) = --m00 /\ ival(iword(--m01):int64) = --m01`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** Sign of the final f, and negation of the first matrix row ***)

  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_MADD_IWORD]) THEN
  SUBGOAL_THEN `(f0:int) * m00 + g0 * m01 = &2 pow 59 * f1` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (4--8) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_ISHR63]) THEN
  ABBREV_TAC `bsgn <=> bit 63 (iword(&576460752303423488 * f1):int64)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_CNEG_IWORD]) THEN
  ARM_STEPS_TAC CORE_INV_P25519_EXEC (9--12) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_INSERT_ZX]) THEN
  SUBGOAL_THEN
   `ival(iword(if bsgn then --m00 else m00):int64) =
    (if bsgn then --m00 else m00) /\
    ival(iword(if bsgn then --m01 else m01):int64) =
    (if bsgn then --m01 else m01) /\
    abs(if bsgn then --m00 else m00) + abs(if bsgn then --m01 else m01)
    <= &2 pow 59 /\
    (if bsgn then --m00 else m00) * f0 + (if bsgn then --m01 else m01) * g0 =
    &2 pow 59 * (if bsgn then --f1 else f1) /\
    (m01 = &0 ==> (if bsgn then --m01 else m01) = &0)`
  STRIP_ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NEG] THEN
    REWRITE_TAC[INT_NEG_EQ_0] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `n00:int = if bsgn then --m00 else m00` THEN
  ABBREV_TAC `n01:int = if bsgn then --m01 else m01` THEN
  ABBREV_TAC `f2:int = if bsgn then --f1 else f1` THEN

  (*** The final UV update ***)

  MP_TAC(SPECL [`iword n00:int64`; `iword n01:int64`;
                `iword m10:int64`; `iword m11:int64`;
                `q5:int128`; `q6:int128`; `q7:int128`; `q16:int128`;
                `q17:int128`;
                `&10 * &p_25519:int`; `pc:num`] HINV_FINAL_UV_P25519) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s13"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_25519]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ival(iword n00:int64) = n00`;
                              ASSUME `ival(iword n01:int64) = n01`]) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s13:armstate`))))
   [`uu5:int128`,`read Q5`; `uu6:int128`,`read Q6`; `uu7:int128`,`read Q7`;
    `uu16:int128`,`read Q16`; `uu17:int128`,`read Q17`] THEN

  (*** The final reduction ***)

  MP_TAC(SPECL [`z:int64`; `uu5:int128`; `uu6:int128`; `uu7:int128`;
                `uu16:int128`; `uu17:int128`; `pc:num`; `stackpointer:int64`]
               HINV_FINAL_RED_P25519) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&10 * &p_25519 + &p_25519:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
        `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `n00:int`; `n01:int`; `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      INT_ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s14"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The mathematics of the result ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC `r = read (memory :> bytes (z,8 * 4)) s14` THEN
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
    SUBGOAL_THEN `divstep_mat 59 (d0,f0,g0)$1$2 = &0` MP_TAC THENL
     [MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `n01:int = &0` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HINV_UV_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`hinv_val 10 [q5;q6;q7;q16;q17] 0`;
      `hinv_val 10 [q5;q6;q7;q16;q17] 1`; `n00:int`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_P25519];
    ALL_TAC] THEN
  MATCH_MP_TAC HINV_RESULT_FROM_CONG THEN ASM_REWRITE_TAC[PRIME_P25519] THEN
  SUBGOAL_THEN `coprime(p_25519,n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519]; ALL_TAC] THEN
  MP_TAC(SPECL [`&p_25519:int`; `&n rem &p_25519:int`; `256`; `590`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[p_25519] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `gcd(&p_25519,&n rem &p_25519) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    ASM_SIMP_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  SUBGOAL_THEN `f2:int = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ival(iword(&576460752303423488 * f1):int64) = &576460752303423488 * f1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
      UNDISCH_TAC `abs(f1:int) = &1` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `iword(&576460752303423488 * f1):int64` MSB_IVAL) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `f2:int`)) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `abs(f1:int) = &1` THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&p_25519:int`; `&v0:int`; `&n:int`; `f0:int`;
                `g0:int`; `f2:int`;
                `hinv_val 10 [q5;q6;q7;q16;q17] 0`;
                `hinv_val 10 [q5;q6;q7;q16;q17] 1`;
                `uu:int`; `n00:int`; `n01:int`; `mu:int`] HINV_UV_CONG) THEN
  ASM_REWRITE_TAC[HINV_COPRIME2_P25519; INT_MUL_RID] THEN DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`uu:int`; `&p_25519:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&v0 == &n * uu:int) (mod &p_25519)` THEN
  SPEC_TAC(`uu rem &p_25519`,`w:int`) THEN SPEC_TAC(`&p_25519:int`,`q:int`) THEN
  CONV_TAC INTEGER_RULE;;

let HINV_FINAL_P25519 = time prove(hinv_final_goal, HINV_FINAL_TAC);;

(* The core of bignum_inv_p25519: init, 9 loop iterations, final phase. *)

let HINV_INIT_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_INIT_P25519);;

let HINV_LOOP_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_LOOP_P25519);;

let HINV_FINAL_P25519_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_FINAL_P25519);;

let hinv_core_iv =
  let iv = subst [`1`,`v0:num`] hinv_inv_p25519 in
  let gvs,bod = strip_abs iv in
  list_mk_abs(gvs,mk_conj(bod,`read ZF s <=> i = 9`));;

let hinv_core_goal = `!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,0x1aec); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x1aec) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read PC s = word (pc + 0x1aec) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,128)])`;;

let CORE_INV_P25519_CORRECT = time prove
 (hinv_core_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `9` `pc + 0xac8` `pc + 0x17e0` hinv_core_iv THEN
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
     [ASM_REWRITE_TAC[COPRIME_1] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN
      ARM_BIGSTEP_TAC CORE_INV_P25519_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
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
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,0x1b08); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x1b08) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,4) s = n)
             (\s. read PC s = word (pc + 0x1af8) /\
                  bignum_from_memory(z,4) s =
                  (if p_25519 divides n then 0 else inverse_mod p_25519 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,128)])`,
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
        ALL (nonoverlapping (word_sub stackpointer (word 160),160))
            [word pc,0x1b08; z,8 * 4; x,8 * 4] /\
        nonoverlapping (word pc,0x1b08) (z,8 * 4)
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
                    memory :> bytes(word_sub stackpointer (word 160),160)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P25519_EXEC BIGNUM_INV_P25519_CORRECT
   `[X19;X20;X21;X22]` 160);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The core is split at the loop as in the correctness proof: the            *)
(* initialization and the first batch of divsteps up to the loop head        *)
(* pc + 0xac8, then 9 iterations of the loop body, which ends with the bne   *)
(* (whose fall-through is pc + 0x17e4), then the final phase. All the code   *)
(* is simulated directly. The invariant knows only SP, X20 (the result       *)
(* pointer) and X21 (the loop counter), so the values of the other           *)
(* registers, which depend on the input, are dropped by the simulator as     *)
(* soon as they are computed; only the addresses of the memory accesses and  *)
(* the branches are tracked, and they depend only on x, z, pc, stackpointer  *)
(* and the loop counter.                                                     *)

let CORE_INV_P25519_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,128))
              [(word pc,0x1aec); (z,8 * 4); (x,8 * 4)] /\
          nonoverlapping (word pc,0x1aec) (z,8 * 4)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (12,16) bignum_inv_p25519_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0x1aec) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,32; z,32; stackpointer,128]
                          [z,32; stackpointer,128]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17;
                           X19; X20; X21; X22] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q31] ,,
                MAYCHANGE [memory :> bytes(z,8 * 4);
                           memory :> bytes(stackpointer,128)])`,

  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z pc stackpointer)
        (APPEND
          (ENUMERATEL 9 (f_ev_loop x z pc stackpointer))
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

  ENSURES_EVENTS_WHILE_UP2_TAC `9` `pc + 0xac8` `pc + 0x17e4`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(9 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initialization and the first batch of divsteps ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P25519_EXEC (1--690) THEN
    REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body. Before the bne, the counter and the zero flag set
         by the subs are put in terms of i, so that the next PC and the
         event of the branch are functions of i only ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--838) THEN
    SUBGOAL_THEN
     `word_sub (word (9 - i)) (word 1):int64 = word(9 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `9 - (i + 1) = (9 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 9 ==> 1 <= 9 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word(9 - (i + 1)):int64) = 9 - (i + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 9` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ARITH_RULE `9 - (i + 1) = 0 <=> ~(i + 1 < 9)`]) THEN
    ARM_STEPS_TAC CORE_INV_P25519_EXEC [839] THEN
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
    ARM_STEPS_TAC CORE_INV_P25519_EXEC (1--194) THEN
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
        ALL (nonoverlapping (stackpointer,128))
            [(word pc,0x1b08); (z,8 * 4); (x,8 * 4)] /\
        nonoverlapping (word pc,0x1b08) (z,8 * 4)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p25519_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0x1af8) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,32; z,32; stackpointer,128]
                                            [z,32; stackpointer,128]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 4);
                      memory :> bytes(stackpointer,128)])`,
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
           ALL (nonoverlapping (word_sub stackpointer (word 160),160))
           [word pc,0x1b08; z,8 * 4; x,8 * 4] /\
           nonoverlapping (word pc,0x1b08) (z,8 * 4)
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
                         f_events x z pc (word_sub stackpointer (word 160))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,32; z,32;
                          word_sub stackpointer (word 160),160]
                         [z,32;
                          word_sub stackpointer (word 160),160]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 4);
                 memory :> bytes (word_sub stackpointer (word 160),160)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P25519_EXEC BIGNUM_INV_P25519_SAFE
   `[X19;X20;X21;X22]` 160 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Restore the early rewrite rules saved by hinv_early_rewrites_begin().    *)

hinv_early_rewrites_end();;
