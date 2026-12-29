(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Montgomery inverse modulo p_384, the field characteristic for NIST P-384. *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/hybrid_inverse.ml";;

(* The proofs below need 128-bit memory reads whole: see the comment on    *)
(* hinv_early_rewrites_begin in arm/proofs/utils/hybrid_inverse.ml.        *)

hinv_early_rewrites_begin();;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/p384/bignum_montinv_p384.o";;
 ****)

let bignum_montinv_p384_mc = define_assert_from_elf "bignum_montinv_p384_mc" "arm/p384/bignum_montinv_p384.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf63f7;       (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10403ff;       (* arm_SUB SP SP (rvalue (word 256)) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xb2407feb;       (* arm_MOV X11 (rvalue (word 4294967295)) *)
  0xeb0b004b;       (* arm_SUBS X11 X2 X11 *)
  0xb2607fec;       (* arm_MOV X12 (rvalue (word 18446744069414584320)) *)
  0xfa0c006c;       (* arm_SBCS X12 X3 X12 *)
  0x9280002d;       (* arm_MOVN X13 (word 1) 0 *)
  0xfa0d008d;       (* arm_SBCS X13 X4 X13 *)
  0x9280000e;       (* arm_MOVN X14 (word 0) 0 *)
  0xfa0e00ae;       (* arm_SBCS X14 X5 X14 *)
  0x9280000f;       (* arm_MOVN X15 (word 0) 0 *)
  0xfa0f00cf;       (* arm_SBCS X15 X6 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000f0;       (* arm_SBCS X16 X7 X16 *)
  0x9a822162;       (* arm_CSEL X2 X11 X2 Condition_CS *)
  0x9a832183;       (* arm_CSEL X3 X12 X3 Condition_CS *)
  0x9a8421a4;       (* arm_CSEL X4 X13 X4 Condition_CS *)
  0x9a8521c5;       (* arm_CSEL X5 X14 X5 Condition_CS *)
  0x9a8621e6;       (* arm_CSEL X6 X15 X6 Condition_CS *)
  0x9a872207;       (* arm_CSEL X7 X16 X7 Condition_CS *)
  0xb2407fe0;       (* arm_MOV X0 (rvalue (word 4294967295)) *)
  0xa9000be0;       (* arm_STP X0 X2 SP (Immediate_Offset (iword (&0))) *)
  0xb2607fe0;       (* arm_MOV X0 (rvalue (word 18446744069414584320)) *)
  0xa9010fe0;       (* arm_STP X0 X3 SP (Immediate_Offset (iword (&16))) *)
  0xb24077ed;       (* arm_MOV X13 (rvalue (word 1073741823)) *)
  0xd3407440;       (* arm_UBFM X0 X2 0 29 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90013e0;       (* arm_STR X0 SP (Immediate_Offset (word 32)) *)
  0xd280006c;       (* arm_MOV X12 (rvalue (word 3)) *)
  0xd35eec40;       (* arm_UBFM X0 X2 30 59 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90017e0;       (* arm_STR X0 SP (Immediate_Offset (word 40)) *)
  0x93c2f060;       (* arm_EXTR X0 X3 X2 60 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xd3607c00;       (* arm_LSL X0 X0 32 *)
  0xf9001be0;       (* arm_STR X0 SP (Immediate_Offset (word 48)) *)
  0xb27a5fec;       (* arm_MOV X12 (rvalue (word 1073741760)) *)
  0xd35adc60;       (* arm_UBFM X0 X3 26 55 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf9001fe0;       (* arm_STR X0 SP (Immediate_Offset (word 56)) *)
  0xd29fdfec;       (* arm_MOV X12 (rvalue (word 65279)) *)
  0xf2a7ffec;       (* arm_MOVK X12 (word 16383) 16 *)
  0x93c3e080;       (* arm_EXTR X0 X4 X3 56 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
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
  0x93c5c0c0;       (* arm_EXTR X0 X6 X5 48 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90033e0;       (* arm_STR X0 SP (Immediate_Offset (word 96)) *)
  0xd34eacc0;       (* arm_UBFM X0 X6 14 43 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf90037e0;       (* arm_STR X0 SP (Immediate_Offset (word 104)) *)
  0x93c6b0e0;       (* arm_EXTR X0 X7 X6 44 *)
  0x92407400;       (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9003be0;       (* arm_STR X0 SP (Immediate_Offset (word 112)) *)
  0xd34a9ce0;       (* arm_UBFM X0 X7 10 39 *)
  0xaa0081a0;       (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  0xf9003fe0;       (* arm_STR X0 SP (Immediate_Offset (word 120)) *)
  0xb2405fec;       (* arm_MOV X12 (rvalue (word 16777215)) *)
  0xd368fce0;       (* arm_LSR X0 X7 40 *)
  0xaa008180;       (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  0xf90043e0;       (* arm_STR X0 SP (Immediate_Offset (word 128)) *)
  0xf90047ff;       (* arm_STR XZR SP (Immediate_Offset (word 136)) *)
  0x910083e0;       (* arm_ADD X0 SP (rvalue (word 32)) *)
  0xad400400;       (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  0xad410c02;       (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  0xad421404;       (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  0x3dc01806;       (* arm_LDR Q6 X0 (Immediate_Offset (word 96)) *)
  0xd2c00020;       (* arm_MOVZ X0 (word 1) 32 *)
  0x9e670007;       (* arm_FMOV_ItoF Q7 X0 0 *)
  0xb25d6be0;       (* arm_MOV X0 (rvalue (word 4611685984067649536)) *)
  0x4e181c07;       (* arm_INS_GEN Q7 X0 64 64 *)
  0xd2c001e0;       (* arm_MOVZ X0 (word 15) 32 *)
  0x9e670010;       (* arm_FMOV_ItoF Q16 X0 0 *)
  0xd2c01000;       (* arm_MOVZ X0 (word 128) 32 *)
  0x4e181c10;       (* arm_INS_GEN Q16 X0 64 64 *)
  0xaa1f03e0;       (* arm_MOV X0 XZR *)
  0x9e670011;       (* arm_FMOV_ItoF Q17 X0 0 *)
  0xb2554be0;       (* arm_MOV X0 (rvalue (word 4611677222334365696)) *)
  0x4e181c11;       (* arm_INS_GEN Q17 X0 64 64 *)
  0xd2c1ffe0;       (* arm_MOVZ X0 (word 4095) 32 *)
  0x9e670012;       (* arm_FMOV_ItoF Q18 X0 0 *)
  0xd2d00000;       (* arm_MOVZ X0 (word 32768) 32 *)
  0x4e181c12;       (* arm_INS_GEN Q18 X0 64 64 *)
  0xd2e00020;       (* arm_MOVZ X0 (word 1) 48 *)
  0x9e670013;       (* arm_FMOV_ItoF Q19 X0 0 *)
  0x6f00e414;       (* arm_MOVI Q20 (word 0) *)
  0x6f00e415;       (* arm_MOVI Q21 (word 0) *)
  0xd2800020;       (* arm_MOV X0 (rvalue (word 1)) *)
  0xf2c00080;       (* arm_MOVK X0 (word 4) 32 *)
  0x9e67001f;       (* arm_FMOV_ItoF Q31 X0 0 *)
  0xd2800021;       (* arm_MOV X1 (rvalue (word 1)) *)
  0xaa0203e3;       (* arm_MOV X3 X2 *)
  0xb2407fe2;       (* arm_MOV X2 (rvalue (word 4294967295)) *)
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
  0xd28001d5;       (* arm_MOV X21 (rvalue (word 14)) *)
  0x9e670156;       (* arm_FMOV_ItoF Q22 X10 0 *)
  0x4e181d96;       (* arm_INS_GEN Q22 X12 64 64 *)
  0x9e670177;       (* arm_FMOV_ItoF Q23 X11 0 *)
  0x4e181db7;       (* arm_INS_GEN Q23 X13 64 64 *)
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
  0x4e971ad8;       (* arm_UZP1 Q24 Q22 Q23 32 *)
  0x4f215718;       (* arm_SHL_VEC Q24 Q24 1 32 128 *)
  0x4f225718;       (* arm_SHL_VEC Q24 Q24 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f3e0718;       (* arm_USHR_VEC Q24 Q24 2 32 128 *)
  0x4f6306d6;       (* arm_SSHR_VEC Q22 Q22 29 64 128 *)
  0x4f6306f7;       (* arm_SSHR_VEC Q23 Q23 29 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e971ad6;       (* arm_UZP1 Q22 Q22 Q23 32 *)
  0x0f80a317;       (* arm_SMULL_VEC Q23 Q24 (Q0 :> LANE_S 0) 32 *)
  0x4fa02317;       (* arm_SMLAL2_VEC Q23 Q24 (Q0 :> LANE_S 1) 32 *)
  0x0f80ab19;       (* arm_SMULL_VEC Q25 Q24 (Q0 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa02b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q0 :> LANE_S 3) 32 *)
  0x0f8022d9;       (* arm_SMLAL_VEC Q25 Q22 (Q0 :> LANE_S 0) 32 *)
  0x4fa022d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q0 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x0f81a317;       (* arm_SMULL_VEC Q23 Q24 (Q1 :> LANE_S 0) 32 *)
  0x4fa12317;       (* arm_SMLAL2_VEC Q23 Q24 (Q1 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f802ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q0 :> LANE_S 2) 32 *)
  0x4fa02ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q0 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f81ab19;       (* arm_SMULL_VEC Q25 Q24 (Q1 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q1 :> LANE_S 3) 32 *)
  0x0f8122d9;       (* arm_SMLAL_VEC Q25 Q22 (Q1 :> LANE_S 0) 32 *)
  0x4fa122d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q1 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991ae0;       (* arm_UZP1 Q0 Q23 Q25 32 *)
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
  0x0f82a317;       (* arm_SMULL_VEC Q23 Q24 (Q2 :> LANE_S 0) 32 *)
  0x4fa22317;       (* arm_SMLAL2_VEC Q23 Q24 (Q2 :> LANE_S 1) 32 *)
  0x0f812ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q1 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa12ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q1 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f82ab19;       (* arm_SMULL_VEC Q25 Q24 (Q2 :> LANE_S 2) 32 *)
  0x4fa22b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q2 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f8222d9;       (* arm_SMLAL_VEC Q25 Q22 (Q2 :> LANE_S 0) 32 *)
  0x4fa222d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q2 :> LANE_S 1) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e991ae1;       (* arm_UZP1 Q1 Q23 Q25 32 *)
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
  0x0f83a31a;       (* arm_SMULL_VEC Q26 Q24 (Q3 :> LANE_S 0) 32 *)
  0x4fa3231a;       (* arm_SMLAL2_VEC Q26 Q24 (Q3 :> LANE_S 1) 32 *)
  0x0f822ada;       (* arm_SMLAL_VEC Q26 Q22 (Q2 :> LANE_S 2) 32 *)
  0x4fa22ada;       (* arm_SMLAL2_VEC Q26 Q22 (Q2 :> LANE_S 3) 32 *)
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
  0x4f6256f7;       (* arm_SHL_VEC Q23 Q23 34 64 128 *)
  0x6f5a06f7;       (* arm_USHR_VEC Q23 Q23 38 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f5a5737;       (* arm_SLI_VEC Q23 Q25 26 128 64 *)
  0x6f785757;       (* arm_SLI_VEC Q23 Q26 56 128 64 *)
  0x3d8007f7;       (* arm_STR Q23 SP (Immediate_Offset (word 16)) *)
  0x0f83ab17;       (* arm_SMULL_VEC Q23 Q24 (Q3 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa32b17;       (* arm_SMLAL2_VEC Q23 Q24 (Q3 :> LANE_S 3) 32 *)
  0x0f8322d7;       (* arm_SMLAL_VEC Q23 Q22 (Q3 :> LANE_S 0) 32 *)
  0x4fa322d7;       (* arm_SMLAL2_VEC Q23 Q22 (Q3 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621757;       (* arm_SSRA_VEC Q23 Q26 30 64 128 *)
  0x4e971b42;       (* arm_UZP1 Q2 Q26 Q23 32 *)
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
  0x0f84a319;       (* arm_SMULL_VEC Q25 Q24 (Q4 :> LANE_S 0) 32 *)
  0x4fa42319;       (* arm_SMLAL2_VEC Q25 Q24 (Q4 :> LANE_S 1) 32 *)
  0x0f832ad9;       (* arm_SMLAL_VEC Q25 Q22 (Q3 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa32ad9;       (* arm_SMLAL2_VEC Q25 Q22 (Q3 :> LANE_S 3) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x0f84ab17;       (* arm_SMULL_VEC Q23 Q24 (Q4 :> LANE_S 2) 32 *)
  0x4fa42b17;       (* arm_SMLAL2_VEC Q23 Q24 (Q4 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f8422d7;       (* arm_SMLAL_VEC Q23 Q22 (Q4 :> LANE_S 0) 32 *)
  0x4fa422d7;       (* arm_SMLAL2_VEC Q23 Q22 (Q4 :> LANE_S 1) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e971b23;       (* arm_UZP1 Q3 Q25 Q23 32 *)
  0x4f225463;       (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  0x6f3e0463;       (* arm_USHR_VEC Q3 Q3 2 32 128 *)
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
  0x0f85a319;       (* arm_SMULL_VEC Q25 Q24 (Q5 :> LANE_S 0) 32 *)
  0x4fa52319;       (* arm_SMLAL2_VEC Q25 Q24 (Q5 :> LANE_S 1) 32 *)
  0x0f842ad9;       (* arm_SMLAL_VEC Q25 Q22 (Q4 :> LANE_S 2) 32 *)
  0x4fa42ad9;       (* arm_SMLAL2_VEC Q25 Q22 (Q4 :> LANE_S 3) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x0f85ab17;       (* arm_SMULL_VEC Q23 Q24 (Q5 :> LANE_S 2) 32 *)
  0x4fa52b17;       (* arm_SMLAL2_VEC Q23 Q24 (Q5 :> LANE_S 3) 32 *)
  0x0f8522d7;       (* arm_SMLAL_VEC Q23 Q22 (Q5 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa522d7;       (* arm_SMLAL2_VEC Q23 Q22 (Q5 :> LANE_S 1) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x4e971b24;       (* arm_UZP1 Q4 Q25 Q23 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225484;       (* arm_SHL_VEC Q4 Q4 2 32 128 *)
  0x6f3e0484;       (* arm_USHR_VEC Q4 Q4 2 32 128 *)
  0x0f86a319;       (* arm_SMULL_VEC Q25 Q24 (Q6 :> LANE_S 0) 32 *)
  0x4fa62319;       (* arm_SMLAL2_VEC Q25 Q24 (Q6 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f852ad9;       (* arm_SMLAL_VEC Q25 Q22 (Q5 :> LANE_S 2) 32 *)
  0x4fa52ad9;       (* arm_SMLAL2_VEC Q25 Q22 (Q5 :> LANE_S 3) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f86ab17;       (* arm_SMULL_VEC Q23 Q24 (Q6 :> LANE_S 2) 32 *)
  0x4fa62b17;       (* arm_SMLAL2_VEC Q23 Q24 (Q6 :> LANE_S 3) 32 *)
  0x0f8622d7;       (* arm_SMLAL_VEC Q23 Q22 (Q6 :> LANE_S 0) 32 *)
  0x4fa622d7;       (* arm_SMLAL2_VEC Q23 Q22 (Q6 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x4e971b25;       (* arm_UZP1 Q5 Q25 Q23 32 *)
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
  0x0f86aad9;       (* arm_SMULL_VEC Q25 Q22 (Q6 :> LANE_S 2) 32 *)
  0x4fa62ad9;       (* arm_SMLAL2_VEC Q25 Q22 (Q6 :> LANE_S 3) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f620737;       (* arm_SSHR_VEC Q23 Q25 30 64 128 *)
  0x4f5e56fa;       (* arm_SHL_VEC Q26 Q23 30 64 128 *)
  0x6efa8739;       (* arm_SUB_VEC Q25 Q25 Q26 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4e971b26;       (* arm_UZP1 Q6 Q25 Q23 32 *)
  0x0f87a317;       (* arm_SMULL_VEC Q23 Q24 (Q7 :> LANE_S 0) 32 *)
  0x4fa72317;       (* arm_SMLAL2_VEC Q23 Q24 (Q7 :> LANE_S 1) 32 *)
  0x0f87ab19;       (* arm_SMULL_VEC Q25 Q24 (Q7 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fa72b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q7 :> LANE_S 3) 32 *)
  0x0f8722d9;       (* arm_SMLAL_VEC Q25 Q22 (Q7 :> LANE_S 0) 32 *)
  0x4fa722d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q7 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6256fa;       (* arm_SHL_VEC Q26 Q23 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0x4f6206fb;       (* arm_SSHR_VEC Q27 Q23 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4efb873b;       (* arm_ADD_VEC Q27 Q25 Q27 64 128 *)
  0x4f62577b;       (* arm_SHL_VEC Q27 Q27 34 64 128 *)
  0x6f5e077b;       (* arm_USHR_VEC Q27 Q27 34 64 128 *)
  0x0ea12b5a;       (* arm_XTN Q26 Q26 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0ea12b7b;       (* arm_XTN Q27 Q27 32 *)
  0x2f9fa35c;       (* arm_UMULL_VEC Q28 Q26 (Q31 :> LANE_S 0) 32 *)
  0x4f62579d;       (* arm_SHL_VEC Q29 Q28 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f5e07bd;       (* arm_USHR_VEC Q29 Q29 34 64 128 *)
  0x2fbfa35a;       (* arm_UMULL_VEC Q26 Q26 (Q31 :> LANE_S 1) 32 *)
  0x6f62179a;       (* arm_USRA_VEC Q26 Q28 30 64 128 *)
  0x2f9fa37b;       (* arm_UMULL_VEC Q27 Q27 (Q31 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4efb875a;       (* arm_ADD_VEC Q26 Q26 Q27 64 128 *)
  0x4f62575a;       (* arm_SHL_VEC Q26 Q26 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6efd86f7;       (* arm_SUB_VEC Q23 Q23 Q29 64 128 *)
  0x4f4257bb;       (* arm_SHL_VEC Q27 Q29 2 64 128 *)
  0x4efb8739;       (* arm_ADD_VEC Q25 Q25 Q27 64 128 *)
  0x6efa8739;       (* arm_SUB_VEC Q25 Q25 Q26 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x0f90a317;       (* arm_SMULL_VEC Q23 Q24 (Q16 :> LANE_S 0) 32 *)
  0x4fb02317;       (* arm_SMLAL2_VEC Q23 Q24 (Q16 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f872ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q7 :> LANE_S 2) 32 *)
  0x4fa72ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q7 :> LANE_S 3) 32 *)
  0x4f42575b;       (* arm_SHL_VEC Q27 Q26 2 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4efb86f7;       (* arm_ADD_VEC Q23 Q23 Q27 64 128 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f90ab19;       (* arm_SMULL_VEC Q25 Q24 (Q16 :> LANE_S 2) 32 *)
  0x4fb02b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q16 :> LANE_S 3) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f9022d9;       (* arm_SMLAL_VEC Q25 Q22 (Q16 :> LANE_S 0) 32 *)
  0x4fb022d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q16 :> LANE_S 1) 32 *)
  0x4f4657bb;       (* arm_SHL_VEC Q27 Q29 6 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6efb8739;       (* arm_SUB_VEC Q25 Q25 Q27 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991ae7;       (* arm_UZP1 Q7 Q23 Q25 32 *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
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
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0x0f91a317;       (* arm_SMULL_VEC Q23 Q24 (Q17 :> LANE_S 0) 32 *)
  0x4fb12317;       (* arm_SMLAL2_VEC Q23 Q24 (Q17 :> LANE_S 1) 32 *)
  0x0f902ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q16 :> LANE_S 2) 32 *)
  0x4fb02ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q16 :> LANE_S 3) 32 *)
  0x4f4857bb;       (* arm_SHL_VEC Q27 Q29 8 64 128 *)
  0x6efb86f7;       (* arm_SUB_VEC Q23 Q23 Q27 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f46575b;       (* arm_SHL_VEC Q27 Q26 6 64 128 *)
  0x6efb86f7;       (* arm_SUB_VEC Q23 Q23 Q27 64 128 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f91ab19;       (* arm_SMULL_VEC Q25 Q24 (Q17 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb12b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q17 :> LANE_S 3) 32 *)
  0x0f9122d9;       (* arm_SMLAL_VEC Q25 Q22 (Q17 :> LANE_S 0) 32 *)
  0x4fb122d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q17 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f48575b;       (* arm_SHL_VEC Q27 Q26 8 64 128 *)
  0x6efb8739;       (* arm_SUB_VEC Q25 Q25 Q27 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af0;       (* arm_UZP1 Q16 Q23 Q25 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f92a317;       (* arm_SMULL_VEC Q23 Q24 (Q18 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb22317;       (* arm_SMLAL2_VEC Q23 Q24 (Q18 :> LANE_S 1) 32 *)
  0x0f912ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q17 :> LANE_S 2) 32 *)
  0x4fb12ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q17 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f92ab19;       (* arm_SMULL_VEC Q25 Q24 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q18 :> LANE_S 3) 32 *)
  0x0f9222d9;       (* arm_SMLAL_VEC Q25 Q22 (Q18 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb222d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q18 :> LANE_S 1) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af1;       (* arm_UZP1 Q17 Q23 Q25 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0x0f93a317;       (* arm_SMULL_VEC Q23 Q24 (Q19 :> LANE_S 0) 32 *)
  0x4fb32317;       (* arm_SMLAL2_VEC Q23 Q24 (Q19 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f922ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q18 :> LANE_S 2) 32 *)
  0x4fb22ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q18 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f93ab19;       (* arm_SMULL_VEC Q25 Q24 (Q19 :> LANE_S 2) 32 *)
  0x4fb32b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q19 :> LANE_S 3) 32 *)
  0x0f9322d9;       (* arm_SMLAL_VEC Q25 Q22 (Q19 :> LANE_S 0) 32 *)
  0x4fb322d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q19 :> LANE_S 1) 32 *)
  0x9b087d82;       (* arm_MUL X2 X12 X8 *)
  0x9b097d83;       (* arm_MUL X3 X12 X9 *)
  0x9b087dc6;       (* arm_MUL X6 X14 X8 *)
  0x9b097dc7;       (* arm_MUL X7 X14 X9 *)
  0x9b0a09a8;       (* arm_MADD X8 X13 X10 X2 *)
  0x9b0b0da9;       (* arm_MADD X9 X13 X11 X3 *)
  0x9b0a19f0;       (* arm_MADD X16 X15 X10 X6 *)
  0x9b0b1df1;       (* arm_MADD X17 X15 X11 X7 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af2;       (* arm_UZP1 Q18 Q23 Q25 32 *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f94a317;       (* arm_SMULL_VEC Q23 Q24 (Q20 :> LANE_S 0) 32 *)
  0x4fb42317;       (* arm_SMLAL2_VEC Q23 Q24 (Q20 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x0f932ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q19 :> LANE_S 2) 32 *)
  0x4fb32ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q19 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f94ab19;       (* arm_SMULL_VEC Q25 Q24 (Q20 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb42b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q20 :> LANE_S 3) 32 *)
  0x0f9422d9;       (* arm_SMLAL_VEC Q25 Q22 (Q20 :> LANE_S 0) 32 *)
  0x4fb422d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q20 :> LANE_S 1) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af3;       (* arm_UZP1 Q19 Q23 Q25 32 *)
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
  0x0f95a317;       (* arm_SMULL_VEC Q23 Q24 (Q21 :> LANE_S 0) 32 *)
  0x4fb52317;       (* arm_SMLAL2_VEC Q23 Q24 (Q21 :> LANE_S 1) 32 *)
  0x0f942ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q20 :> LANE_S 2) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb42ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q20 :> LANE_S 3) 32 *)
  0x4f5857bb;       (* arm_SHL_VEC Q27 Q29 24 64 128 *)
  0x4efb86f7;       (* arm_ADD_VEC Q23 Q23 Q27 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f95ab19;       (* arm_SMULL_VEC Q25 Q24 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q21 :> LANE_S 3) 32 *)
  0x0f9522d9;       (* arm_SMLAL_VEC Q25 Q22 (Q21 :> LANE_S 0) 32 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4fb522d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q21 :> LANE_S 1) 32 *)
  0x4f585758;       (* arm_SHL_VEC Q24 Q26 24 64 128 *)
  0x4ef88739;       (* arm_ADD_VEC Q25 Q25 Q24 64 128 *)
  0xf24000bf;       (* arm_TST X5 (rvalue (word 1)) *)
  0xca81fc86;       (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  0x9341fca0;       (* arm_ASR X0 X5 1 *)
  0x9a9f10c6;       (* arm_CSEL X6 X6 XZR Condition_NE *)
  0x91000427;       (* arm_ADD X7 X1 (rvalue (word 1)) *)
  0xfa5f102a;       (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  0xcb060005;       (* arm_SUB X5 X0 X6 *)
  0xda81b4e1;       (* arm_CSNEG X1 X7 X1 Condition_LT *)
  0x9a80b084;       (* arm_CSEL X4 X4 X0 Condition_LT *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af4;       (* arm_UZP1 Q20 Q23 Q25 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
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
  0x0f95aad7;       (* arm_SMULL_VEC Q23 Q22 (Q21 :> LANE_S 2) 32 *)
  0x4fb52ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q21 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x4f6206f6;       (* arm_SSHR_VEC Q22 Q23 30 64 128 *)
  0x4f5e56d8;       (* arm_SHL_VEC Q24 Q22 30 64 128 *)
  0x6ef886f7;       (* arm_SUB_VEC Q23 Q23 Q24 64 128 *)
  0x4e961af5;       (* arm_UZP1 Q21 Q23 Q22 32 *)
  0xaa0103f6;       (* arm_MOV X22 X1 *)
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ff8fc1;       (* arm_BNE (word 2093560) *)
  0xa9401fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&0))) *)
  0x9b0a7cc0;       (* arm_MUL X0 X6 X10 *)
  0x9b0b00e1;       (* arm_MADD X1 X7 X11 X0 *)
  0x937ffc20;       (* arm_ASR X0 X1 63 *)
  0xca00014a;       (* arm_EOR X10 X10 X0 *)
  0xcb00014a;       (* arm_SUB X10 X10 X0 *)
  0xca00016b;       (* arm_EOR X11 X11 X0 *)
  0xcb00016b;       (* arm_SUB X11 X11 X0 *)
  0x9e670156;       (* arm_FMOV_ItoF Q22 X10 0 *)
  0x4e181d96;       (* arm_INS_GEN Q22 X12 64 64 *)
  0x9e670177;       (* arm_FMOV_ItoF Q23 X11 0 *)
  0x4e181db7;       (* arm_INS_GEN Q23 X13 64 64 *)
  0x4e971ad8;       (* arm_UZP1 Q24 Q22 Q23 32 *)
  0x4f215718;       (* arm_SHL_VEC Q24 Q24 1 32 128 *)
  0x4f225718;       (* arm_SHL_VEC Q24 Q24 2 32 128 *)
  0x6f3e0718;       (* arm_USHR_VEC Q24 Q24 2 32 128 *)
  0x4f6306d6;       (* arm_SSHR_VEC Q22 Q22 29 64 128 *)
  0x4f6306f7;       (* arm_SSHR_VEC Q23 Q23 29 64 128 *)
  0x4e971ad6;       (* arm_UZP1 Q22 Q22 Q23 32 *)
  0x0f87a317;       (* arm_SMULL_VEC Q23 Q24 (Q7 :> LANE_S 0) 32 *)
  0x4fa72317;       (* arm_SMLAL2_VEC Q23 Q24 (Q7 :> LANE_S 1) 32 *)
  0x0f87ab19;       (* arm_SMULL_VEC Q25 Q24 (Q7 :> LANE_S 2) 32 *)
  0x4fa72b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q7 :> LANE_S 3) 32 *)
  0x0f8722d9;       (* arm_SMLAL_VEC Q25 Q22 (Q7 :> LANE_S 0) 32 *)
  0x4fa722d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q7 :> LANE_S 1) 32 *)
  0x4f6256fa;       (* arm_SHL_VEC Q26 Q23 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0x4f6206fb;       (* arm_SSHR_VEC Q27 Q23 30 64 128 *)
  0x4efb873b;       (* arm_ADD_VEC Q27 Q25 Q27 64 128 *)
  0x4f62577b;       (* arm_SHL_VEC Q27 Q27 34 64 128 *)
  0x6f5e077b;       (* arm_USHR_VEC Q27 Q27 34 64 128 *)
  0x0ea12b5a;       (* arm_XTN Q26 Q26 32 *)
  0x0ea12b7b;       (* arm_XTN Q27 Q27 32 *)
  0x2f9fa35c;       (* arm_UMULL_VEC Q28 Q26 (Q31 :> LANE_S 0) 32 *)
  0x4f62579d;       (* arm_SHL_VEC Q29 Q28 34 64 128 *)
  0x6f5e07bd;       (* arm_USHR_VEC Q29 Q29 34 64 128 *)
  0x2fbfa35a;       (* arm_UMULL_VEC Q26 Q26 (Q31 :> LANE_S 1) 32 *)
  0x6f62179a;       (* arm_USRA_VEC Q26 Q28 30 64 128 *)
  0x2f9fa37b;       (* arm_UMULL_VEC Q27 Q27 (Q31 :> LANE_S 0) 32 *)
  0x4efb875a;       (* arm_ADD_VEC Q26 Q26 Q27 64 128 *)
  0x4f62575a;       (* arm_SHL_VEC Q26 Q26 34 64 128 *)
  0x6f5e075a;       (* arm_USHR_VEC Q26 Q26 34 64 128 *)
  0x6efd86f7;       (* arm_SUB_VEC Q23 Q23 Q29 64 128 *)
  0x4f4257bb;       (* arm_SHL_VEC Q27 Q29 2 64 128 *)
  0x4efb8739;       (* arm_ADD_VEC Q25 Q25 Q27 64 128 *)
  0x6efa8739;       (* arm_SUB_VEC Q25 Q25 Q26 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x0f90a317;       (* arm_SMULL_VEC Q23 Q24 (Q16 :> LANE_S 0) 32 *)
  0x4fb02317;       (* arm_SMLAL2_VEC Q23 Q24 (Q16 :> LANE_S 1) 32 *)
  0x0f872ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q7 :> LANE_S 2) 32 *)
  0x4fa72ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q7 :> LANE_S 3) 32 *)
  0x4f42575b;       (* arm_SHL_VEC Q27 Q26 2 64 128 *)
  0x4efb86f7;       (* arm_ADD_VEC Q23 Q23 Q27 64 128 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f90ab19;       (* arm_SMULL_VEC Q25 Q24 (Q16 :> LANE_S 2) 32 *)
  0x4fb02b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q16 :> LANE_S 3) 32 *)
  0x0f9022d9;       (* arm_SMLAL_VEC Q25 Q22 (Q16 :> LANE_S 0) 32 *)
  0x4fb022d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q16 :> LANE_S 1) 32 *)
  0x4f4657bb;       (* arm_SHL_VEC Q27 Q29 6 64 128 *)
  0x6efb8739;       (* arm_SUB_VEC Q25 Q25 Q27 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991ae7;       (* arm_UZP1 Q7 Q23 Q25 32 *)
  0x4f2254e7;       (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  0x6f3e04e7;       (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  0x0f91a317;       (* arm_SMULL_VEC Q23 Q24 (Q17 :> LANE_S 0) 32 *)
  0x4fb12317;       (* arm_SMLAL2_VEC Q23 Q24 (Q17 :> LANE_S 1) 32 *)
  0x0f902ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q16 :> LANE_S 2) 32 *)
  0x4fb02ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q16 :> LANE_S 3) 32 *)
  0x4f4857bb;       (* arm_SHL_VEC Q27 Q29 8 64 128 *)
  0x6efb86f7;       (* arm_SUB_VEC Q23 Q23 Q27 64 128 *)
  0x4f46575b;       (* arm_SHL_VEC Q27 Q26 6 64 128 *)
  0x6efb86f7;       (* arm_SUB_VEC Q23 Q23 Q27 64 128 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f91ab19;       (* arm_SMULL_VEC Q25 Q24 (Q17 :> LANE_S 2) 32 *)
  0x4fb12b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q17 :> LANE_S 3) 32 *)
  0x0f9122d9;       (* arm_SMLAL_VEC Q25 Q22 (Q17 :> LANE_S 0) 32 *)
  0x4fb122d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q17 :> LANE_S 1) 32 *)
  0x4f48575b;       (* arm_SHL_VEC Q27 Q26 8 64 128 *)
  0x6efb8739;       (* arm_SUB_VEC Q25 Q25 Q27 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af0;       (* arm_UZP1 Q16 Q23 Q25 32 *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x6f3e0610;       (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  0x0f92a317;       (* arm_SMULL_VEC Q23 Q24 (Q18 :> LANE_S 0) 32 *)
  0x4fb22317;       (* arm_SMLAL2_VEC Q23 Q24 (Q18 :> LANE_S 1) 32 *)
  0x0f912ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q17 :> LANE_S 2) 32 *)
  0x4fb12ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q17 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f92ab19;       (* arm_SMULL_VEC Q25 Q24 (Q18 :> LANE_S 2) 32 *)
  0x4fb22b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q18 :> LANE_S 3) 32 *)
  0x0f9222d9;       (* arm_SMLAL_VEC Q25 Q22 (Q18 :> LANE_S 0) 32 *)
  0x4fb222d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q18 :> LANE_S 1) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af1;       (* arm_UZP1 Q17 Q23 Q25 32 *)
  0x4f225631;       (* arm_SHL_VEC Q17 Q17 2 32 128 *)
  0x6f3e0631;       (* arm_USHR_VEC Q17 Q17 2 32 128 *)
  0x0f93a317;       (* arm_SMULL_VEC Q23 Q24 (Q19 :> LANE_S 0) 32 *)
  0x4fb32317;       (* arm_SMLAL2_VEC Q23 Q24 (Q19 :> LANE_S 1) 32 *)
  0x0f922ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q18 :> LANE_S 2) 32 *)
  0x4fb22ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q18 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f93ab19;       (* arm_SMULL_VEC Q25 Q24 (Q19 :> LANE_S 2) 32 *)
  0x4fb32b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q19 :> LANE_S 3) 32 *)
  0x0f9322d9;       (* arm_SMLAL_VEC Q25 Q22 (Q19 :> LANE_S 0) 32 *)
  0x4fb322d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q19 :> LANE_S 1) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af2;       (* arm_UZP1 Q18 Q23 Q25 32 *)
  0x4f225652;       (* arm_SHL_VEC Q18 Q18 2 32 128 *)
  0x6f3e0652;       (* arm_USHR_VEC Q18 Q18 2 32 128 *)
  0x0f94a317;       (* arm_SMULL_VEC Q23 Q24 (Q20 :> LANE_S 0) 32 *)
  0x4fb42317;       (* arm_SMLAL2_VEC Q23 Q24 (Q20 :> LANE_S 1) 32 *)
  0x0f932ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q19 :> LANE_S 2) 32 *)
  0x4fb32ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q19 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f94ab19;       (* arm_SMULL_VEC Q25 Q24 (Q20 :> LANE_S 2) 32 *)
  0x4fb42b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q20 :> LANE_S 3) 32 *)
  0x0f9422d9;       (* arm_SMLAL_VEC Q25 Q22 (Q20 :> LANE_S 0) 32 *)
  0x4fb422d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q20 :> LANE_S 1) 32 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af3;       (* arm_UZP1 Q19 Q23 Q25 32 *)
  0x4f225673;       (* arm_SHL_VEC Q19 Q19 2 32 128 *)
  0x6f3e0673;       (* arm_USHR_VEC Q19 Q19 2 32 128 *)
  0x0f95a317;       (* arm_SMULL_VEC Q23 Q24 (Q21 :> LANE_S 0) 32 *)
  0x4fb52317;       (* arm_SMLAL2_VEC Q23 Q24 (Q21 :> LANE_S 1) 32 *)
  0x0f942ad7;       (* arm_SMLAL_VEC Q23 Q22 (Q20 :> LANE_S 2) 32 *)
  0x4fb42ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q20 :> LANE_S 3) 32 *)
  0x4f5857bb;       (* arm_SHL_VEC Q27 Q29 24 64 128 *)
  0x4efb86f7;       (* arm_ADD_VEC Q23 Q23 Q27 64 128 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x0f95ab19;       (* arm_SMULL_VEC Q25 Q24 (Q21 :> LANE_S 2) 32 *)
  0x4fb52b19;       (* arm_SMLAL2_VEC Q25 Q24 (Q21 :> LANE_S 3) 32 *)
  0x0f9522d9;       (* arm_SMLAL_VEC Q25 Q22 (Q21 :> LANE_S 0) 32 *)
  0x4fb522d9;       (* arm_SMLAL2_VEC Q25 Q22 (Q21 :> LANE_S 1) 32 *)
  0x4f585758;       (* arm_SHL_VEC Q24 Q26 24 64 128 *)
  0x4ef88739;       (* arm_ADD_VEC Q25 Q25 Q24 64 128 *)
  0x4f6216f9;       (* arm_SSRA_VEC Q25 Q23 30 64 128 *)
  0x4e991af4;       (* arm_UZP1 Q20 Q23 Q25 32 *)
  0x4f225694;       (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  0x6f3e0694;       (* arm_USHR_VEC Q20 Q20 2 32 128 *)
  0x0f95aad7;       (* arm_SMULL_VEC Q23 Q22 (Q21 :> LANE_S 2) 32 *)
  0x4fb52ad7;       (* arm_SMLAL2_VEC Q23 Q22 (Q21 :> LANE_S 3) 32 *)
  0x4f621737;       (* arm_SSRA_VEC Q23 Q25 30 64 128 *)
  0x4f6206f6;       (* arm_SSHR_VEC Q22 Q23 30 64 128 *)
  0x4f5e56d8;       (* arm_SHL_VEC Q24 Q22 30 64 128 *)
  0x6ef886f7;       (* arm_SUB_VEC Q23 Q23 Q24 64 128 *)
  0x4e961af5;       (* arm_UZP1 Q21 Q23 Q22 32 *)
  0x910083e0;       (* arm_ADD X0 SP (rvalue (word 32)) *)
  0xad004007;       (* arm_STP Q7 Q16 X0 (Immediate_Offset (iword (&0))) *)
  0xad014811;       (* arm_STP Q17 Q18 X0 (Immediate_Offset (iword (&32))) *)
  0xad025013;       (* arm_STP Q19 Q20 X0 (Immediate_Offset (iword (&64))) *)
  0x3d801815;       (* arm_STR Q21 X0 (Immediate_Offset (word 96)) *)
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
  0xaa0038c6;       (* arm_ORR X6 X6 (Shiftedreg X0 LSL 14) *)
  0xb94073e0;       (* arm_LDR W0 SP (Immediate_Offset (word 112)) *)
  0xaa00b0c6;       (* arm_ORR X6 X6 (Shiftedreg X0 LSL 44) *)
  0xb94073e0;       (* arm_LDR W0 SP (Immediate_Offset (word 112)) *)
  0xd354fc07;       (* arm_LSR X7 X0 20 *)
  0xb9407be0;       (* arm_LDR W0 SP (Immediate_Offset (word 120)) *)
  0xaa0028e7;       (* arm_ORR X7 X7 (Shiftedreg X0 LSL 10) *)
  0xb94083e0;       (* arm_LDR W0 SP (Immediate_Offset (word 128)) *)
  0xaa00a0e7;       (* arm_ORR X7 X7 (Shiftedreg X0 LSL 40) *)
  0xb94083e0;       (* arm_LDR W0 SP (Immediate_Offset (word 128)) *)
  0xd358fc08;       (* arm_LSR X8 X0 24 *)
  0xb9408be0;       (* arm_LDR W0 SP (Immediate_Offset (word 136)) *)
  0x93407c00;       (* arm_SBFM X0 X0 0 31 *)
  0x937ffc01;       (* arm_ASR X1 X0 63 *)
  0xd37ae40c;       (* arm_LSL X12 X0 6 *)
  0x93c0e820;       (* arm_EXTR X0 X1 X0 58 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0xb27b7fec;       (* arm_MOV X12 (rvalue (word 137438953440)) *)
  0xab0c0042;       (* arm_ADDS X2 X2 X12 *)
  0xb25b6bec;       (* arm_MOV X12 (rvalue (word 18446743936270598144)) *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x9280040c;       (* arm_MOVN X12 (word 32) 0 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0x9280000c;       (* arm_MOVN X12 (word 0) 0 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0xd28003ec;       (* arm_MOV X12 (rvalue (word 31)) *)
  0x9a0c0108;       (* arm_ADC X8 X8 X12 *)
  0xaa0803ec;       (* arm_MOV X12 X8 *)
  0xaa1f03e8;       (* arm_MOV X8 XZR *)
  0xb26083f1;       (* arm_MOV X17 (rvalue (word 18446744069414584321)) *)
  0x9b117d8d;       (* arm_MUL X13 X12 X17 *)
  0x9bd17d8e;       (* arm_UMULH X14 X12 X17 *)
  0xb2407ff1;       (* arm_MOV X17 (rvalue (word 4294967295)) *)
  0x9b117d80;       (* arm_MUL X0 X12 X17 *)
  0x9bd17d8f;       (* arm_UMULH X15 X12 X17 *)
  0xab0001ce;       (* arm_ADDS X14 X14 X0 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0xab0c01ef;       (* arm_ADDS X15 X15 X12 *)
  0x9a9f37f0;       (* arm_CSET X16 Condition_CS *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0xaa0803ec;       (* arm_MOV X12 X8 *)
  0xaa1f03e8;       (* arm_MOV X8 XZR *)
  0xb26083f1;       (* arm_MOV X17 (rvalue (word 18446744069414584321)) *)
  0x9b117d8d;       (* arm_MUL X13 X12 X17 *)
  0x9bd17d8e;       (* arm_UMULH X14 X12 X17 *)
  0xb2407ff1;       (* arm_MOV X17 (rvalue (word 4294967295)) *)
  0x9b117d80;       (* arm_MUL X0 X12 X17 *)
  0x9bd17d8f;       (* arm_UMULH X15 X12 X17 *)
  0xab0001ce;       (* arm_ADDS X14 X14 X0 *)
  0x9a1f01ef;       (* arm_ADC X15 X15 XZR *)
  0xab0c01ef;       (* arm_ADDS X15 X15 X12 *)
  0x9a9f37f0;       (* arm_CSET X16 Condition_CS *)
  0xab0d0042;       (* arm_ADDS X2 X2 X13 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0xba1000a5;       (* arm_ADCS X5 X5 X16 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0xb2407fec;       (* arm_MOV X12 (rvalue (word 4294967295)) *)
  0xeb0c004c;       (* arm_SUBS X12 X2 X12 *)
  0xb2607fed;       (* arm_MOV X13 (rvalue (word 18446744069414584320)) *)
  0xfa0d006d;       (* arm_SBCS X13 X3 X13 *)
  0x9280002e;       (* arm_MOVN X14 (word 1) 0 *)
  0xfa0e008e;       (* arm_SBCS X14 X4 X14 *)
  0x9280000f;       (* arm_MOVN X15 (word 0) 0 *)
  0xfa0f00af;       (* arm_SBCS X15 X5 X15 *)
  0x92800010;       (* arm_MOVN X16 (word 0) 0 *)
  0xfa1000d0;       (* arm_SBCS X16 X6 X16 *)
  0x92800011;       (* arm_MOVN X17 (word 0) 0 *)
  0xfa1100f1;       (* arm_SBCS X17 X7 X17 *)
  0x9a822182;       (* arm_CSEL X2 X12 X2 Condition_CS *)
  0x9a8321a3;       (* arm_CSEL X3 X13 X3 Condition_CS *)
  0x9a8421c4;       (* arm_CSEL X4 X14 X4 Condition_CS *)
  0x9a8521e5;       (* arm_CSEL X5 X15 X5 Condition_CS *)
  0x9a862206;       (* arm_CSEL X6 X16 X6 Condition_CS *)
  0x9a872227;       (* arm_CSEL X7 X17 X7 Condition_CS *)
  0xa9000e82;       (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  0xa9011684;       (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&16))) *)
  0xa9021e86;       (* arm_STP X6 X7 X20 (Immediate_Offset (iword (&32))) *)
  0x910403ff;       (* arm_ADD SP SP (rvalue (word 256)) *)
  0xa8c163f7;       (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MONTINV_P384_EXEC = ARM_MK_EXEC_RULE bignum_montinv_p384_mc;;

let CORE_INV_P384_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_montinv_p384_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (16,20) bignum_montinv_p384_mc`);;

let PACKED_DIVSTEP_TAC n s =
  let s' = s + 8 in
  let k = mk_small_numeral(n-1) in
  let tm_c = subst [k,`k:num`] `divstep_cvec k (d,f,g)`
  and tm_g = subst [k,`k:num`] `divstep_gvec k (d,f,g)` in
  ARM_STEPS_TAC CORE_INV_P384_EXEC (s--s') THEN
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

let hb_start = 0xc1c;;
let hb_end = 0x192c;;

let hb_total,hb_gpos,hb_isneon =
  hinv_batch_tables CORE_INV_P384_EXEC hb_start hb_end;;

let hb_pnum = `&39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319:int`;;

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
  HSTEPS CORE_INV_P384_EXEC s (s + 8) THEN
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
  `!d f g m00 m01 m10 m11 q0 q1 q2 q3 q4 q5 q6 q7 q16 q17 q18 q19 q20 q21 y0 y1
   B pc stackpointer.
     ival d rem &2 = &1 /\ ival f rem &2 = &1 /\ abs(ival d) < &2 pow 62 /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1d68) (stackpointer,32) /\
     abs(ival(m00:int64)) + abs(ival(m01:int64)) <= &2 pow 59 /\
     abs(ival(m10:int64)) + abs(ival(m11:int64)) <= &2 pow 59 /\
     hinv_norm 14 [q0;q1;q2;q3;q4;q5;q6] /\
     hinv_norm 14 [q7;q16;q17;q18;q19;q20;q21] /\
     &2 * (ival m00 * hinv_val 14 [q0;q1;q2;q3;q4;q5;q6] 0 +
           ival m01 * hinv_val 14 [q0;q1;q2;q3;q4;q5;q6] 1) = &2 pow 60 * y0 /\
     &2 * (ival m10 * hinv_val 14 [q0;q1;q2;q3;q4;q5;q6] 0 +
           ival m11 * hinv_val 14 [q0;q1;q2;q3;q4;q5;q6] 1) = &2 pow 60 * y1 /\
     abs(y0) <= &2 pow 420 /\ abs(y1) <= &2 pow 420 /\
     abs(hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0) <= B /\
     abs(hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1) <= B /\
     B + &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 <= &2 pow 420
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
               read PC s = word(pc + 0xc1c) /\
               read SP s = stackpointer /\
               read X1 s = d /\ read X2 s = f /\ read X3 s = g /\
               read Q22 s = word_join m10 m00 /\
               read Q23 s = word_join m11 m01 /\
               read Q0 s = q0 /\ read Q1 s = q1 /\ read Q2 s = q2 /\
               read Q3 s = q3 /\ read Q4 s = q4 /\ read Q5 s = q5 /\
               read Q6 s = q6 /\ read Q7 s = q7 /\ read Q16 s = q16 /\
               read Q17 s = q17 /\ read Q18 s = q18 /\ read Q19 s = q19 /\
               read Q20 s = q20 /\ read Q21 s = q21 /\
               read Q31 s = word 17179869185)
          (\s. read PC s = word(pc + 0x192c) /\
               read X1 s = iword(divstep_d 59 (ival d,ival f,ival g)) /\
               (let M = divstep_mat 59 (ival d,ival f,ival g) in
                read X10 s = iword(M$1$1) /\
                read X11 s = iword(M$1$2) /\
                read X12 s = iword(M$2$1) /\
                read X13 s = iword(M$2$2)) /\
               hinv_norm 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                             read Q4 s; read Q5 s; read Q6 s] /\
               hinv_val 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                            read Q4 s; read Q5 s; read Q6 s] 0 = y0 /\
               hinv_val 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s;
                            read Q4 s; read Q5 s; read Q6 s] 1 = y1 /\
               read (memory :> bytes128 (word_add stackpointer (word 16))) s =
               word_join (iword(y1 div &2 pow 64):int64)
                 (iword(y0 div &2 pow 64):int64) /\
               hinv_norm 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s;
                             read Q19 s; read Q20 s; read Q21 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 14 [read Q7 s; read Q16 s;
                                              read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s] 0 =
                     &2 * (ival m00 * hinv_val 14
                           [q7;q16;q17;q18;q19;q20;q21] 0 +
                           ival m01 * hinv_val 14
                             [q7;q16;q17;q18;q19;q20;q21] 1) +
                     mu * &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 14 [read Q7 s; read Q16 s;
                                              read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s] 1 =
                     &2 * (ival m10 * hinv_val 14
                           [q7;q16;q17;q18;q19;q20;q21] 0 +
                           ival m11 * hinv_val 14
                             [q7;q16;q17;q18;q19;q20;q21] 1) +
                     mu * &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes128 (word_add stackpointer (word 16))])`;;

let HB_TAC =
  MAP_EVERY
    (fun t -> GEN_REWRITE_TAC I [FORALL_IVAL_GEN] THEN
              X_GEN_TAC t THEN STRIP_TAC)
    [`d:int`; `f:int`; `g:int`] THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 14 [`[q0:int128;q1;q2;q3;q4;q5;q6]`;
                     `[q7:int128;q16;q17;q18;q19;q20;q21]`]
    [`m00:int64`,`m01:int64`; `m10:int64`,`m11:int64`] THEN

  (*** The conversion of d, the extraction constant and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  HSTEPS CORE_INV_P384_EXEC 1 7 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN

  (*** The first block of 20 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n-1)) (1--20) THEN

  (*** The unpacking of the first block ***)

  HSTEPS CORE_INV_P384_EXEC 188 195 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of first update matrix to f and g ***)

  HSTEPS CORE_INV_P384_EXEC 196 203 THEN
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

  HSTEPS CORE_INV_P384_EXEC 204 207 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The second block of 20 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+199)) (1--20) THEN

  (*** The unpacking of the second block ***)

  HSTEPS CORE_INV_P384_EXEC 388 395 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of second update matrix to f and g ***)

  HSTEPS CORE_INV_P384_EXEC 396 403 THEN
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

  HSTEPS CORE_INV_P384_EXEC 404 407 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The first 10 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+399)) (1--10) THEN

  (*** The interspersed matrix multiplication ***)

  HSTEPS CORE_INV_P384_EXEC 498 505 THEN

  (*** The final 9 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> HPACKED_DIVSTEP_TAC n (9*n+407)) (11--19) THEN

  (*** The final unpacking is a little different as it's 19 not 20 ***)

  HSTEPS CORE_INV_P384_EXEC 587 596 THEN
  HB_RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_19H; DIVSTEP_MAT_UNPACK_19]) THEN
  HB_RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** The final matrix multiplication and recovery of d ***)

  HSTEPS CORE_INV_P384_EXEC 597 605 THEN
  HSTEPS_TAIL CORE_INV_P384_EXEC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [WORD_SUB_0; INT_SUB_RZERO; COND_ID; BITVAL_CLAUSES] o
    check (can (term_match [] `read X1 s = x`) o concl)) THEN
  ASM_SIMP_TAC[WORD_DIVSTEP_D_RECOVER] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_K_TAC (Some(1,4,-1,4)) 14 ["Q0";"Q1";"Q2";"Q3";"Q4";"Q5";"Q6"]
    ["Q7";"Q16";"Q17";"Q18";"Q19";"Q20";"Q21"]
    `[q0:int128;q1;q2;q3;q4;q5;q6]` `[q7:int128;q16;q17;q18;q19;q20;q21]`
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

let HINV_BATCH_MONT_P384 = time prove(hb_goal, HB_TAC);;

let HINV_DIVSTEP59_MONT_P384 = prove
 (`!d f g pc.
       ensures arm
        (\s. aligned_bytes_loaded s (word pc)
                 (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
             read PC s = word(pc + 0x1b0) /\
             read X1 s = d /\
             read X2 s = f /\
             read X3 s = g)
        (\s. read PC s = word(pc + 0xb24) /\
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
    ARM_QUICKSIM_TAC CORE_INV_P384_EXEC [`read X0 s = x`] (1--605)] THEN

  (*** The conversion of d, the extraction constant and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (1--7) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN

  (*** The first block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n-1)) (1--20) THEN

  (*** The unpacking of the first block ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (188--195) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of first update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (196--203) THEN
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

  ARM_STEPS_TAC CORE_INV_P384_EXEC (204--207) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The second block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+199)) (1--20) THEN

  (*** The unpacking of the second block ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (388--395) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of second update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (396--403) THEN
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

  ARM_STEPS_TAC CORE_INV_P384_EXEC (404--407) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The first 10 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+399)) (1--10) THEN

  (*** The interspersed matrix multiplication ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (498--505) THEN

  (*** The final 9 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+407)) (11--19) THEN

  (*** The final unpacking is a little different as it's 19 not 20 ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (587--596) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_19H; DIVSTEP_MAT_UNPACK_19]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** The final matrix multiplication and recovery of d ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (597--605) THEN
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
     nonoverlapping (word pc,0x1d68) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
               read PC s = word(pc + 0xb3c) /\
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
          (\s. read PC s = word(pc + 0xc18) /\
               read X2 s = iword f' /\ read X3 s = iword g' /\
               read (memory :> bytes64 stackpointer) s = iword f' /\
               read (memory :> bytes64 (word_add stackpointer (word 8))) s =
               iword g')
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,16)])`;;

let HINV_DIGITS_MONT_P384_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (1--14) THEN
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
  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC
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

let HINV_DIGITS_MONT_P384 = time prove(dig_goal, HINV_DIGITS_MONT_P384_TAC);;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_384 = new_definition `p_384 = 39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319`;;

let HINV_V0_MONT_P384 = (REWRITE_CONV[p_384] THENC NUM_REDUCE_CONV)
  `2 EXP 768 MOD p_384`;;

let hinv_v0 = rand(concl HINV_V0_MONT_P384);;

(* The loop invariant at the head (and, with the flag, at the bne). *)
let hinv_inv_mont_p384 = `\i s.
   read SP s = stackpointer /\
   read Q31 s = word 17179869185 /\
   read X20 s = z /\
   read X21 s = word(14 - i) /\
   read X22 s = iword(divstep_d (59 * (i + 1)) (&1,&p_384,&n rem &p_384)) /\
   (let M = divstep_mat 59
             (divstep_d (59 * i) (&1,&p_384,&n rem &p_384),
              divstep_f (59 * i) (&1,&p_384,&n rem &p_384),
              divstep_g (59 * i) (&1,&p_384,&n rem &p_384)) in
    read X10 s = iword(M$1$1) /\ read X11 s = iword(M$1$2) /\
    read X12 s = iword(M$2$1) /\ read X13 s = iword(M$2$2)) /\
   read (memory :> bytes64 stackpointer) s =
   iword(divstep_f (59 * i) (&1,&p_384,&n rem &p_384)) /\
   read (memory :> bytes64 (word_add stackpointer (word 8))) s =
   iword(divstep_g (59 * i) (&1,&p_384,&n rem &p_384)) /\
   read (memory :> bytes64 (word_add stackpointer (word 16))) s =
   iword(divstep_f (59 * i) (&1,&p_384,&n rem &p_384) div &2 pow 64) /\
   read (memory :> bytes64 (word_add stackpointer (word 24))) s =
   iword(divstep_g (59 * i) (&1,&p_384,&n rem &p_384) div &2 pow 64) /\
   hinv_norm 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                 read Q5 s; read Q6 s] /\
   hinv_val 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                read Q5 s; read Q6 s] 0 =
   divstep_f (59 * i) (&1,&p_384,&n rem &p_384) /\
   hinv_val 14 [read Q0 s; read Q1 s; read Q2 s; read Q3 s; read Q4 s;
                read Q5 s; read Q6 s] 1 =
   divstep_g (59 * i) (&1,&p_384,&n rem &p_384) /\
   hinv_norm 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                 read Q20 s; read Q21 s] /\
   (&v0 * divstep_f (59 * i) (&1,&p_384,&n rem &p_384) ==
    &n * hinv_val 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s;
                      read Q19 s; read Q20 s; read Q21 s] 0)
   (mod &p_384) /\
   (&v0 * divstep_g (59 * i) (&1,&p_384,&n rem &p_384) ==
    &n * hinv_val 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s;
                      read Q19 s; read Q20 s; read Q21 s] 1)
   (mod &p_384) /\
   abs(hinv_val 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                    read Q20 s; read Q21 s] 0)
   <= &(i + 1) * &p_384 /\
   abs(hinv_val 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                    read Q20 s; read Q21 s] 1)
   <= &(i + 1) * &p_384 /\
   (p_384 divides n
    ==> &p_384 divides
        hinv_val 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s; read Q19 s;
                     read Q20 s; read Q21 s] 0)`;;

let hinv_loop_goal = list_mk_forall
 ([`i:num`; `n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_mont_p384,`invp:num->armstate->bool`]
 `i < 14 /\ coprime(v0,p_384) /\
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1d68) (stackpointer,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
               read PC s = word(pc + 0xb2c) /\ invp i s)
          (\s. read PC s = word(pc + 0x1934) /\ invp (i + 1) s /\
               (read ZF s <=> i + 1 = 14))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17; X21; X22] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29] ,,
           MAYCHANGE [memory :> bytes(stackpointer,32)])`);;

let HINV_DFG_BOUNDS_MONT_P384 = prove
 (`!k n. abs(divstep_f k (&1,&p_384,&n rem &p_384)) <= &2 pow 384 /\
         abs(divstep_g k (&1,&p_384,&n rem &p_384)) <= &2 pow 384`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `(--B <= x /\ x < B) /\ (--B <= y /\ y < B)
    ==> abs x <= B /\ abs y <= (B:int)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIVSTEP_F_BOUNDS; MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
  REWRITE_TAC[INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`n:num`; `p_384`] MOD_LT_EQ) THEN
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;

let HINV_COPRIME2_MONT_P384 = prove
 (`coprime(&2:int,&p_384)`,
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let hinv_batch_inst =
  REWRITE_RULE[GSYM p_384; HINV_IVAL_IWORD_REM2;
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
     `q18:int128`; `q19:int128`; `q20:int128`; `q21:int128`;
     `f1:int`; `g1:int`; `&(i + 1) * &p_384:int`; `pc:num`;
     `stackpointer:int64`]
    HINV_BATCH_MONT_P384));;

let HINV_LOOP_MONT_P384_TAC =
(REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q0:int128`,`read Q0`; `q1:int128`,`read Q1`; `q2:int128`,`read Q2`;
    `q3:int128`,`read Q3`; `q4:int128`,`read Q4`; `q5:int128`,`read Q5`;
    `q6:int128`,`read Q6`; `q7:int128`,`read Q7`; `q16:int128`,`read Q16`;
    `q17:int128`,`read Q17`; `q18:int128`,`read Q18`; `q19:int128`,`read Q19`;
    `q20:int128`,`read Q20`; `q21:int128`,`read Q21`] THEN
  ABBREV_TAC `t = (&1:int,&p_384:int,&n rem &p_384:int)`) THEN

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
    abs(divstep_f (59 * i) t) <= &2 pow 384 /\
    abs(divstep_g (59 * i) t) <= &2 pow 384 /\
    abs(divstep_f (59 * (i + 1)) t) <= &2 pow 384 /\
    abs(divstep_g (59 * (i + 1)) t) <= &2 pow 384 /\
    (p_384 divides n ==> divstep_g (59 * i) t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[HINV_DFG_BOUNDS_MONT_P384] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_384] THEN
      CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_384] THEN
      CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[DIVSTEP_D_PARITY] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`59 * (i + 1)`; `&1:int`; `&p_384:int`; `&n rem &p_384:int`]
        DIVSTEP_D_BOUND) THEN
      SUBGOAL_THEN `&(59 * (i + 1)):int <= &826` MP_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN UNDISCH_TAC `i < 14` THEN ARITH_TAC;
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

(ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P384_EXEC (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_INSERT_ZX])) THEN

(MP_TAC(SPECL [`m00:int`; `m01:int`; `m10:int`; `m11:int`; `f0:int`; `g0:int`;
                `f1:int`; `g1:int`; `pc:num`; `stackpointer:int64`]
               HINV_DIGITS_MONT_P384) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s5"]) THEN

(ARM_STEPS_TAC CORE_INV_P384_EXEC [6]) THEN

(MP_TAC hinv_batch_inst THEN ANTS_TAC THENL
   [REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_MUL_ASSOC] THEN CONV_TAC INT_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 384` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `(&2:int) pow 384` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[p_384; INT_OF_NUM_CLAUSES] THEN
      UNDISCH_TAC `i < 14` THEN ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s7"]) THEN

(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HINV_BYTES128_SPLIT16) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s7:armstate`))))
   [`fg0:int128`,`read Q0`; `fg1:int128`,`read Q1`; `fg2:int128`,`read Q2`;
    `fg3:int128`,`read Q3`; `fg4:int128`,`read Q4`; `uv0:int128`,`read Q5`;
    `uv1:int128`,`read Q6`; `uv2:int128`,`read Q7`; `uv3:int128`,`read Q16`;
    `uv4:int128`,`read Q17`] THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (8--9)) THEN

(SUBGOAL_THEN `word_sub (word (14 - i)) (word 1):int64 = word(14 - (i + 1))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `14 - (i + 1) = (14 - i) - 1`] THEN
    GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 14 ==> 1 <= 14 - i`];
    ALL_TAC] THEN
  VAL_INT64_TAC `14 - (i + 1)` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]) THEN

(REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
      `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `m00:int`; `m01:int`;
      `mu:int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_MONT_P384];
    MATCH_MP_TAC HINV_UV_CONG THEN
    MAP_EVERY EXISTS_TAC
     [`f0:int`; `g0:int`; `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
      `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `m10:int`; `m11:int`;
      `mu':int`] THEN
    ASM_REWRITE_TAC[HINV_COPRIME2_MONT_P384];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_384 + &p_384:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
        `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `m00:int`; `m01:int`;
        `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&(i + 1) * &p_384 + &p_384:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
        `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `m10:int`; `m11:int`;
        `mu':int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN `divstep_mat 59 (d0,f0,g0)$1$2 = &0` MP_TAC THENL
     [MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MATCH_MP_TAC HINV_UV_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
      `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `m00:int`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_MONT_P384];
    UNDISCH_TAC `i < 14` THEN ARITH_TAC]);;

let HINV_LOOP_MONT_P384 = prove(hinv_loop_goal, HINV_LOOP_MONT_P384_TAC);;

let hinv_init_goal = list_mk_forall
 ([`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_mont_p384,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,0x1d68) (stackpointer,256)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
            read PC s = word pc /\
            read SP s = stackpointer /\
            C_ARGUMENTS [z; x] s /\
            bignum_from_memory (x,6) s = n)
       (\s. read PC s = word(pc + 0xb2c) /\ invp 0 s)
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17; X20; X21; X22] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                   Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q31] ,,
        MAYCHANGE [memory :> bytes(stackpointer,256)])`);;

let hinv_init_goal = subst [hinv_v0,`v0:num`] hinv_init_goal;;

let hinv_init_pnum = num_of_string
  "39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319";;

let HINV_INIT_FG_TAC (asl,w as gl) =
  let qexprs = map (fun i -> hinv_qval asl `s82:armstate`
                     (mk_const("Q"^string_of_int i,[]))) (0--6) in
  ASSUME_TAC(HINV_INIT_FG_FACTS 14 qexprs hinv_init_pnum hinv_init_gtm6) gl;;

let HINV_INIT_MONT_P384_TAC =
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  BIGNUM_TERMRANGE_TAC `6` `n:num` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 6)) s0` THEN

  (*** Initial reduction of x modulo p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [6;8;10;12;14;16] (1--22) THEN
  SUBGOAL_THEN
   `n MOD p_384 =
    bignum_of_wordlist
     [if ~carry_s16 then sum_s6 else n_0; if ~carry_s16 then sum_s8 else n_1;
      if ~carry_s16 then sum_s10 else n_2; if ~carry_s16 then sum_s12 else n_3;
      if ~carry_s16 then sum_s14 else n_4; if ~carry_s16 then sum_s16 else n_5]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 6`; `if n < p_384 then &n else &n - &p_384:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_384] THEN ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `carry_s16 <=> n < p_384` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_384;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "n" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`g_0 = if ~carry_s16 then sum_s6 else n_0:int64`;
    `g_1 = if ~carry_s16 then sum_s8 else n_1:int64`;
    `g_2 = if ~carry_s16 then sum_s10 else n_2:int64`;
    `g_3 = if ~carry_s16 then sum_s12 else n_3:int64`;
    `g_4 = if ~carry_s16 then sum_s14 else n_4:int64`;
    `g_5 = if ~carry_s16 then sum_s16 else n_5:int64`] THEN

  (*** Stores of the low f and g words and packing of the 30-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (23--78) THEN
  HINV_Q_FROM_64_TAC "s78" [32;48;64;80;96;112;128] THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (79--82) THEN
  HINV_INIT_FG_TAC THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (83--108) THEN
  HINV_UV_CONST_TAC "s108" THEN

  (*** The first batch of 59 divsteps ***)

  MP_TAC(SPECL [`word 1:int64`; `word 4294967295:int64`;
                `g_0:int64`; `pc:num`] HINV_DIVSTEP59_MONT_P384) THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s109" THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     can (find_term ((=) `ival(word 1:int64)`)) (concl th))) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_IVAL_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (110--111) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The final mathematics ***)

  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; CONJUNCT1 DIVSTEP_D;
              CONJUNCT1 DIVSTEP_F; CONJUNCT1 DIVSTEP_G] THEN
  SUBGOAL_THEN
   (subst [`[word 85070591096409315751728951113885417472;
             word 10141204801825835212038050152448;
             word 85070429470957786652480260279931764736;
             word 2596148429267413814282836055687168; word 281474976710656;
             word 0; word 0]:int128 list`,
           `l:int128 list`; hinv_v0,`v0:num`]
     `hinv_norm 14 l /\ hinv_val 14 l 0 = &0 /\ hinv_val 14 l 1 = &v0`)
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
   `divstep_d 59 (&1,&4294967295,ival(g_0:int64)) =
    divstep_d 59 (&1,&p_384,&n rem &p_384) /\
    divstep_mat 59 (&1,&4294967295,ival(g_0:int64)) =
    divstep_mat 59 (&1,&p_384,&n rem &p_384)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_D_CONGRUENCE;
      MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE] THEN
    (CONJ_TAC THENL
     [REWRITE_TAC[p_384; GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV;
      ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IVAL_LOW_CONG]]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV WORD_IWORD_CONV) THEN CONV_TAC WORD_REDUCE_CONV;
    ASM_REWRITE_TAC[INT_OF_NUM_REM; HINV_IWORD_BIGNUM_LOW];
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_DIV] THEN
    SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 EXP 64`)) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_DIV; HINV_IWORD_BIGNUM_LOW];
    REWRITE_TAC[p_384];
    ASM_REWRITE_TAC[HINV_VAL_JOIN6; INT_OF_NUM_REM];
    SPEC_TAC(`&p_384:int`,`p:int`) THEN CONV_TAC INTEGER_RULE;
    MATCH_ACCEPT_TAC HINV_V0_CONG;
    REWRITE_TAC[p_384; INT_OF_NUM_LE] THEN CONV_TAC NUM_REDUCE_CONV]);;

let HINV_INIT_MONT_P384 = prove(hinv_init_goal, HINV_INIT_MONT_P384_TAC);;

(* The final update of u and v (both rows, v unused). *)

let hf_goal = `!m00 m01 m10 m11 q7 q16 q17 q18 q19 q20 q21 B pc.
     abs(ival(m00:int64)) + abs(ival(m01:int64)) <= &2 pow 59 /\
     abs(ival(m10:int64)) + abs(ival(m11:int64)) <= &2 pow 59 /\
     hinv_norm 14 [q7;q16;q17;q18;q19;q20;q21] /\
     abs(hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0) <= B /\
     abs(hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1) <= B /\
     B + &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319 <= &2 pow 420
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
               read PC s = word(pc + 0x1968) /\
               read Q22 s = word_join m10 m00 /\
               read Q23 s = word_join m11 m01 /\
               read Q7 s = q7 /\ read Q16 s = q16 /\ read Q17 s = q17 /\
               read Q18 s = q18 /\ read Q19 s = q19 /\ read Q20 s = q20 /\
               read Q21 s = q21 /\
               read Q31 s = word 17179869185)
          (\s. read PC s = word(pc + 0x1b80) /\
               hinv_norm 14 [read Q7 s; read Q16 s; read Q17 s; read Q18 s;
                             read Q19 s; read Q20 s; read Q21 s] /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 14 [read Q7 s; read Q16 s;
                                              read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s] 0 =
                     &2 * (ival m00 * hinv_val 14
                           [q7;q16;q17;q18;q19;q20;q21] 0 +
                           ival m01 * hinv_val 14
                             [q7;q16;q17;q18;q19;q20;q21] 1) +
                     mu * &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319) /\
               (?mu. &0 <= mu /\ mu < &2 pow 60 /\
                     &2 pow 60 * hinv_val 14 [read Q7 s; read Q16 s;
                                              read Q17 s; read Q18 s;
                                              read Q19 s; read Q20 s;
                                              read Q21 s] 1 =
                     &2 * (ival m10 * hinv_val 14
                           [q7;q16;q17;q18;q19;q20;q21] 0 +
                           ival m11 * hinv_val 14
                             [q7;q16;q17;q18;q19;q20;q21] 1) +
                     mu * &39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319))
          (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q7; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                      Q26; Q27; Q28; Q29])`;;

let HF_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  HNEON_PREP_TAC 14 [`[q7:int128;q16;q17;q18;q19;q20;q21]`]
    [`m00:int64`,`m01:int64`; `m10:int64`,`m11:int64`] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun c -> HNEON_STEP_TAC CORE_INV_P384_EXEC c) (1--134) THEN
  ENSURES_FINAL_STATE_TAC THEN
  HNEON_FINISH_UV_K_TAC (Some(1,4,-1,4)) 14
    ["Q7";"Q16";"Q17";"Q18";"Q19";"Q20";"Q21"]
      `[q7:int128;q16;q17;q18;q19;q20;q21]`
    (`m00:int64`,`m01:int64`,`m10:int64`,`m11:int64`) `B:int` hb_pnum THEN
  ASM_REWRITE_TAC[];;

let HINV_FINAL_UV_MONT_P384 = prove(hf_goal, HF_TAC);;

let hinv_fred_goal = `!z q7 q16 q17 q18 q19 q20 q21 pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x1d68) (stackpointer,256) /\
     nonoverlapping (word pc,0x1d68) (z,48) /\
     nonoverlapping (z,48) (stackpointer,256) /\
     hinv_norm 14 [q7;q16;q17;q18;q19;q20;q21] /\
     abs(hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0) <= &16 * &p_384
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                  (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
               read PC s = word(pc + 0x1b80) /\
               read SP s = stackpointer /\ read X20 s = z /\
               read Q7 s = q7 /\ read Q16 s = q16 /\ read Q17 s = q17 /\
               read Q18 s = q18 /\ read Q19 s = q19 /\ read Q20 s = q20 /\
               read Q21 s = q21)
          (\s. read PC s = word(pc + 0x1d68) /\
               &(bignum_from_memory(z,6) s) =
               hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0 rem &p_384)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 6);
                      memory :> bytes(stackpointer,256)])`;;

let HINV_PACK_14 = HINV_PACK_RULE 14;;

let hinv_fr_limbs = hinv_fr_limbs_of
 [`q7:int128`; `q16:int128`; `q17:int128`; `q18:int128`; `q19:int128`;
  `q20:int128`; `q21:int128`];;

let HINV_FRED_TAC =
  let packth = INST (zip hinv_fr_limbs (hinv_pack_wvars 14)) HINV_PACK_14 in
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q7:int128`; `q16:int128`; `q17:int128`; `q18:int128`;
    `q19:int128`; `q20:int128`; `q21:int128`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  (*** Store the u row to the stack and reload it as 32-bit limbs ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (1--5) THEN
  HINV_W32_FROM_Q_TAC "s5" [32;48;64;80;96;112;128] THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (6--49) THEN

  (*** The packed words represent the signed radix-2^30 value ***)

  FIRST_ASSUM(MP_TAC o CONV_RULE HINV_NORM_CONV o
    check (fun th -> concl th =
      `hinv_norm 14 [q7:int128;q16;q17;q18;q19;q20;q21]`)) THEN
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
   (mk_eq(`hinv_val 14 [q7:int128;q16;q17;q18;q19;q20;q21] 0`,
          rand(rand(concl packth))))
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV HNEON_VALC) THEN ASM_SIMP_TAC[HINV_IVAL_NONNEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (r,v) -> HINV_ABBREV_READ_TAC r `s49:armstate` v)
   [`X2`,"x2v"; `X3`,"x3v"; `X4`,"x4v"; `X5`,"x5v"; `X6`,"x6v"; `X7`,"x7v";
    `X8`,"x8v"] THEN

  (*** Add 32 * p to make it nonnegative ***)

  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [51;53;55;57;59;61;63] (50--63) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
       [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61; sum_s63]):int =
    hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0 + &32 * &p_384`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `bignum_of_wordlist
       [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61; sum_s63] +
      2 EXP 448 * bitval carry_s63 =
      val(x2v:int64) + 2 EXP 64 * val(x3v:int64) + 2 EXP 128 * val(x4v:int64) +
      2 EXP 192 * val(x5v:int64) + 2 EXP 256 * val(x6v:int64) +
      2 EXP 320 * val(x7v:int64) + 2 EXP 384 * val(x8v:int64) + 32 * p_384`
    MP_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; p_384; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    MP_TAC(ISPEC `x8v:int64` IVAL_VAL) THEN
    MP_TAC(SPEC `[sum_s51:int64; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61;
              sum_s63]`
             BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `abs(hinv_val 14 [q7:int128;q16;q17;q18;q19;q20;q21] 0) <=
       &16 * &p_384`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `hinv_val 14 [q7:int128;q16;q17;q18;q19;q20;q21] 0`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `ival(x8v:int64)`))
        (concl th))) THEN
    REWRITE_TAC[p_384] THEN
    BOOL_CASES_TAC `carry_s63:bool` THEN
    BOOL_CASES_TAC `bit 63 (x8v:int64)` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN INT_ARITH_TAC;
    ALL_TAC] THEN

  (*** First fold of the top word ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [67;70;72;73;74] (64--75) THEN
  HINV_CSET_CARRY_TAC `carry_s74:bool` THEN
  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [76;77;78;79;80;81] (76--82) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_NOCARRY0; BITVAL_CLAUSES;
                              VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s76; sum_s77; sum_s78; sum_s79; sum_s80; sum_s81] +
    2 EXP 384 * bitval carry_s81 =
    bignum_of_wordlist [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61] +
    val(sum_s63:int64) * (2 EXP 384 - p_384)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Second fold, of the carry out of the first ***)

  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [86;89;91;92;93] (83--94) THEN
  HINV_CSET_CARRY_TAC `carry_s93:bool` THEN
  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [95;96;97;98;99;100] (95--101) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_NOCARRY0; BITVAL_CLAUSES;
                              VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s95; sum_s96; sum_s97; sum_s98; sum_s99; sum_s100] +
    2 EXP 384 * bitval carry_s100 =
    bignum_of_wordlist [sum_s76; sum_s77; sum_s78; sum_s79; sum_s80; sum_s81] +
    bitval carry_s81 * (2 EXP 384 - p_384)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** After the two folds the value fits in 6 words ***)

  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61;
      sum_s63] <= 48 * p_384`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(fun th -> if can (term_match []
       `&(bignum_of_wordlist l):int = x`) (concl th)
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `abs(hinv_val 14 [q7:int128;q16;q17;q18;q19;q20;q21] 0) <=
       &16 * &p_384`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s100` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `carry_s100:bool`)) (concl th) && is_eq(concl th) &&
      can (find_term ((=) `p_384`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `carry_s81:bool`)) (concl th) && is_eq(concl th) &&
      can (find_term ((=) `p_384`)) (concl th) &&
      can (find_term ((=) `sum_s51:int64`)) (concl th))) THEN
    UNDISCH_TAC
     `bignum_of_wordlist
       [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61; sum_s63] <=
         48 * p_384` THEN
    REWRITE_TAC[bignum_of_wordlist; p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64))
     [`sum_s51:int64`; `sum_s53:int64`; `sum_s55:int64`; `sum_s57:int64`;
      `sum_s59:int64`;
      `sum_s61:int64`; `sum_s63:int64`; `sum_s76:int64`; `sum_s77:int64`;
      `sum_s78:int64`;
      `sum_s79:int64`; `sum_s80:int64`; `sum_s81:int64`; `sum_s95:int64`;
      `sum_s96:int64`;
      `sum_s97:int64`; `sum_s98:int64`; `sum_s99:int64`; `sum_s100:int64`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    BOOL_CASES_TAC `carry_s81:bool` THEN
    BOOL_CASES_TAC `carry_s100:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61; sum_s63] =
    bignum_of_wordlist [sum_s95; sum_s96; sum_s97; sum_s98; sum_s99; sum_s100] +
    (val(sum_s63:int64) + bitval carry_s81) * p_384`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `carry_s100:bool`)) (concl th) && is_eq(concl th) &&
      can (find_term ((=) `p_384`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `carry_s81:bool`)) (concl th) && is_eq(concl th) &&
      can (find_term ((=) `p_384`)) (concl th) &&
      can (find_term ((=) `sum_s51:int64`)) (concl th))) THEN
    ASM_REWRITE_TAC[bignum_of_wordlist; BITVAL_CLAUSES; p_384] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Final conditional subtraction of p ***)

  ARM_ACCSTEPS_TAC CORE_INV_P384_EXEC [103;105;107;109;111;113] (102--119) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s95; sum_s96; sum_s97; sum_s98; sum_s99;
                        sum_s100] MOD p_384 =
    bignum_of_wordlist
     [if ~carry_s113 then sum_s103 else sum_s95;
      if ~carry_s113 then sum_s105 else sum_s96;
      if ~carry_s113 then sum_s107 else sum_s97;
      if ~carry_s113 then sum_s109 else sum_s98;
      if ~carry_s113 then sum_s111 else sum_s99;
      if ~carry_s113 then sum_s113 else sum_s100]`
  ASSUME_TAC THENL
   [ABBREV_TAC
    `dd = bignum_of_wordlist [sum_s95; sum_s96; sum_s97; sum_s98; sum_s99;
                              sum_s100]` THEN
    SUBGOAL_THEN `dd < 2 EXP 384` ASSUME_TAC THENL
     [EXPAND_TAC "dd" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND_64))
       [`sum_s95:int64`; `sum_s96:int64`; `sum_s97:int64`; `sum_s98:int64`;
        `sum_s99:int64`; `sum_s100:int64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 6`; `if dd < p_384 then &dd else &dd - &p_384:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      REWRITE_TAC[p_384] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_384] THEN
      UNDISCH_TAC `dd < 2 EXP 384` THEN ARITH_TAC] THEN
    SUBGOAL_THEN `carry_s113 <=> dd < p_384` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `384` THEN
      EXPAND_TAC "dd" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_384;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "dd" THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_384] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN

  (*** Store the result and finish the arithmetic ***)

  ARM_STEPS_TAC CORE_INV_P384_EXEC (120--122) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
     is_binary "MOD" (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s95; sum_s96; sum_s97; sum_s98; sum_s99;
                        sum_s100] MOD p_384 =
    bignum_of_wordlist [sum_s51; sum_s53; sum_s55; sum_s57; sum_s59; sum_s61;
                        sum_s63] MOD p_384`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_REM_EQ] THEN MATCH_ACCEPT_TAC HINV_ADD32P_CONG;;

let HINV_FINAL_RED_MONT_P384 = time prove(hinv_fred_goal, HINV_FRED_TAC);;

let PRIME_P384 = time prove
 (`prime p_384`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
  (CONV_TAC o PRIME_RULE)
  ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "41"; "43"; "47";
   "59"; "61"; "67"; "73"; "79"; "97"; "131"; "139"; "157"; "181"; "211";
   "233"; "263"; "271"; "293"; "599"; "661"; "881"; "937"; "1033"; "1373";
   "1579"; "2213"; "3253"; "3517"; "6317"; "8389"; "21407"; "38557";
   "312289"; "336757"; "363557"; "568151"; "6051631"; "105957871";
   "246608641"; "513928823"; "532247449"; "2862218959"; "53448597593";
   "807145746439"; "44925942675193"; "1357291859799823621";
   "529709925838459440593"; "35581458644053887931343";
   "23964610537191310276190549303"; "862725979338887169942859774909";
   "20705423504133292078628634597817";
   "413244619895455989650825325680172591660047";
   "12397338596863679689524759770405177749801411";
   "19173790298027098165721053155794528970226934547887232785722672956982046098136719667167519737147526097"]);;

let HINV_V0_COPRIME_MONT_P384 = prove
 (subst [hinv_v0,`v0:num`] `coprime(v0,p_384)`,
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P384] THEN
  REWRITE_TAC[DIVIDES_MOD; p_384] THEN CONV_TAC NUM_REDUCE_CONV);;

let hinv_final_goal = list_mk_forall
 ([`n:num`; `v0:num`; `z:int64`; `pc:num`; `stackpointer:int64`],
  subst [hinv_inv_mont_p384,`invp:num->armstate->bool`]
 `aligned 16 stackpointer /\
  nonoverlapping (word pc,0x1d68) (stackpointer,256) /\
  nonoverlapping (word pc,0x1d68) (z,48) /\
  nonoverlapping (z,48) (stackpointer,256)
  ==> ensures arm
       (\s. aligned_bytes_loaded s (word pc)
               (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
            read PC s = word(pc + 0x1938) /\ invp 14 s)
       (\s. read PC s = word(pc + 0x1d68) /\
            bignum_from_memory(z,6) s =
            (if p_384 divides n then 0
             else (v0 * inverse_mod p_384 n) MOD p_384))
       (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                   X10; X11; X12; X13; X14; X15; X16; X17] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
        MAYCHANGE [Q7; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26;
                   Q27; Q28; Q29] ,,
        MAYCHANGE [memory :> bytes(z,8 * 6);
                   memory :> bytes(stackpointer,256)])`);;

let HINV_FINAL_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BETA_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  MAP_EVERY (fun (v,c) -> GHOST_INTRO_TAC v c)
   [`q7:int128`,`read Q7`; `q16:int128`,`read Q16`; `q17:int128`,`read Q17`;
    `q18:int128`,`read Q18`; `q19:int128`,`read Q19`; `q20:int128`,`read Q20`;
    `q21:int128`,`read Q21`] THEN
  ABBREV_TAC `t = (&1:int,&p_384:int,&n rem &p_384:int)` THEN
  REWRITE_TAC[ARITH_RULE `59 * (14 + 1) = 885 /\ 59 * 15 = 885 /\
                          59 * 14 = 826 /\
                          14 + 1 = 15 /\ 14 - 14 = 0`] THEN

  (*** The divstep facts and the last matrix ***)

  SUBGOAL_THEN
   `divstep_f 59 (divstep_d 826 t,divstep_f 826 t,divstep_g 826 t) =
    divstep_f 885 t`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `divstep_f 826 t rem &2 = &1 /\
    (p_384 divides n ==> divstep_g 826 t = &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_384] THEN
      CONV_TAC INT_REDUCE_CONV;
      DISCH_TAC THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[GSYM DIVIDES_MOD]];
    ALL_TAC] THEN
  ABBREV_TAC `f1 = divstep_f 885 t` THEN
  ABBREV_TAC `d0 = divstep_d 826 t` THEN
  ABBREV_TAC `f0 = divstep_f 826 t` THEN
  ABBREV_TAC `g0 = divstep_g 826 t` THEN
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

  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P384_EXEC (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_MADD_IWORD]) THEN
  SUBGOAL_THEN `(f0:int) * m00 + g0 * m01 = &2 pow 59 * f1` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (4--8) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_ISHR63]) THEN
  ABBREV_TAC `bsgn <=> bit 63 (iword(&576460752303423488 * f1):int64)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HINV_CNEG_IWORD]) THEN
  ARM_STEPS_TAC CORE_INV_P384_EXEC (9--12) THEN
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
                `q7:int128`; `q16:int128`; `q17:int128`; `q18:int128`;
                `q19:int128`; `q20:int128`; `q21:int128`;
                `&15 * &p_384:int`; `pc:num`] HINV_FINAL_UV_MONT_P384) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_384] THEN CONV_TAC INT_REDUCE_CONV;
    ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s13"] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM p_384]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ival(iword n00:int64) = n00`;
                              ASSUME `ival(iword n01:int64) = n01`]) THEN
  MAP_EVERY (fun (v,c) -> ABBREV_TAC(mk_eq(v,mk_comb(c,`s13:armstate`))))
   [`uu7:int128`,`read Q7`; `uu16:int128`,`read Q16`;
    `uu17:int128`,`read Q17`; `uu18:int128`,`read Q18`;
    `uu19:int128`,`read Q19`; `uu20:int128`,`read Q20`;
    `uu21:int128`,`read Q21`] THEN

  (*** The final reduction ***)

  MP_TAC(SPECL [`z:int64`; `uu7:int128`; `uu16:int128`; `uu17:int128`;
                           `uu18:int128`; `uu19:int128`; `uu20:int128`;
                           `uu21:int128`; `pc:num`; `stackpointer:int64`]
               HINV_FINAL_RED_MONT_P384) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    MATCH_MP_TAC INT_LE_TRANS THEN
    EXISTS_TAC `&15 * &p_384 + &p_384:int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HINV_UV_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
        `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `n00:int`; `n01:int`;
        `mu:int`] THEN
      ASM_REWRITE_TAC[INT_POS];
      INT_ARITH_TAC];
    REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s14"] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  (*** The mathematics of the result ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ABBREV_TAC `r = read (memory :> bytes (z,8 * 6)) s14` THEN
  ABBREV_TAC `uu = hinv_val 14 [uu7; uu16; uu17; uu18; uu19; uu20; uu21] 0` THEN
  SUBGOAL_THEN `r < p_384` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`uu:int`; `&p_384:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; p_384] THEN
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
     [`hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
      `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`; `n00:int`; `mu:int`] THEN
    ASM_SIMP_TAC[HINV_COPRIME2_MONT_P384];
    ALL_TAC] THEN
  MATCH_MP_TAC HINV_RESULT_FROM_CONG THEN ASM_REWRITE_TAC[PRIME_P384] THEN
  SUBGOAL_THEN `coprime(p_384,n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P384]; ALL_TAC] THEN
  MP_TAC(SPECL [`&p_384:int`; `&n rem &p_384:int`; `384`; `885`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[p_384] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `gcd(&p_384,&n rem &p_384) = &1` SUBST_ALL_TAC THENL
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
  MP_TAC(SPECL [`&p_384:int`; `&v0:int`; `&n:int`; `f0:int`; `g0:int`; `f2:int`;
                `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 0`;
                `hinv_val 14 [q7;q16;q17;q18;q19;q20;q21] 1`;
                `uu:int`; `n00:int`; `n01:int`; `mu:int`] HINV_UV_CONG) THEN
  ASM_REWRITE_TAC[HINV_COPRIME2_MONT_P384; INT_MUL_RID] THEN DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`uu:int`; `&p_384:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&v0 == &n * uu:int) (mod &p_384)` THEN
  SPEC_TAC(`uu rem &p_384`,`w:int`) THEN SPEC_TAC(`&p_384:int`,`q:int`) THEN
  CONV_TAC INTEGER_RULE;;

let HINV_FINAL_MONT_P384 = time prove(hinv_final_goal, HINV_FINAL_TAC);;

(* The core of bignum_inv_mont_p384: init, 14 loop iterations, final phase. *)

let HINV_INIT_MONT_P384_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_INIT_MONT_P384);;

let HINV_LOOP_MONT_P384_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_LOOP_MONT_P384);;

let HINV_FINAL_MONT_P384_B =
  CONV_RULE(ONCE_DEPTH_CONV let_CONV) (BETA_RULE HINV_FINAL_MONT_P384);;

let hinv_core_iv =
  let iv = subst [hinv_v0,`v0:num`] hinv_inv_mont_p384 in
  let gvs,bod = strip_abs iv in
  list_mk_abs(gvs,mk_conj(bod,`read ZF s <=> i = 14`));;

let hinv_core_goal = `!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x1d68); (z,8 * 6); (x,8 * 6)] /\
        nonoverlapping (word pc,0x1d68) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = n)
             (\s. read PC s = word (pc + 0x1d68) /\
                  bignum_from_memory(z,6) s =
                  (if p_384 divides n then 0
                   else (2 EXP 768 * inverse_mod p_384 n) MOD p_384))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 6);
                      memory :> bytes(stackpointer,256)])`;;

let CORE_INV_P384_CORRECT = time prove
 (hinv_core_goal,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `14` `pc + 0xb2c` `pc + 0x1934` hinv_core_iv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: reduction, packing and the first batch ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    MP_TAC(REWRITE_RULE[C_ARGUMENTS]
     (SPECL [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`]
            HINV_INIT_MONT_P384_B)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPECL [`i:num`; `n:num`; hinv_v0; `z:int64`; `pc:num`;
                  `stackpointer:int64`] HINV_LOOP_MONT_P384_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HINV_V0_COPRIME_MONT_P384] THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s1"] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P384_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** Loop exit and the final phase ***)

    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC CORE_INV_P384_EXEC [1] THEN
    MP_TAC(SPECL [`n:num`; hinv_v0; `z:int64`; `pc:num`; `stackpointer:int64`]
                 HINV_FINAL_MONT_P384_B) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC CORE_INV_P384_EXEC "s2"] THEN
    SUBGOAL_THEN
     (subst [hinv_v0,`v0:num`]
       `(v0 * inverse_mod p_384 n) MOD p_384 =
        (2 EXP 768 * inverse_mod p_384 n) MOD p_384`)
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GSYM HINV_V0_MONT_P384; MOD_MULT_LMOD]; ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]]);;

let BIGNUM_MONTINV_P384_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x1d8c); (z,8 * 6); (x,8 * 6)] /\
        nonoverlapping (word pc,0x1d8c) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montinv_p384_mc /\
                  read PC s = word(pc + 0x10) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,6) s = n)
             (\s. read PC s = word (pc + 0x1d78) /\
                  bignum_from_memory(z,6) s =
                  (if p_384 divides n then 0
                   else (2 EXP 768 * inverse_mod p_384 n) MOD p_384))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 6);
                      memory :> bytes(stackpointer,256)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
      (bignum_montinv_p384_mc,BIGNUM_MONTINV_P384_EXEC,0x10,
       (GEN_REWRITE_CONV RAND_CONV [bignum_montinv_p384_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (16,20) bignum_montinv_p384_mc`,
       CORE_INV_P384_CORRECT)
      [`read X0 s`; `read X1 s`;
       `read (memory :> bytes(read X1 s,8 * 6)) s`;
       `pc + 0x10`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_MONTINV_P384_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 304),304))
            [word pc,0x1d8c; z,8 * 6; x,8 * 6] /\
        nonoverlapping (word pc,0x1d8c) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montinv_p384_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory(x,6) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory(z,6) s =
                  (if p_384 divides n then 0
                   else (2 EXP 768 * inverse_mod p_384 n) MOD p_384))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 6);
                    memory :> bytes(word_sub stackpointer (word 304),304)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTINV_P384_EXEC BIGNUM_MONTINV_P384_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 304);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* The core is split at the loop as in the correctness proof: the            *)
(* initialization and the first batch of divsteps up to the loop head        *)
(* pc + 0xb2c, then 14 iterations of the loop body, which ends with the bne  *)
(* (whose fall-through is pc + 0x1938), then the final phase. All the code   *)
(* is simulated directly. The invariant knows only SP, X20 (the result       *)
(* pointer) and X21 (the loop counter), so the values of the other           *)
(* registers, which depend on the input, are dropped by the simulator as     *)
(* soon as they are computed; only the addresses of the memory accesses and  *)
(* the branches are tracked, and they depend only on x, z, pc, stackpointer  *)
(* and the loop counter.                                                     *)

let CORE_MONTINV_P384_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,256))
              [(word pc,0x1d68); (z,8 * 6); (x,8 * 6)] /\
          nonoverlapping (word pc,0x1d68) (z,8 * 6)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (16,20) bignum_montinv_p384_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0x1d68) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,48; z,48; stackpointer,256]
                          [z,48; stackpointer,256]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17;
                           X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29;
                           Q31] ,,
                MAYCHANGE [memory :> bytes(z,8 * 6);
                           memory :> bytes(stackpointer,256)])`,

  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z pc stackpointer)
        (APPEND
          (ENUMERATEL 14 (f_ev_loop x z pc stackpointer))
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

  ENSURES_EVENTS_WHILE_UP2_TAC `14` `pc + 0xb2c` `pc + 0x1938`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(14 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** The initialization and the first batch of divsteps ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P384_EXEC (1--715) THEN
    REWRITE_TAC[SUB_0] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body. Before the bne, the counter and the zero flag set
         by the subs are put in terms of i, so that the next PC and the
         event of the branch are functions of i only ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P384_EXEC (1--898) THEN
    SUBGOAL_THEN
     `word_sub (word (14 - i)) (word 1):int64 = word(14 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `14 - (i + 1) = (14 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 14 ==> 1 <= 14 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word(14 - (i + 1)):int64) = 14 - (i + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 14` THEN ARITH_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ARITH_RULE `14 - (i + 1) = 0 <=> ~(i + 1 < 14)`]) THEN
    ARM_STEPS_TAC CORE_INV_P384_EXEC [899] THEN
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
    ARM_STEPS_TAC CORE_INV_P384_EXEC (1--268) THEN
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

let BIGNUM_MONTINV_P384_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x1d8c); (z,8 * 6); (x,8 * 6)] /\
        nonoverlapping (word pc,0x1d8c) (z,8 * 6)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_montinv_p384_mc /\
                  read PC s = word(pc + 0x10) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0x1d78) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,48; z,48; stackpointer,256]
                                            [z,48; stackpointer,256]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29; Q31] ,,
           MAYCHANGE [memory :> bytes(z,8 * 6);
                      memory :> bytes(stackpointer,256)])`,
  ASSUME_CALLEE_SAFETY_TAC CORE_MONTINV_P384_SAFE "H_CORE_SAFE" THEN
  META_EXISTS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`]
   THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  REMOVE_THEN "H_CORE_SAFE" (fun safe_th -> ARM_SUBROUTINE_SIM_TAC
      (bignum_montinv_p384_mc,BIGNUM_MONTINV_P384_EXEC,0x10,
       (GEN_REWRITE_CONV RAND_CONV [bignum_montinv_p384_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (16,20) bignum_montinv_p384_mc`,
       safe_th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       `pc + 0x10`; `stackpointer:int64`] 1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_montinv_p384" subroutine_signatures)
    BIGNUM_MONTINV_P384_SUBROUTINE_CORRECT
    BIGNUM_MONTINV_P384_EXEC;;

let BIGNUM_MONTINV_P384_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 304),304))
           [word pc,0x1d8c; z,8 * 6; x,8 * 6] /\
           nonoverlapping (word pc,0x1d8c) (z,8 * 6)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_montinv_p384_mc /\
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
                         f_events x z pc (word_sub stackpointer (word 304))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,48; z,48;
                          word_sub stackpointer (word 304),304]
                         [z,48;
                          word_sub stackpointer (word 304),304]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 6);
                 memory :> bytes (word_sub stackpointer (word 304),304)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_MONTINV_P384_EXEC BIGNUM_MONTINV_P384_SAFE
   `[X19;X20;X21;X22;X23;X24]` 304 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* Restore the early rewrite rules saved by hinv_early_rewrites_begin().    *)

hinv_early_rewrites_end();;
