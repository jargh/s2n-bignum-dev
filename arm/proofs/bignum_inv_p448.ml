(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Inversion modulo p_448, the field characteristic for curve448/edwards448. *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "Divstep/divstep_bounds.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/curve448/bignum_inv_p448.o";;
 ****)

let bignum_inv_p448_mc = define_assert_from_elf "bignum_inv_p448_mc" "arm/curve448/bignum_inv_p448.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf5bf5;       (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf63f7;       (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10403ff;       (* arm_SUB SP SP (rvalue (word 256)) *)
  0xaa0003f4;       (* arm_MOV X20 X0 *)
  0x9280000a;       (* arm_MOVN X10 (word 0) 0 *)
  0x92c0002b;       (* arm_MOVN X11 (word 1) 32 *)
  0xa9002bea;       (* arm_STP X10 X10 SP (Immediate_Offset (iword (&0))) *)
  0xa9012fea;       (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa9022bea;       (* arm_STP X10 X10 SP (Immediate_Offset (iword (&32))) *)
  0xa9037fea;       (* arm_STP X10 XZR SP (Immediate_Offset (iword (&48))) *)
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xeb0a004c;       (* arm_SUBS X12 X2 X10 *)
  0xfa0a006d;       (* arm_SBCS X13 X3 X10 *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xfa0a008e;       (* arm_SBCS X14 X4 X10 *)
  0xfa0b00af;       (* arm_SBCS X15 X5 X11 *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xfa0a00d0;       (* arm_SBCS X16 X6 X10 *)
  0xfa0a00f1;       (* arm_SBCS X17 X7 X10 *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xfa0a0109;       (* arm_SBCS X9 X8 X10 *)
  0x9a8c3042;       (* arm_CSEL X2 X2 X12 Condition_CC *)
  0x9a8d3063;       (* arm_CSEL X3 X3 X13 Condition_CC *)
  0x9a8e3084;       (* arm_CSEL X4 X4 X14 Condition_CC *)
  0x9a8f30a5;       (* arm_CSEL X5 X5 X15 Condition_CC *)
  0x9a9030c6;       (* arm_CSEL X6 X6 X16 Condition_CC *)
  0x9a9130e7;       (* arm_CSEL X7 X7 X17 Condition_CC *)
  0x9a893108;       (* arm_CSEL X8 X8 X9 Condition_CC *)
  0xa9040fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  0xa90517e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa9061fe6;       (* arm_STP X6 X7 SP (Immediate_Offset (iword (&96))) *)
  0xa9077fe8;       (* arm_STP X8 XZR SP (Immediate_Offset (iword (&112))) *)
  0xa9087fff;       (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  0xa9097fff;       (* arm_STP XZR XZR SP (Immediate_Offset (iword (&144))) *)
  0xa90a7fff;       (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  0xf9005bff;       (* arm_STR XZR SP (Immediate_Offset (word 176)) *)
  0xd2a0800a;       (* arm_MOVZ X10 (word 1024) 16 *)
  0xa90c2bff;       (* arm_STP XZR X10 SP (Immediate_Offset (iword (&192))) *)
  0xa90d7fff;       (* arm_STP XZR XZR SP (Immediate_Offset (iword (&208))) *)
  0xa90e7fff;       (* arm_STP XZR XZR SP (Immediate_Offset (iword (&224))) *)
  0xf9007bff;       (* arm_STR XZR SP (Immediate_Offset (word 240)) *)
  0xd2800255;       (* arm_MOV X21 (rvalue (word 18)) *)
  0xd2800036;       (* arm_MOV X22 (rvalue (word 1)) *)
  0x140001c3;       (* arm_B (word 1804) *)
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
  0x8a0e0140;       (* arm_AND X0 X10 X14 *)
  0x8a0f0161;       (* arm_AND X1 X11 X15 *)
  0x8b010009;       (* arm_ADD X9 X0 X1 *)
  0x8a100180;       (* arm_AND X0 X12 X16 *)
  0x8a1101a1;       (* arm_AND X1 X13 X17 *)
  0x8b010013;       (* arm_ADD X19 X0 X1 *)
  0xf94003e7;       (* arm_LDR X7 SP (Immediate_Offset (word 0)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000124;       (* arm_ADDS X4 X9 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94023e8;       (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000265;       (* arm_ADDS X5 X19 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xf94007e7;       (* arm_LDR X7 SP (Immediate_Offset (word 8)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0103e6;       (* arm_ADC X6 XZR X1 *)
  0xf94027e8;       (* arm_LDR X8 SP (Immediate_Offset (word 72)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0x93c4ec44;       (* arm_EXTR X4 X2 X4 59 *)
  0xf90003e4;       (* arm_STR X4 SP (Immediate_Offset (word 0)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a0103e4;       (* arm_ADC X4 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0x93c5ec65;       (* arm_EXTR X5 X3 X5 59 *)
  0xf90023e5;       (* arm_STR X5 SP (Immediate_Offset (word 64)) *)
  0xf9400be7;       (* arm_LDR X7 SP (Immediate_Offset (word 16)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0103e5;       (* arm_ADC X5 XZR X1 *)
  0xf9402be8;       (* arm_LDR X8 SP (Immediate_Offset (word 80)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0100a5;       (* arm_ADC X5 X5 X1 *)
  0x93c2ecc2;       (* arm_EXTR X2 X6 X2 59 *)
  0xf90007e2;       (* arm_STR X2 SP (Immediate_Offset (word 8)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0x93c3ec83;       (* arm_EXTR X3 X4 X3 59 *)
  0xf90027e3;       (* arm_STR X3 SP (Immediate_Offset (word 72)) *)
  0xf9400fe7;       (* arm_LDR X7 SP (Immediate_Offset (word 24)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xf9402fe8;       (* arm_LDR X8 SP (Immediate_Offset (word 88)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0x93c6eca6;       (* arm_EXTR X6 X5 X6 59 *)
  0xf9000be6;       (* arm_STR X6 SP (Immediate_Offset (word 16)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0103e6;       (* arm_ADC X6 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0x93c4ec44;       (* arm_EXTR X4 X2 X4 59 *)
  0xf9002be4;       (* arm_STR X4 SP (Immediate_Offset (word 80)) *)
  0xf94013e7;       (* arm_LDR X7 SP (Immediate_Offset (word 32)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a0103e4;       (* arm_ADC X4 XZR X1 *)
  0xf94033e8;       (* arm_LDR X8 SP (Immediate_Offset (word 96)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0x93c5ec65;       (* arm_EXTR X5 X3 X5 59 *)
  0xf9000fe5;       (* arm_STR X5 SP (Immediate_Offset (word 24)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0103e5;       (* arm_ADC X5 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0100a5;       (* arm_ADC X5 X5 X1 *)
  0x93c2ecc2;       (* arm_EXTR X2 X6 X2 59 *)
  0xf9002fe2;       (* arm_STR X2 SP (Immediate_Offset (word 88)) *)
  0xf94017e7;       (* arm_LDR X7 SP (Immediate_Offset (word 40)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94037e8;       (* arm_LDR X8 SP (Immediate_Offset (word 104)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0x93c3ec83;       (* arm_EXTR X3 X4 X3 59 *)
  0xf90013e3;       (* arm_STR X3 SP (Immediate_Offset (word 32)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0x93c6eca6;       (* arm_EXTR X6 X5 X6 59 *)
  0xf90033e6;       (* arm_STR X6 SP (Immediate_Offset (word 96)) *)
  0xf9401be7;       (* arm_LDR X7 SP (Immediate_Offset (word 48)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0xf9401ff7;       (* arm_LDR X23 SP (Immediate_Offset (word 56)) *)
  0xca0e02e6;       (* arm_EOR X6 X23 X14 *)
  0x8a0a00c6;       (* arm_AND X6 X6 X10 *)
  0xcb0603e6;       (* arm_NEG X6 X6 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9403be8;       (* arm_LDR X8 SP (Immediate_Offset (word 112)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0xf9403ff8;       (* arm_LDR X24 SP (Immediate_Offset (word 120)) *)
  0xca0f0300;       (* arm_EOR X0 X24 X15 *)
  0x8a0b0000;       (* arm_AND X0 X0 X11 *)
  0xcb0000c6;       (* arm_SUB X6 X6 X0 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0x93c4ec44;       (* arm_EXTR X4 X2 X4 59 *)
  0xf90017e4;       (* arm_STR X4 SP (Immediate_Offset (word 40)) *)
  0x93c2ecc2;       (* arm_EXTR X2 X6 X2 59 *)
  0xf9001be2;       (* arm_STR X2 SP (Immediate_Offset (word 48)) *)
  0x937bfcc6;       (* arm_ASR X6 X6 59 *)
  0xf9001fe6;       (* arm_STR X6 SP (Immediate_Offset (word 56)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0xca1002e4;       (* arm_EOR X4 X23 X16 *)
  0x8a0c0084;       (* arm_AND X4 X4 X12 *)
  0xcb0403e4;       (* arm_NEG X4 X4 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0xca110300;       (* arm_EOR X0 X24 X17 *)
  0x8a0d0000;       (* arm_AND X0 X0 X13 *)
  0xcb000084;       (* arm_SUB X4 X4 X0 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0x93c5ec65;       (* arm_EXTR X5 X3 X5 59 *)
  0xf90037e5;       (* arm_STR X5 SP (Immediate_Offset (word 104)) *)
  0x93c3ec83;       (* arm_EXTR X3 X4 X3 59 *)
  0xf9003be3;       (* arm_STR X3 SP (Immediate_Offset (word 112)) *)
  0x937bfc84;       (* arm_ASR X4 X4 59 *)
  0xf9003fe4;       (* arm_STR X4 SP (Immediate_Offset (word 120)) *)
  0xf94043e7;       (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000124;       (* arm_ADDS X4 X9 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94063e8;       (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0xf90043e4;       (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000265;       (* arm_ADDS X5 X19 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0xf90063e5;       (* arm_STR X5 SP (Immediate_Offset (word 192)) *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xf94047e7;       (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0103e6;       (* arm_ADC X6 XZR X1 *)
  0xf94067e8;       (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0xf90047e2;       (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a0103e4;       (* arm_ADC X4 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0xf90067e3;       (* arm_STR X3 SP (Immediate_Offset (word 200)) *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xf9404be7;       (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0103e5;       (* arm_ADC X5 XZR X1 *)
  0xf9406be8;       (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0xf9004be6;       (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  0x9a0100a5;       (* arm_ADC X5 X5 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0xf9006be4;       (* arm_STR X4 SP (Immediate_Offset (word 208)) *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xf9404fe7;       (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xf9406fe8;       (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0xf9004fe5;       (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0103e6;       (* arm_ADC X6 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0xf9006fe2;       (* arm_STR X2 SP (Immediate_Offset (word 216)) *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf94053e7;       (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a0103e4;       (* arm_ADC X4 XZR X1 *)
  0xf94073e8;       (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0xf90053e3;       (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0103e5;       (* arm_ADC X5 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0xf90073e6;       (* arm_STR X6 SP (Immediate_Offset (word 224)) *)
  0x9a0100a5;       (* arm_ADC X5 X5 X1 *)
  0xf94057e7;       (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94077e8;       (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0xf90057e4;       (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0xf90077e5;       (* arm_STR X5 SP (Immediate_Offset (word 232)) *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xf9405be7;       (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x8a0a01c6;       (* arm_AND X6 X14 X10 *)
  0xcb0603e6;       (* arm_NEG X6 X6 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9407be8;       (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x8a0b01e0;       (* arm_AND X0 X15 X11 *)
  0xcb0000c6;       (* arm_SUB X6 X6 X0 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0xf9005be2;       (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9005fe6;       (* arm_STR X6 SP (Immediate_Offset (word 184)) *)
  0xca1000e1;       (* arm_EOR X1 X7 X16 *)
  0x8a0c0204;       (* arm_AND X4 X16 X12 *)
  0xcb0403e4;       (* arm_NEG X4 X4 *)
  0x9b0c7c20;       (* arm_MUL X0 X1 X12 *)
  0x9bcc7c21;       (* arm_UMULH X1 X1 X12 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xca110101;       (* arm_EOR X1 X8 X17 *)
  0x8a0d0220;       (* arm_AND X0 X17 X13 *)
  0xcb000084;       (* arm_SUB X4 X4 X0 *)
  0x9b0d7c20;       (* arm_MUL X0 X1 X13 *)
  0x9bcd7c21;       (* arm_UMULH X1 X1 X13 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0xf9007be3;       (* arm_STR X3 SP (Immediate_Offset (word 240)) *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xf9007fe4;       (* arm_STR X4 SP (Immediate_Offset (word 248)) *)
  0xa94807e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  0xa9490fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  0xa94a17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  0xa94b1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&176))) *)
  0x937ffce8;       (* arm_ASR X8 X7 63 *)
  0xd360fc09;       (* arm_LSR X9 X0 32 *)
  0xeb008063;       (* arm_SUBS X3 X3 (Shiftedreg X0 LSL 32) *)
  0xfa090084;       (* arm_SBCS X4 X4 X9 *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xab0000e7;       (* arm_ADDS X7 X7 X0 *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x937ffd09;       (* arm_ASR X9 X8 63 *)
  0x8b08812a;       (* arm_ADD X10 X9 (Shiftedreg X8 LSL 32) *)
  0xab080021;       (* arm_ADDS X1 X1 X8 *)
  0xba090042;       (* arm_ADCS X2 X2 X9 *)
  0xba090063;       (* arm_ADCS X3 X3 X9 *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0xba0900c6;       (* arm_ADCS X6 X6 X9 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xa9080be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  0xa90913e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  0xa90a1be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  0xf9005be7;       (* arm_STR X7 SP (Immediate_Offset (word 176)) *)
  0xa94c07e0;       (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  0xa94d0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&208))) *)
  0xa94e17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  0xa94f1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&240))) *)
  0x937ffce8;       (* arm_ASR X8 X7 63 *)
  0xd360fc09;       (* arm_LSR X9 X0 32 *)
  0xeb008063;       (* arm_SUBS X3 X3 (Shiftedreg X0 LSL 32) *)
  0xfa090084;       (* arm_SBCS X4 X4 X9 *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xab0000e7;       (* arm_ADDS X7 X7 X0 *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x937ffd09;       (* arm_ASR X9 X8 63 *)
  0x8b08812a;       (* arm_ADD X10 X9 (Shiftedreg X8 LSL 32) *)
  0xab080021;       (* arm_ADDS X1 X1 X8 *)
  0xba090042;       (* arm_ADCS X2 X2 X9 *)
  0xba090063;       (* arm_ADCS X3 X3 X9 *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0xba0900c6;       (* arm_ADCS X6 X6 X9 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xa90c0be1;       (* arm_STP X1 X2 SP (Immediate_Offset (iword (&192))) *)
  0xa90d13e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  0xa90e1be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  0xf9007be7;       (* arm_STR X7 SP (Immediate_Offset (word 240)) *)
  0xaa1603e1;       (* arm_MOV X1 X22 *)
  0xf94003e2;       (* arm_LDR X2 SP (Immediate_Offset (word 0)) *)
  0xf94023e3;       (* arm_LDR X3 SP (Immediate_Offset (word 64)) *)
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
  0xf10006b5;       (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  0x54ff7b81;       (* arm_BNE (word 2092912) *)
  0xf94003e0;       (* arm_LDR X0 SP (Immediate_Offset (word 0)) *)
  0xf94023e1;       (* arm_LDR X1 SP (Immediate_Offset (word 64)) *)
  0x9b0a7c00;       (* arm_MUL X0 X0 X10 *)
  0x9b0b0021;       (* arm_MADD X1 X1 X11 X0 *)
  0x937ffc20;       (* arm_ASR X0 X1 63 *)
  0xeb1f015f;       (* arm_CMP X10 XZR *)
  0xda9f53ee;       (* arm_CSETM X14 Condition_MI *)
  0xda8a554a;       (* arm_CNEG X10 X10 Condition_MI *)
  0xca0001ce;       (* arm_EOR X14 X14 X0 *)
  0xeb1f017f;       (* arm_CMP X11 XZR *)
  0xda9f53ef;       (* arm_CSETM X15 Condition_MI *)
  0xda8b556b;       (* arm_CNEG X11 X11 Condition_MI *)
  0xca0001ef;       (* arm_EOR X15 X15 X0 *)
  0xeb1f019f;       (* arm_CMP X12 XZR *)
  0xda9f53f0;       (* arm_CSETM X16 Condition_MI *)
  0xda8c558c;       (* arm_CNEG X12 X12 Condition_MI *)
  0xca000210;       (* arm_EOR X16 X16 X0 *)
  0xeb1f01bf;       (* arm_CMP X13 XZR *)
  0xda9f53f1;       (* arm_CSETM X17 Condition_MI *)
  0xda8d55ad;       (* arm_CNEG X13 X13 Condition_MI *)
  0xca000231;       (* arm_EOR X17 X17 X0 *)
  0x8a0e0140;       (* arm_AND X0 X10 X14 *)
  0x8a0f0161;       (* arm_AND X1 X11 X15 *)
  0x8b010009;       (* arm_ADD X9 X0 X1 *)
  0xf94043e7;       (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000124;       (* arm_ADDS X4 X9 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94063e8;       (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0xf90043e4;       (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xf94047e7;       (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0103e6;       (* arm_ADC X6 XZR X1 *)
  0xf94067e8;       (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0xf90047e2;       (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9404be7;       (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0x9a0103e5;       (* arm_ADC X5 XZR X1 *)
  0xf9406be8;       (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000c6;       (* arm_ADDS X6 X6 X0 *)
  0xf9004be6;       (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  0x9a0100a5;       (* arm_ADC X5 X5 X1 *)
  0xf9404fe7;       (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0x9a0103e3;       (* arm_ADC X3 XZR X1 *)
  0xf9406fe8;       (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab0000a5;       (* arm_ADDS X5 X5 X0 *)
  0xf9004fe5;       (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  0x9a010063;       (* arm_ADC X3 X3 X1 *)
  0xf94053e7;       (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0x9a0103e4;       (* arm_ADC X4 XZR X1 *)
  0xf94073e8;       (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000063;       (* arm_ADDS X3 X3 X0 *)
  0xf90053e3;       (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  0x9a010084;       (* arm_ADC X4 X4 X1 *)
  0xf94057e7;       (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0x9a0103e2;       (* arm_ADC X2 XZR X1 *)
  0xf94077e8;       (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000084;       (* arm_ADDS X4 X4 X0 *)
  0xf90057e4;       (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  0x9a010042;       (* arm_ADC X2 X2 X1 *)
  0xf9405be7;       (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  0xca0e00e1;       (* arm_EOR X1 X7 X14 *)
  0x8a0a01c6;       (* arm_AND X6 X14 X10 *)
  0xcb0603e6;       (* arm_NEG X6 X6 *)
  0x9b0a7c20;       (* arm_MUL X0 X1 X10 *)
  0x9bca7c21;       (* arm_UMULH X1 X1 X10 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9407be8;       (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  0xca0f0101;       (* arm_EOR X1 X8 X15 *)
  0x8a0b01e0;       (* arm_AND X0 X15 X11 *)
  0xcb0000c6;       (* arm_SUB X6 X6 X0 *)
  0x9b0b7c20;       (* arm_MUL X0 X1 X11 *)
  0x9bcb7c21;       (* arm_UMULH X1 X1 X11 *)
  0xab000042;       (* arm_ADDS X2 X2 X0 *)
  0xf9005be2;       (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  0x9a0100c6;       (* arm_ADC X6 X6 X1 *)
  0xf9005fe6;       (* arm_STR X6 SP (Immediate_Offset (word 184)) *)
  0xa94803ea;       (* arm_LDP X10 X0 SP (Immediate_Offset (iword (&128))) *)
  0xa9490be1;       (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  0xa94a13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  0xa94b1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  0x937ffcc7;       (* arm_ASR X7 X6 63 *)
  0xd360fd48;       (* arm_LSR X8 X10 32 *)
  0xeb0a8042;       (* arm_SUBS X2 X2 (Shiftedreg X10 LSL 32) *)
  0xfa080063;       (* arm_SBCS X3 X3 X8 *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xda1f00e7;       (* arm_SBC X7 X7 XZR *)
  0xab0a00c6;       (* arm_ADDS X6 X6 X10 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x937ffce8;       (* arm_ASR X8 X7 63 *)
  0x8b078109;       (* arm_ADD X9 X8 (Shiftedreg X7 LSL 32) *)
  0xab070000;       (* arm_ADDS X0 X0 X7 *)
  0xba080021;       (* arm_ADCS X1 X1 X8 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0xba090063;       (* arm_ADCS X3 X3 X9 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0xba0800a5;       (* arm_ADCS X5 X5 X8 *)
  0x9a0800c6;       (* arm_ADC X6 X6 X8 *)
  0x9280000a;       (* arm_MOVN X10 (word 0) 0 *)
  0x92c0002b;       (* arm_MOVN X11 (word 1) 32 *)
  0xeb0a000c;       (* arm_SUBS X12 X0 X10 *)
  0xfa0a002d;       (* arm_SBCS X13 X1 X10 *)
  0xfa0a004e;       (* arm_SBCS X14 X2 X10 *)
  0xfa0b006f;       (* arm_SBCS X15 X3 X11 *)
  0xfa0a0090;       (* arm_SBCS X16 X4 X10 *)
  0xfa0a00b1;       (* arm_SBCS X17 X5 X10 *)
  0xfa0a00c9;       (* arm_SBCS X9 X6 X10 *)
  0x9a8c3000;       (* arm_CSEL X0 X0 X12 Condition_CC *)
  0x9a8d3021;       (* arm_CSEL X1 X1 X13 Condition_CC *)
  0x9a8e3042;       (* arm_CSEL X2 X2 X14 Condition_CC *)
  0x9a8f3063;       (* arm_CSEL X3 X3 X15 Condition_CC *)
  0x9a903084;       (* arm_CSEL X4 X4 X16 Condition_CC *)
  0x9a9130a5;       (* arm_CSEL X5 X5 X17 Condition_CC *)
  0x9a8930c6;       (* arm_CSEL X6 X6 X9 Condition_CC *)
  0xa9000680;       (* arm_STP X0 X1 X20 (Immediate_Offset (iword (&0))) *)
  0xa9010e82;       (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&16))) *)
  0xa9021684;       (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&32))) *)
  0xf9001a86;       (* arm_STR X6 X20 (Immediate_Offset (word 48)) *)
  0x910403ff;       (* arm_ADD SP SP (rvalue (word 256)) *)
  0xa8c163f7;       (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c15bf5;       (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_INV_P448_EXEC = ARM_MK_EXEC_RULE bignum_inv_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Do the main proof for the core that is sometimes inlined elsewhere        *)
(* ------------------------------------------------------------------------- *)

let CORE_INV_P448_EXEC =
    ARM_MK_EXEC_RULE
     ((GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC TRIM_LIST_CONV)
      `TRIM_LIST (16,20) bignum_inv_p448_mc`);;

(* ------------------------------------------------------------------------- *)
(* A localized form of the word_divstep59 proof, almost identical            *)
(* except for the context and the lack of store back to memory.              *)
(* ------------------------------------------------------------------------- *)

let lemma1,lemma2 = (CONJ_PAIR o prove)
 (`(--(&2 pow 20) <= h /\ h < &2 pow 20 /\ &0 <= l /\ l < &2 pow 43
    ==> word_ishr (iword(&2 pow 43 * h + l):int64) 43 = iword h) /\
   (--(&2 pow 20) <= h /\ h < &2 pow 20 /\ &0 <= l /\ l < &2 pow 42
    ==> word_ishr (iword(&2 pow 42 * h + l):int64) 42 = iword h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `l:int` THEN ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let INT_DIV2_LINEAR = prove
 (`!k b. (&2 * k + b) div &2 = k + b div &2`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ]);;

let INT_ODD_DIV2_SUB1 = prove
 (`!x:int. x rem &2 = &1 ==> x = &2 * (x - &1) div &2 + &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x - &1) div &2 = x div &2` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let IVAL_IWORD_64 = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63 ==> ival(iword x:int64) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  ASM_REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let WORD_ISHR_1_IWORD = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63
       ==> word_ishr (iword x:int64) 1 = iword(x div &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr; INT_POW_1] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let WORD_ISHR_63_IWORD = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63
       ==> word_ishr (iword x:int64) 63 = iword(if x < &0 then -- &1 else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `ival(iword x:int64) = x` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THENL
   [EXISTS_TAC `x + (&2:int) pow 63`; EXISTS_TAC `x:int`] THEN
  ASM_INT_ARITH_TAC);;

let WORD_AND_1_IWORD = prove
 (`!x. val(word_and (iword x:int64) (word 1)) = 0 <=> ~(x rem &2 = &1)`,
  REWRITE_TAC[WORD_AND_1_BITVAL; VAL_WORD_BITVAL; BITVAL_EQ_0; BIT_LSB_IWORD]);;

let WORD_XOR_SIGNMASK_IWORD = prove
 (`!h b. word_xor (iword h:int64) (iword(if b then -- &1 else &0)) =
         iword(if b then --h - &1 else h)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword h:int64`,`x:int64`) THEN GEN_TAC THEN
  CONV_TAC WORD_BLAST);;

let divstep_fvec = define
 `divstep_fvec n (d,f,g) =
    divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$2`;;

let divstep_gvec = define
 `divstep_gvec n (d,f,g) =
    divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$2`;;

let divstep_dvec = define
 `divstep_dvec n (d,f,g) =
  divstep_d n (d,f rem &2 pow 20,g rem &2 pow 20)`;;

let DIVSTEP_DVEC_BOUND = prove
 (`!n d f g. abs(divstep_dvec n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[divstep_dvec] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let DIVSTEP_FVEC_PARITY = prove
 (`!n d f g.
        n <= 20
        ==> divstep_fvec n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_fvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_GVEC_PARITY = prove
 (`!n d f g.
        n <= 20
        ==> divstep_gvec n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_gvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_DVEC = prove
 (`(!d f g. divstep_dvec 0 (d,f,g) = d) /\
   (!n t. n <= 20
          ==> divstep_dvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then &2 - divstep_dvec n t else &2 + divstep_dvec n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_dvec; DIVSTEP_D] THEN
  SIMP_TAC[DIVSTEP_GVEC_PARITY]);;

let DIVSTEP_FVEC = prove
 (`(!d f g. divstep_fvec 0 (d,f,g) = f rem &2 pow 20 - &2 pow 41) /\
   (!n t. n <= 20
          ==> divstep_fvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then divstep_gvec n t else divstep_fvec n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_fvec; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[divstep_dvec; divstep_gvec] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 41 - n = (41 - SUC n) + 1`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_GVEC = prove
 (`(!d f g. divstep_gvec 0 (d,f,g) = g rem &2 pow 20 - &2 pow 62) /\
   (!n t. n <= 20
          ==> divstep_gvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then (divstep_gvec n t - divstep_fvec n t) div &2
              else (divstep_gvec n t +
                    divstep_gvec n t rem &2 * divstep_fvec n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_gvec; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM divstep_gvec] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[divstep_dvec; divstep_fvec; divstep_gvec] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 41 - n = 1 + (41 - SUC n)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 62 - n = 1 + (62 - SUC n)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) - (x' - &2 * y' - &2 * z'):int =
    (x - x') + &2 * ((y' + z') - (y + z))`] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) + b * (x' - &2 * y' - &2 * z'):int =
    (x + b * x') + &2 * --(b * (y' + z') + (y + z))`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_FGVEC_PACK = prove
 (`!d f g. word_or (word_and (iword f) (word 1048575))
                   (word 18446741874686296064):int64 =
           iword(divstep_fvec 0 (d,f,g)) /\
           word_or (word_and (iword g) (word 1048575))
                   (word 13835058055282163712):int64 =
           iword(divstep_gvec 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC;
              DIVSTEP_F; DIVSTEP_G; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  W(MP_TAC o PART_MATCH (rand o rand) WORD_ADD_OR o lhand o snd) THEN
  (ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  REWRITE_TAC[INT_SUB] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[IWORD_INT_ADD] THEN
  CONV_TAC WORD_REDUCE_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_AND_MASK_WORD; GSYM(NUM_REDUCE_CONV `2 EXP 20 - 1`)] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC INT_EQ_IMP_CONG THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
  EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN REWRITE_TAC[VAL_IWORD_CONG] THEN
  REWRITE_TAC[DIMINDEX_64; GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let DIVSTEP_FVEC_BOUNDS,DIVSTEP_GVEC_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 20
        ==> --(&2 pow 62) <= divstep_fvec n (d,f,g) /\
            divstep_fvec n (d,f,g) < &2 pow 62) /\
   (!n d f g.
        n <= 20
        ==> --(&2 pow 62) <= divstep_gvec n (d,f,g) /\
            divstep_gvec n (d,f,g) < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[divstep_dvec] THEN INDUCT_TAC THENL
   [REWRITE_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP
     (ARITH_RULE `SUC n <= 20 ==> n <= 20`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC] THEN STRIP_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ;  INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `divstep_gvec n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The code keeps c = (d - 1) / 2 instead of d, and floor(fuv / 2) instead   *)
(* of fuv, which makes the divstep a little shorter. These are cvec and hvec *)
(* here, with the obvious recurrences when d (and for gvec also f) is odd.   *)
(* ------------------------------------------------------------------------- *)

let divstep_cvec = define
 `divstep_cvec n (d,f,g) = (divstep_dvec n (d,f,g) - &1) div &2`;;

let divstep_hvec = define
 `divstep_hvec n (d,f,g) = divstep_fvec n (d,f,g) div &2`;;

let DIVSTEP_DVEC_ODD = prove
 (`!n d f g. d rem &2 = &1 ==> divstep_dvec n (d,f,g) rem &2 = &1`,
  SIMP_TAC[divstep_dvec; DIVSTEP_D_PARITY]);;

let DIVSTEP_FVEC_ODD = prove
 (`!n d f g. n <= 20 /\ f rem &2 = &1 ==> divstep_fvec n (d,f,g) rem &2 = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_FVEC_PARITY] THEN
  MATCH_MP_TAC DIVSTEP_F_ODD THEN
  MP_TAC(SPECL [`f:int`; `&2:int`; `20`; `1`] INT_REM_REM_POW_MIN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_POW_1]);;

let DIVSTEP_DVEC_CVEC = prove
 (`!n d f g. d rem &2 = &1
             ==> divstep_dvec n (d,f,g) = &2 * divstep_cvec n (d,f,g) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cvec] THEN
  MATCH_MP_TAC INT_ODD_DIV2_SUB1 THEN ASM_SIMP_TAC[DIVSTEP_DVEC_ODD]);;

let DIVSTEP_CVEC = prove
 (`(!d f g. divstep_cvec 0 (d,f,g) = (d - &1) div &2) /\
   (!n d f g.
        n <= 20 /\ d rem &2 = &1
        ==> divstep_cvec (SUC n) (d,f,g) =
            if divstep_cvec n (d,f,g) >= &0 /\
               divstep_gvec n (d,f,g) rem &2 = &1
            then --(divstep_cvec n (d,f,g))
            else divstep_cvec n (d,f,g) + &1)`,
  CONJ_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`SUC n`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_SIMP_TAC[DIVSTEP_DVEC] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_HVEC = prove
 (`(!d f g. divstep_hvec 0 (d,f,g) = (f rem &2 pow 20 - &2 pow 41) div &2) /\
   (!n d f g.
        n <= 20 /\ d rem &2 = &1
        ==> divstep_hvec (SUC n) (d,f,g) =
            if divstep_cvec n (d,f,g) >= &0 /\
               divstep_gvec n (d,f,g) rem &2 = &1
            then divstep_gvec n (d,f,g) div &2
            else divstep_hvec n (d,f,g))`,
  CONJ_TAC THENL [REWRITE_TAC[divstep_hvec; DIVSTEP_FVEC]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[divstep_hvec; DIVSTEP_FVEC] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let DIVSTEP_GVEC_H = prove
 (`!n d f g.
        n <= 20 /\ d rem &2 = &1 /\ f rem &2 = &1
        ==> divstep_gvec (SUC n) (d,f,g) =
            divstep_gvec n (d,f,g) div &2 -
            (if divstep_gvec n (d,f,g) rem &2 = &1
             then if divstep_cvec n (d,f,g) < &0
                  then --(divstep_hvec n (d,f,g)) - &1
                  else divstep_hvec n (d,f,g)
             else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC; divstep_hvec] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`divstep_cvec n (d,f,g)`,`c:int`) THEN
  SPEC_TAC(`divstep_dvec n (d,f,g)`,`e:int`) THEN
  SPEC_TAC(`divstep_fvec n (d,f,g)`,`x:int`) THEN
  SPEC_TAC(`divstep_gvec n (d,f,g)`,`y:int`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> ~(c:int < &0)`] THEN
  MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y - x:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y + x:int`; `&2:int`] INT_DIVISION) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `y:int` INT_REM_2_CASES) THEN
  ASM_CASES_TAC `c:int < &0` THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_ADD_RID] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN INT_ARITH_TAC);;

let DIVSTEP_CVEC_BOUND = prove
 (`!n d f g. d rem &2 = &1
             ==> &2 * abs(divstep_cvec n (d,f,g)) <= abs(d) + &2 * &n + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_BOUND) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_HGVEC_PACK = prove
 (`!d f g. word_or (word_subword (iword f:int64) (1,19))
                   (word 18446742974197923840):int64 =
           iword(divstep_hvec 0 (d,f,g)) /\
           word_or (word_and (iword g) (word 1048575))
                   (word 13835058055282163712):int64 =
           iword(divstep_gvec 0 (d,f,g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIVSTEP_FGVEC_PACK] THEN
  REWRITE_TAC[divstep_hvec] THEN
  W(MP_TAC o PART_MATCH (rand o rand) WORD_ISHR_1_IWORD o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIVSTEP_FVEC] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM DIVSTEP_FGVEC_PACK] THEN CONV_TAC WORD_BLAST);;

let DIVSTEP_CVEC_PACK = prove
 (`!d f g. abs(d) < &2 pow 62 /\ d rem &2 = &1
           ==> word_ishr (iword d) 1:int64 = iword(divstep_cvec 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_1_IWORD o lhand o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
  MP_TAC(SPECL [`d:int`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let WORD_DIVSTEP_D_RECOVER = prove
 (`!n d f g.
        d rem &2 = &1
        ==> word_add (word_add (iword((divstep_d n (d,f,g) - &1) div &2))
                               (iword((divstep_d n (d,f,g) - &1) div &2)))
                     (word 1):int64 =
            iword(divstep_d n (d,f,g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `divstep_d n (d,f,g)` INT_ODD_DIV2_SUB1) THEN
  ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SPEC_TAC(`(divstep_d n (d,f,g) - &1) div &2`,`y:int`) THEN GEN_TAC THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_MUL; GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword y:int64`,`x:int64`) THEN GEN_TAC THEN
  CONV_TAC WORD_RULE);;

let PACKED_DIVSTEP_TAC n s =
  let s' = s + 8 in
  let k = mk_small_numeral(n-1) in
  let tm_c = subst [k,`k:num`] `divstep_cvec k (d,f,g)`
  and tm_g = subst [k,`k:num`] `divstep_gvec k (d,f,g)` in
  ARM_STEPS_TAC CORE_INV_P448_EXEC (s--s') THEN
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

let RENAME_DFG_TAC d0 f0 g0 =
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  SPEC_TAC(`f:int`,f0) THEN
  SPEC_TAC(`g:int`,g0) THEN
  SPEC_TAC(`d:int`,d0) THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X1 s = iword((a - &1) div &2) ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X2 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X3 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th));;

let DIVSTEP_MAT_UNPACK_20 = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_fvec 20 (d,f,g)):int64)
                            (word 1048576))
                  (21,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_fvec 20 (d,f,g))) (word 2199024304128))
             42:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2)) /\
   word_sxfrom 20
    (word_subword (word_add (iword(divstep_gvec 20 (d,f,g)):int64)
                            (word 1048576))
                  (21,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$2$1)) /\
   word_ishr (word_add (iword (divstep_gvec 20 (d,f,g))) (word 2199024304128))
             42:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$2$2))`,
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `21`] WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_RULE `word_add (iword x) (word y) = iword(x + &y)`] THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 22 * (l - &2 pow 21 * m - &2 pow 42 * h + z):int =
    &2 pow 64 * --h + &2 pow 43 * --m + &2 pow 22 * (l + z)`] THEN
  REWRITE_TAC[INT_ARITH
   `l - &2 pow 21 * m - &2 pow 42 * h + z:int =
    &2 pow 42 * --h + &2 pow 21 * --m + (l + z)`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC lemma1 ORELSE MATCH_MP_TAC lemma2) THEN
  MP_TAC(SPECL [`20`; `(d:int,f rem &2 pow 20,g rem &2 pow 20)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `20`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `20`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let DIVSTEP_MAT_UNPACK_19 = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_fvec 19 (d,f,g)):int64)
                            (word 1048576))
                  (22,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword(divstep_fvec 19 (d,f,g)):int64)
                       (word 2199024304128)) 43:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2)) /\
   word_sxfrom 20
    (word_subword (word_add (iword(divstep_gvec 19 (d,f,g)):int64)
                            (word 1048576))
                  (22,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$2$1)) /\
   word_ishr (word_add (iword(divstep_gvec 19 (d,f,g)):int64)
                       (word 2199024304128)) 43:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$2$2))`,
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `21`] WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_RULE `word_add (iword x) (word y) = iword(x + &y)`] THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 21 * (l - &2 pow 22 * m - &2 pow 43 * h + z):int =
    &2 pow 64 * --h + &2 pow 43 * --m + &2 pow 21 * (l + z)`] THEN
  REWRITE_TAC[INT_ARITH
   `l - &2 pow 22 * m - &2 pow 43 * h + z:int =
    &2 pow 43 * --h + &2 pow 22 * --m + (l + z)`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC lemma1 THEN
  MP_TAC(SPECL [`19`; `(d:int,f rem &2 pow 20,g rem &2 pow 20)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `19`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `19`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let DIVSTEP_HVEC_FVEC_UNPACK = prove
 (`!n d f g.
     n <= 20
     ==> word_add (iword(divstep_hvec n (d,f,g))) (word 524288):int64 =
         word_ishr (word_add (iword(divstep_fvec n (d,f,g))) (word 1048576))
                   1 /\
         word_add (iword(divstep_hvec n (d,f,g))) (word 1099512152064):int64 =
         word_ishr (word_add (iword(divstep_fvec n (d,f,g)))
                             (word 2199024304128)) 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FVEC_BOUNDS) THEN
  ASM_REWRITE_TAC[divstep_hvec] THEN
  SPEC_TAC(`divstep_fvec n (d,f,g)`,`x:int`) THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_1_IWORD o rand o snd) THEN
  (ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[INT_ARITH `x + &1048576:int = &2 * &524288 + x`;
              INT_ARITH `x + &2199024304128:int = &2 * &1099512152064 + x`] THEN
  REWRITE_TAC[INT_DIV2_LINEAR] THEN INT_ARITH_TAC);;

let DIVSTEP_MAT_UNPACK_20H = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_hvec 20 (d,f,g)):int64)
                            (word 524288))
                  (20,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_hvec 20 (d,f,g)))
                       (word 1099512152064)) 41:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2))`,
  SIMP_TAC[DIVSTEP_HVEC_FVEC_UNPACK; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[WORD_BLAST
   `word_sxfrom 20 (word_subword (word_ishr (y:int64) 1) (20,21)):int64 =
    word_sxfrom 20 (word_subword y (21,21))`;
   WORD_BLAST `word_ishr (word_ishr (y:int64) 1) 41 = word_ishr y 42`] THEN
  REWRITE_TAC[DIVSTEP_MAT_UNPACK_20]);;

let DIVSTEP_MAT_UNPACK_19H = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_hvec 19 (d,f,g)):int64)
                            (word 524288))
                  (21,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_hvec 19 (d,f,g)))
                       (word 1099512152064)) 42:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2))`,
  SIMP_TAC[DIVSTEP_HVEC_FVEC_UNPACK; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[WORD_BLAST
   `word_sxfrom 20 (word_subword (word_ishr (y:int64) 1) (21,21)):int64 =
    word_sxfrom 20 (word_subword y (22,21))`;
   WORD_BLAST `word_ishr (word_ishr (y:int64) 1) 42 = word_ishr y 43`] THEN
  REWRITE_TAC[DIVSTEP_MAT_UNPACK_19]);;

let LOCAL_WORD_DIVSTEP59_CORRECT = prove
 (`!d f g pc.
       ensures arm
        (\s. aligned_bytes_loaded s (word pc)
                 (TRIM_LIST (16,20) bignum_inv_p448_mc) /\
             read PC s = word(pc + 0x7b8) /\
             read X1 s = d /\
             read X2 s = f /\
             read X3 s = g)
        (\s. read PC s = word(pc + 0x112c) /\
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
    ARM_QUICKSIM_TAC CORE_INV_P448_EXEC [`read X0 s = x`] (1--605)] THEN

  (*** The conversion of d, the extraction constant and the first packing ***)

  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--7) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC DIVSTEP_CVEC_PACK THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN

  (*** The first block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n-1)) (1--20) THEN

  (*** The unpacking of the first block ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (188--195) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of first update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (196--203) THEN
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

  ARM_STEPS_TAC CORE_INV_P448_EXEC (204--207) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The second block of 20 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+199)) (1--20) THEN

  (*** The unpacking of the second block ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (388--395) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_20H; DIVSTEP_MAT_UNPACK_20]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** Application of second update matrix to f and g ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (396--403) THEN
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

  ARM_STEPS_TAC CORE_INV_P448_EXEC (404--407) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIVSTEP_HGVEC_PACK]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `iword(divstep_cvec 0 (d,f,g)):int64` o
    MATCH_MP(MESON[] `read X1 s = a ==> !x. a = x ==> read X1 s = x`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; DISCH_TAC] THEN

  (*** The first 10 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+399)) (1--10) THEN

  (*** The interspersed matrix multiplication ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (498--505) THEN

  (*** The final 9 of the third block of 19 divsteps ***)

  MAP_EVERY (fun n -> PACKED_DIVSTEP_TAC n (9*n+407)) (11--19) THEN

  (*** The final unpacking is a little different as it's 19 not 20 ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (587--596) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [DIVSTEP_MAT_UNPACK_19H; DIVSTEP_MAT_UNPACK_19]) THEN
  RULE_ASSUM_TAC(SIMP_RULE
   [DIVSTEP_MAT_MOD; divstep_cvec; divstep_dvec; DIVSTEP_D_MOD;
    ARITH_LE; ARITH_LT]) THEN

  (*** The final matrix multiplication and recovery of d ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC (597--605) THEN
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


(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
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

let IWORD_CASES_ABS = prove
 (`!m. (if m < &0 then word_neg(iword m) else iword m) = iword(abs m)`,
  GEN_TAC THEN REWRITE_TAC[GSYM IWORD_INT_NEG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_INT_ARITH_TAC);;

let WORD_AND_ISHR_CASES = prove
 (`!x y:int64. word_and (word_ishr x 63) y =
               if ival x < &0 then y else word 0`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `x:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[MSB_IVAL] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_AND_MASK]);;

let TWOS_COMPLEMENT_512 = prove
 (`(&(bignum_of_wordlist[n0;n1;n2;n3;n4;n5;n6;n7]) == x) (mod (&2 pow 512))
   ==> --(&2 pow 448) <= x /\ x:int < &2 pow 448
       ==> ?b. n7 = word_neg(word(bitval b)) /\
               x = &(bignum_of_wordlist[n0;n1;n2;n3;n4;n5;n6]) -
                   &2 pow 448 * &(bitval b)`,
  REWRITE_TAC[ARITH_RULE `512 = 448 + 64`] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT_GEN)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ANTS_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(7,1)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `x:int < &0` THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [REWRITE_TAC[GSYM VAL_EQ]; CONV_TAC INT_ARITH] THEN
  ASM_REWRITE_TAC[VAL_WORD_MASK; DIMINDEX_64] THEN ARITH_TAC);;

let TWOS_COMPLEMENT_512_WEAK = prove
 (`(&(bignum_of_wordlist[n0;n1;n2;n3;n4;n5;n6;n7]) == x) (mod (&2 pow 512))
   ==> --(&2 pow 511) <= x /\ x:int < &2 pow 511
       ==> &(bignum_of_wordlist[n0;n1;n2;n3;n4;n5;n6;n7]) =
           x + &2 pow 512 * &(bitval(bit 63 n7))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] TWOS_COMPLEMENT)) THEN
  ASM_REWRITE_TAC[ARITH_EQ; NUM_REDUCE_CONV `512 - 1`] THEN
  ANTS_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV VAL_EXPAND_CONV) THEN
  SIMP_TAC[EXP; MULT_CLAUSES; INT_EQ_SUB_RADD]);;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the signed Montgomery reduction "amontred". The input  *)
(* t with |t| <= 2^508 is in 8 words x0..x7, and with w = val x0 we compute  *)
(* the 8-word y + 2^448 * h == (t + w * p_448) / 2^64 (mod 2^512). Then h is *)
(* 0, 1 or 2^64 - 1 (i.e. -1), and z == y + h * (2^224 + 1) (mod 2^448) is  *)
(* the final result, with 2^64 * z == t (mod p_448).                         *)
(* ------------------------------------------------------------------------- *)

let P448_MONTRED_LEMMA = prove
 (`!t:int w y h.
        abs(t) <= &2 pow 508 /\ w < 2 EXP 64 /\ y < 2 EXP 448 /\
        h < 2 EXP 64 /\
        (&2 pow 64 * (&y + &2 pow 448 * &h) == t + &w * &p_448)
        (mod (&2 pow 576))
        ==> (h = 0 \/ h = 1 \/ h = 2 EXP 64 - 1) /\
            !z. z < 2 EXP 448 /\
                (&z:int == &y + (if h = 2 EXP 64 - 1 then --(&1) else &h) *
                                (&2 pow 224 + &1)) (mod (&2 pow 448))
                ==> (&2 pow 64 * &z == t) (mod (&p_448))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent; p_448] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `&0:int <= &w /\ &0:int <= &y /\ &0:int <= &h`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[INT_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `k:int = &0 \/ k = &1` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `h = 0 \/ h = 1` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `h = 0 \/ h = 1 <=> h < 2`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN X_GEN_TAC `z:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:int`)) THEN
    (SUBGOAL_THEN `e:int = &0` SUBST_ALL_TAC THENL
      [ASM_INT_ARITH_TAC; ALL_TAC]) THENL
     [EXISTS_TAC `&w:int`; EXISTS_TAC `&w - (&2:int) pow 64`] THEN
    ASM_INT_ARITH_TAC;
    SUBGOAL_THEN `h = 18446744073709551615` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN X_GEN_TAC `z:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:int`)) THEN
    SUBGOAL_THEN `e:int = &0` SUBST_ALL_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `&w + (&2:int) pow 64` THEN ASM_INT_ARITH_TAC]);;

let VAL_WORD_SHL32_SPLIT = prove
 (`!x:int64. &(val(word_shl x 32)):real =
             &2 pow 32 * &(val x) - &2 pow 64 * &(val(word_ushr x 32))`,
  GEN_TAC THEN REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`; MOD_MULT2] THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 32`] DIVISION) THEN ARITH_TAC);;

let VAL_WORD_ISHR_63 = prove
 (`!x:int64. &(val(word_ishr x 63)):real =
             (&2 pow 64 - &1) * &(bitval(bit 63 x))`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_VAL_WORD_MASK; DIMINDEX_64]);;

let VAL_EQ_IMP_WORD = prove
 (`!(x:int64) n. val x = n ==> x = word n`,
  MESON_TAC[WORD_VAL]);;

(* ------------------------------------------------------------------------- *)
(* Tactic for each instance of the reduction. The goal should be of the form *)
(*   (&(bignum_of_wordlist[x0;..;x7]) == t) (mod (&2 pow 512))               *)
(*   ==> (&2 pow 64 * &(bignum_of_wordlist[z0;...;z6]) == t) (mod &p_448)    *)
(* with abs(t) <= &2 pow 508 in the assumptions, together with the          *)
(* accumulations of the subs/sbcs/sbc/adds/adc steps. The first argument is *)
(* the list [x1;x2;y2;...;y6] of words after the first carry chain, the     *)
(* second the top word h (t0 in the amontred macro) after it.               *)
(* ------------------------------------------------------------------------- *)

let AMONTRED_P448_TAC =
  let pat = `(&(bignum_of_wordlist xs_amontred):int == t_amontred)
             (mod (&2 pow 512))`
  and zpat = `(&2 pow 64 * &(bignum_of_wordlist zs_amontred):int ==
               t_amontred) (mod &p_448)` in
  let lookup v insts = try rev_assoc v insts with Failure _ -> v in
  let acc_sum th =
    match concl th with
      Comb(Comb(Const("=",_),
                Comb(Comb(Const("real_add",_),_),
                     Comb(Const("real_of_num",_),Comb(Const("val",_),z)))),_)
      when is_var z -> z
    | _ -> failwith "acc_sum" in
  let is_acc th = try is_var(acc_sum th) with Failure _ -> false in
  fun ys h (asl,w as gl) ->
    let cong = lhand w and zcong = rand w in
    let _,insts,_ = term_match [] pat cong
    and _,zinsts,_ = term_match [] zpat zcong in
    let t = lookup `t_amontred:int` insts
    and xs = dest_list(lookup `xs_amontred:int64 list` insts)
    and zs = dest_list(lookup `zs_amontred:int64 list` zinsts) in
    let x0 = hd xs in
    let y = mk_comb(`bignum_of_wordlist:int64 list->num`,ys)
    and hv = mk_comb(`val:int64->num`,h)
    and wv = mk_comb(`val:int64->num`,x0)
    and bnd = vsubst [t,`t_amontred:int`] `abs(t_amontred:int) <= &2 pow 508` in
    let mentions_z tm = exists (fun z -> free_in z tm) zs in
    let CHAIN_ASSUM_LIST ttac =
      ASSUM_LIST(fun ths ->
        ttac(filter (fun th -> is_acc th && not(mentions_z(concl th))) ths))
    and FOLD_ASSUM_LIST ttac =
      ASSUM_LIST(fun ths ->
        ttac(filter (fun th -> is_acc th && mem (acc_sum th) zs) ths)) in
    (DISCH_TAC THEN
     MP_TAC(SPECL [t; wv; y; hv] P448_MONTRED_LEMMA) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[VAL_BOUND_64] THEN CONJ_TAC THENL
        [BOUNDER_TAC[]; ALL_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o MATCH_MP TWOS_COMPLEMENT_512_WEAK o
         check (fun th -> concl th = cong)) THEN
       ANTS_TAC THENL
        [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = bnd)) THEN
         INT_ARITH_TAC;
         DISCH_THEN(SUBST1_TAC o MATCH_MP
          (INT_ARITH `a:int = t + b ==> t = a - b`))] THEN
       REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
       REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_448] THEN
       CHAIN_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
       REWRITE_TAC[VAL_WORD_SHL32_SPLIT; VAL_WORD_ISHR_63] THEN
       DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
       REAL_INTEGER_TAC;
       ALL_TAC] THEN
     DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT2 th) THEN
                          MP_TAC(CONJUNCT1 th)) THEN
     DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
      (fun th -> SUBST_ALL_TAC(MATCH_MP VAL_EQ_IMP_WORD th))) THEN
     CONJ_TAC THEN TRY(BOUNDER_TAC[] THEN NO_TAC) THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
     FOLD_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
     CONV_TAC(LAND_CONV(DEPTH_CONV WORD_NUM_RED_CONV)) THEN
     DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
     REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
     REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     REAL_INTEGER_TAC) gl;;
let CORE_INV_P448_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x13c4); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,0x13c4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                   (TRIM_LIST (16,20) bignum_inv_p448_mc) /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x13c4) /\
                  bignum_from_memory(z,7) s =
                  (if p_448 divides n then 0 else inverse_mod p_448 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,256)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Abbreviate the starting tuple for divstep ***)

  ABBREV_TAC `t:int#int#int = (&1,&p_448,&n rem &p_448)` THEN

  (*** Set up the main loop invariant ***)

  ENSURES_WHILE_UP_TAC `17` `pc + 0x7ac` `pc + 0x7ac`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(18 - i) /\
      read X22 s = iword(divstep_d (59 * i) t) /\
      (&(read (memory :> bytes(stackpointer,8 * 8)) s) ==
       divstep_f (59 * i) t) (mod (&2 pow 512)) /\
      (&(read (memory :> bytes(word_add stackpointer (word 64),8 * 8)) s) ==
       divstep_g (59 * i) t) (mod (&2 pow 512)) /\
      (&2 pow (5 * (18 - i)) * divstep_f (59 * i) t ==
       &n * &(read (memory :> bytes(word_add stackpointer (word 128),8 * 7)) s))
      (mod (&p_448)) /\
      (&2 pow (5 * (18 - i)) * divstep_g (59 * i) t ==
       &n * &(read (memory :> bytes(word_add stackpointer (word 192),8 * 7)) s))
      (mod (&p_448)) /\
     (p_448 divides n
      ==> p_448 divides
          read(memory :> bytes(word_add stackpointer (word 128),8 * 7)) s)`
  THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initial holding of the invariant ***)

    BIGNUM_TERMRANGE_TAC `7` `n:num` THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN
    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
     [9;10;12;13;15;16;18] (1--41) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; SUB_0] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; GSYM WORD_IWORD] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCARD_STATE_TAC "s41" THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM INT_OF_NUM_CLAUSES; p_448;
                GSYM INT_REM_EQ] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[DIVIDES_0] THEN
    ONCE_REWRITE_TAC[GSYM INT_MUL_REM] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[INT_REM_REM; INT_MUL_RID; GSYM p_448; INT_MUL_LID] THEN
    CONJ_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC; REWRITE_TAC[INT_MUL_SYM]] THEN
    REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 7`; `if n < p_448 then &n else &n - &p_448:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_448] THEN ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `carry_s18 <=> n < p_448` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
      EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_448;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "n" THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];

    (*** Main invariant proof ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `f:num` `read (memory :> bytes (stackpointer,8 * 8))` THEN
    GHOST_INTRO_TAC `g:num`
     `read (memory :> bytes (word_add stackpointer (word 64),8 * 8))` THEN
    GHOST_INTRO_TAC `u:num`
     `read (memory :> bytes (word_add stackpointer (word 128),8 * 7))` THEN
    GHOST_INTRO_TAC `v:num`
     `read (memory :> bytes (word_add stackpointer (word 192),8 * 7))` THEN
    REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
    MAP_EVERY (BIGNUM_TERMRANGE_TAC `8`) [`f:num`; `g:num`] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "f_"
     `read (memory :> bytes(stackpointer,8 * 8)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "g_"
     `read (memory :> bytes(word_add stackpointer (word 64),8 * 8)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "u_"
     `read (memory :> bytes(word_add stackpointer (word 128),8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "v_"
     `read (memory :> bytes(word_add stackpointer (word 192),8 * 7)) s0` THEN

    ARM_STEPS_TAC CORE_INV_P448_EXEC (1--3) THEN
    MP_TAC(SPECL
     [`iword (divstep_d (59 * i) t):int64`;
      `f_0:int64`; `g_0:int64`; `pc:num`]
     LOCAL_WORD_DIVSTEP59_CORRECT) THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s4" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN

    SUBGOAL_THEN `abs(divstep_d (59 * i) t) < &2 pow 62` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN W(MP_TAC o
       PART_MATCH (lhand o rand o lhand) DIVSTEP_D_BOUND o lhand o snd) THEN
      MATCH_MP_TAC(INT_ARITH
       `e:int < &59 * &17
        ==> abs(x - abs(&1)) <= &2 * e ==> x < &2 pow 62`) THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN ASM BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ival(iword(divstep_d (59 * i) t):int64) = divstep_d (59 * i) t`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN

    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[DIVSTEP_D_PARITY] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      TRANS_TAC EQ_TRANS `divstep_f (59 * i) t rem &2` THEN
      EXPAND_TAC "t" THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ];
        MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_448] THEN
        CONV_TAC INT_REDUCE_CONV] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
       `(z:int == y) (mod q)
        ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
                ==> (x == y) (mod p)`)) THEN
      EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
      EXPAND_TAC "f" THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
      REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
      REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      SIMP_TAC[VAL_BOUND_64; MOD_LT];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `divstep_d 59 (divstep_d (59 * i) t,ival(f_0:int64),ival(g_0:int64)) =
      divstep_d (59 * (i + 1)) t`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `59 * (i + 1) = 59 + 59 * i`] THEN
      REWRITE_TAC[DIVSTEP_DFG_ADD] THEN
      MATCH_MP_TAC DIVSTEP_D_CONGRUENCE THEN CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
       `(z:int == y) (mod q)
        ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
                ==> (x == y) (mod p)`)) THEN
      EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      (CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC]) THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
      REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
      REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
      SIMP_TAC[VAL_BOUND_64; MOD_LT];
      ALL_TAC] THEN

    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
    MAP_EVERY ABBREV_TAC
     [`mm = divstep_mat 59
             (divstep_d (59 * i) t,ival(f_0:int64),ival(g_0:int64))`;
      `m00 = (mm:int^2^2)$1$1`;
      `m01 = (mm:int^2^2)$1$2`;
      `m10 = (mm:int^2^2)$2$1`;
      `m11 = (mm:int^2^2)$2$2`] THEN
    STRIP_TAC THEN

    (*** The trivial fact that we loop back ***)

    ARM_STEPS_TAC CORE_INV_P448_EXEC (5--7) THEN
    SUBGOAL_THEN
     `word_sub (word (18 - i)) (word 1):int64 = word(18 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `18 - (i + 1) = (18 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 17 ==> 1 <= 18 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word(18 - (i + 1)):int64) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL
     [VAL_INT64_TAC `18 - (i + 1)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i < 17` THEN ARITH_TAC;
      ALL_TAC] THEN

    (*** Sign-magnitude breakdown of matrix entries ***)

    ARM_STEPS_TAC CORE_INV_P448_EXEC (8--19) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; COND_SWAP]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
    SUBGOAL_THEN
     `abs(m00:int) <= &2 pow 59 /\
      abs(m01:int) <= &2 pow 59 /\
      abs(m10:int) <= &2 pow 59 /\
      abs(m11:int) <= &2 pow 59`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m00"; "m01"; "m10"; "m11"; "mm"] THEN
      SIMP_TAC[INT_ABS_BOUNDS; DIVSTEP_MAT_BOUNDS; INT_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ival(iword m00:int64) = m00 /\
      ival(iword m01:int64) = m01 /\
      ival(iword m10:int64) = m10 /\
      ival(iword m11:int64) = m11`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
    THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[INT_ARITH
       `abs(m:int) <= &2 pow 59 ==> --(&2 pow 63) <= m /\ m < &2 pow 63`];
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

    SUBGOAL_THEN
     `abs(real_of_int m00) = &(val(iword(abs m00):int64)) /\
      abs(real_of_int m01) = &(val(iword(abs m01):int64)) /\
      abs(real_of_int m10) = &(val(iword(abs m10):int64)) /\
      abs(real_of_int m11) = &(val(iword(abs m11):int64))`
    STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN REPEAT CONJ_TAC THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
     REWRITE_TAC[INT_ABS_POS; DIMINDEX_64] THEN
     ASM_SIMP_TAC[INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 64`];
     ALL_TAC] THEN

    (*** Starting offset, common to both accumulations ***)

    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC [22;25] (20--25) THEN

    (*** Accumulation of new f and g (then keep 2 accumulations above) ***)

    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
     [28;30;31;34;36;37;39;41;42;44;46;47;
      50;52;53;56;58;59;63;65;66;68;70;71;
      76;78;79;82;84;85;89;91;92;94;96;97;
      102;104;105;108;110;111;115;117;118;120;122;123;
      128;130;131;134;136;137;141;143;144;146;148;149;
      154;156;157;160;162;163;167;169;170;172;174;175;
      184;186;187;193;194;196;197;208;210;211;215;216;218;219]
     (26--225) THEN

    MAP_EVERY ABBREV_TAC
     [`fup = bignum_of_wordlist
        [sum_s36;sum_s58;sum_s84;sum_s110;sum_s136;sum_s162;
         sum_s196;sum_s197]`;
      `gup = bignum_of_wordlist
        [sum_s46;sum_s70;sum_s96;sum_s122;sum_s148;sum_s174;
         sum_s218;sum_s219]`] THEN
    SUBGOAL_THEN
     `(&fup:int ==
       m00 * divstep_f (59 * i) t + m01 * divstep_g (59 * i) t)
      (mod (&2 pow 512)) /\
      (&gup:int ==
       m10 * divstep_f (59 * i) t + m11 * divstep_g (59 * i) t)
      (mod (&2 pow 512))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MAP_EVERY
       (SUBST1_TAC o C SPEC
         (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
       [`m00:int`; `m01:int`; `m10:int`; `m11:int`] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
      REPLICATE_TAC 2 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK] THEN
      REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
                  VAL_WORD_0; DIMINDEX_64] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `(&f == divstep_f (59 * i) t) (mod (&2 pow 512))` THEN
      UNDISCH_TAC `(&g == divstep_g (59 * i) t) (mod (&2 pow 512))` THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"; "t"] THEN
      (DISCH_THEN(MP_TAC o MATCH_MP TWOS_COMPLEMENT_512) THEN ANTS_TAC THENL
       [MATCH_MP_TAC DIVSTEP_G_BOUNDS THEN
        REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[INT_OF_NUM_REM; INT_ARITH `--(&m):int <= &n`] THEN
        REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `gtop:bool`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST1_TAC))] THEN
       DISCH_THEN(MP_TAC o MATCH_MP TWOS_COMPLEMENT_512) THEN ANTS_TAC THENL
       [MATCH_MP_TAC DIVSTEP_F_BOUNDS THEN
        REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
        REWRITE_TAC[INT_OF_NUM_REM; INT_ARITH `--(&m):int <= &n`] THEN
        REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `ftop:bool`
         (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST1_TAC))]) THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
      MAP_EVERY EXPAND_TAC ["fup"; "gup"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
      ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK; WORD_NOT_MASK] THEN
      REWRITE_TAC[COND_SWAP] THEN
      MAP_EVERY ASM_CASES_TAC [`ftop:bool`; `gtop:bool`] THEN
      ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_ASSUM_LIST(fun ths ->
        ASSUM_LIST(fun cths ->
           let tts = filter (is_ratconst o rand o concl)
                            (GEN_DECARRY_RULE cths ths) in
           REWRITE_TAC tts)) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[REAL_VAL_WORD_NEG; DIMINDEX_64] THEN
      REPEAT(COND_CASES_TAC THEN
        ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                        BITVAL_CLAUSES; DIMINDEX_64]) THEN
      REAL_INTEGER_TAC;

      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        fst o chop_list 2 o rev) THEN
      STRIP_TAC] THEN

    (*** Accumulation of new u and v values before reduction ***)

    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
     [228;230;231;234;236;238;240;242;243;245;247;249;
      252;254;255;258;260;262;264;266;267;269;271;273;
      276;278;279;282;284;286;288;290;291;293;295;297;
      300;302;303;306;308;310;312;314;315;317;319;321;
      324;326;327;330;332;334;336;338;339;341;343;345;
      348;350;351;354;356;358;360;362;363;365;367;369;
      374;376;377;381;382;384;386;391;393;394;397;398;400;402]
     (226--403) THEN

    MAP_EVERY ABBREV_TAC
     [`uup = bignum_of_wordlist
        [sum_s236;sum_s260;sum_s284;sum_s308;sum_s332;sum_s356;
         sum_s384;sum_s386]`;
      `vup = bignum_of_wordlist
        [sum_s247;sum_s271;sum_s295;sum_s319;sum_s343;sum_s367;
         sum_s400;sum_s402]`] THEN

    SUBGOAL_THEN
     `(&uup:int == m00 * &u + m01 * &v) (mod (&2 pow 512)) /\
      (&vup:int == m10 * &u + m11 * &v) (mod (&2 pow 512))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MAP_EVERY
       (SUBST1_TAC o C SPEC
         (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
       [`m00:int`; `m01:int`; `m10:int`; `m11:int`] THEN
      REPLICATE_TAC 2 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
      ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK] THEN
      REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
                  VAL_WORD_0; DIMINDEX_64] THEN
      STRIP_TAC THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
      MAP_EVERY EXPAND_TAC ["uup"; "vup"; "u"; "v"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_ASSUM_LIST(fun ths ->
        ASSUM_LIST(fun cths ->
           let tts = filter (is_ratconst o rand o concl)
                            (GEN_DECARRY_RULE cths ths) in
           REWRITE_TAC tts)) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
      REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
      ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                      BITVAL_CLAUSES; DIMINDEX_64] THEN
      REAL_INTEGER_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

    (*** Bounds on the updated u and v integers ***)

    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    SUBGOAL_THEN
     `abs(m00 * &u + m01 * &v:int) <= &2 pow 508 /\
      abs(m10 * &u + m11 * &v:int) <= &2 pow 508`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(INT_ARITH
       `abs(x) <= &2 pow 59 * &2 pow 448 /\
        abs(y) <= &2 pow 59 * &2 pow 448
        ==> abs(x + y:int) <= &2 pow 508`) THEN
      REWRITE_TAC[INT_ABS_MUL] THEN
      CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL2 THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; INT_POS; INT_ABS_POS] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      MAP_EVERY EXPAND_TAC ["u"; "v"] THEN BOUNDER_TAC[];
      ALL_TAC] THEN

    (*** Montgomery reduction of u ***)

    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
     [410;411;412;413;414;415;416;417;420;421;422;423;424;425;426]
     (404--430) THEN
    SUBGOAL_THEN
     `(&2 pow 64 *
       &(bignum_of_wordlist
          [sum_s420;sum_s421;sum_s422;sum_s423;sum_s424;sum_s425;
           sum_s426]):int ==
       m00 * &u + m01 * &v) (mod &p_448)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(&uup:int == m00 * &u + m01 * &v) (mod (&2 pow 512))` THEN
      EXPAND_TAC "uup" THEN
      AMONTRED_P448_TAC
       `[sum_s260:int64;sum_s284;sum_s410;sum_s411;sum_s412;sum_s413;sum_s416]`
       `sum_s417:int64`;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

    (*** Montgomery reduction of v ***)

    ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
     [437;438;439;440;441;442;443;444;447;448;449;450;451;452;453]
     (431--457) THEN
    SUBGOAL_THEN
     `(&2 pow 64 *
       &(bignum_of_wordlist
          [sum_s447;sum_s448;sum_s449;sum_s450;sum_s451;sum_s452;
           sum_s453]):int ==
       m10 * &u + m11 * &v) (mod &p_448)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(&vup:int == m10 * &u + m11 * &v) (mod (&2 pow 512))` THEN
      EXPAND_TAC "vup" THEN
      AMONTRED_P448_TAC
       `[sum_s271:int64;sum_s295;sum_s437;sum_s438;sum_s439;sum_s440;sum_s443]`
       `sum_s444:int64`;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

    (*** Finish the simulation before proceeding ***)

    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s457" THEN

    (*** Stepping mathematics for divstep ***)

    REWRITE_TAC[ARITH_RULE `59 * (i + 1) = 59 + 59 * i`] THEN
    REWRITE_TAC[DIVSTEP_DFG_ADD] THEN

    MP_TAC(SPECL
     [`divstep_d (59 * i) t`; `divstep_f (59 * i) t`; `divstep_g (59 * i) t`;
      `59`] DIVSTEP_MAT) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_F_ODD THEN
      REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV;
      GEN_REWRITE_TAC LAND_CONV [CART_EQ]] THEN
    SIMP_TAC[DIMINDEX_2; FORALL_2; imat_vmul; VECTOR_2;
             ISUM_2; LAMBDA_BETA; ARITH] THEN

    MP_TAC(SPECL
     [`divstep_d (59 * i) t`; `divstep_f (59 * i) t`; `divstep_g (59 * i) t`;
      `ival(f_0:int64)`; `ival(g_0:int64)`; `59`]
     DIVSTEP_MAT_CONGRUENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
       `(x:int == d) (mod p)
        ==> q divides p /\ (x == x') (mod q) ==> (d == x') (mod q)`)) THEN
      SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
      MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
      ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `(f':int == f) (mod e) /\ p divides e
        ==> (f + e * x == f') (mod p)`) THEN
      SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
      REWRITE_TAC[GSYM DIMINDEX_64; IVAL_VAL_CONG];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o GSYM)] THEN

    (*** The two right-shifts are easy now ***)

    GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
       (MESON[INT_DIV_MUL; INT_POW_EQ_0; INT_REDUCE_CONV `&2:int = &0`]
         `&2 pow 59 * x = y ==> x = y div &2 pow 59`))) THEN
      MAP_EVERY UNDISCH_TAC
       [`(&fup:int ==
          m00 * divstep_f (59 * i) t + m01 * divstep_g (59 * i) t)
         (mod (&2 pow 512))`;
        `(&gup:int ==
          m10 * divstep_f (59 * i) t + m11 * divstep_g (59 * i) t)
         (mod (&2 pow 512))`] THEN
      MAP_EVERY EXPAND_TAC ["fup"; "gup"] THEN
      REPLICATE_TAC 2
       (DISCH_THEN(MP_TAC o MATCH_MP TWOS_COMPLEMENT_512_WEAK) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC(INT_ARITH
           `abs(a * x) <= &2 pow 59 * &2 pow 448 /\
            abs(b * y) <= &2 pow 59 * &2 pow 448
            ==> --(&2 pow 511):int <= a * x + b * y /\
                a * x + b * y < &2 pow 511`) THEN
          SUBGOAL_THEN
           `(--(&2 pow 448) <= divstep_f (59 * i) t /\
             divstep_f (59 * i) t < &2 pow 448) /\
            (--(&2 pow 448) <= divstep_g (59 * i) t /\
             divstep_g (59 * i) t < &2 pow 448)`
          STRIP_ASSUME_TAC THENL
           [EXPAND_TAC "t" THEN CONJ_TAC THENL
             [MATCH_MP_TAC DIVSTEP_F_BOUNDS;
              MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
            REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
            REWRITE_TAC[INT_OF_NUM_REM; INT_ARITH `--(&m):int <= &n`] THEN
            REWRITE_TAC[INT_OF_NUM_LT] THEN ARITH_TAC;
            REWRITE_TAC[INT_ABS_MUL] THEN CONJ_TAC THEN
            MATCH_MP_TAC INT_LE_MUL2 THEN
            ASM_REWRITE_TAC[INT_ABS_POS; INT_ABS_BOUNDS] THEN
            ASM_SIMP_TAC[INT_LT_IMP_LE]];
          DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH
           `a:int = b + c ==> b = a - c`))]) THEN
      REWRITE_TAC[INT_ARITH
       `x - &2 pow 512 * b:int =
        x + &2 pow 59 * (&2 pow 453 * --b)`] THEN
      SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[INTEGER_RULE
       `(a:int == b + c * --d) (mod n) <=> (a + c * d == b) (mod n)`] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV; GSYM num_congruent] THEN
      CONJ_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 59 * 2 EXP 5`] THEN
      SIMP_TAC[GSYM MULT_ASSOC; DIV_MULT_ADD; ARITH_EQ; EXP_EQ_0] THEN
      REWRITE_TAC[bignum_of_wordlist] THEN
      CONV_TAC(ONCE_DEPTH_CONV VAL_EXPAND_CONV) THEN
      CONV_TAC(TOP_DEPTH_CONV BIT_WORD_CONV) THEN
      REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_INTEGER_TAC;
      ALL_TAC] THEN

    (*** Final stepping mathematics ***)

    GEN_REWRITE_TAC (funpow 3 RAND_CONV) [num_divides] THEN
    REWRITE_TAC[GSYM INT_CONG_0_DIVIDES] THEN
    SUBGOAL_THEN
     `!x y:int. (x == y) (mod &p_448) <=>
                (&2 pow 64 * x == &2 pow 64 * y) (mod &p_448)`
     (fun th -> ONCE_REWRITE_TAC[th])
    THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC(INTEGER_RULE
       `!e:int. coprime(e,p)
                ==> ((x == y) (mod p) <=> (e * x == e * y) (mod p))`) THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_coprime; COPRIME_LEXP] THEN
      REWRITE_TAC[COPRIME_2; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:int. &2 pow 64 * &2 pow (5 * (18 - (i + 1))) * x =
              &2 pow (5 * (18 - i)) * &2 pow 59 * x`
    (fun th -> REWRITE_TAC[th]) THENL
      [ASM_SIMP_TAC[INT_POW_ADD; ARITH_RULE
        `i < 17 ==> 5 * (18 - i) = 5 * (18 - (i + 1)) + 5`] THEN
       INT_ARITH_TAC;
       ASM_REWRITE_TAC[INT_MUL_RZERO]] THEN
    ONCE_REWRITE_TAC[INT_ARITH
     `&2 pow 64 * x * y:int = x * &2 pow 64 * y`] THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(&2 pow 64 * x:int == &0) (mod p) <=>
      (&0 == &1 * &2 pow 64 * x) (mod p)`] THEN
    REPEAT(FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o
      MATCH_MP (INTEGER_RULE
        `(&2 pow 64 * x:int == y) (mod p)
         ==> !z. ((z == e * &2 pow 64 * x) (mod p) <=>
                 (z == e * y) (mod p))`))) THEN
    ASM_SIMP_TAC[INTEGER_RULE
     `(e * f:int == n * f') (mod p) /\ (e * g == n * g') (mod p)
      ==> (e * (a * f + b * g) == n * (a * f' + b * g')) (mod p)`] THEN
    DISCH_TAC THEN MATCH_MP_TAC(INTEGER_RULE
     `p divides u /\ b = &0
      ==> (&0:int == &1 * (a * u + b * v)) (mod p)`) THEN
    ASM_SIMP_TAC[GSYM num_divides] THEN
    SUBST1_TAC(SYM(ASSUME `(mm:int^2^2)$1$2 = m01`)) THEN EXPAND_TAC "mm" THEN
    MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
    SUBGOAL_THEN `g = 0` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ];
      EXPAND_TAC "g" THEN
      SIMP_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL; IVAL_WORD_0]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (MESON[INT_CONG_IMP_EQ;INT_SUB_RZERO]
      `(x == y) (mod n) ==> y:int = &0 /\ abs(x) < n ==> x = &0`)) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      ASM_REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides];
      REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_CLAUSES] THEN
      EXPAND_TAC "g" THEN BOUNDER_TAC[]];

    (*** Because of the peculiar loop structure, completely trivial ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ARM_SIM_TAC CORE_INV_P448_EXEC [] THEN ASM_REWRITE_TAC[];

    ALL_TAC] THEN

  (*** Start on the tail computation, with similar divstep reasoning ***)

  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN
  REWRITE_TAC[ARITH_RULE `59 * 17 = 1003`] THEN
  GHOST_INTRO_TAC `f:num` `read (memory :> bytes (stackpointer,8 * 8))` THEN
  GHOST_INTRO_TAC `g:num`
   `read (memory :> bytes (word_add stackpointer (word 64),8 * 8))` THEN
  GHOST_INTRO_TAC `u:num`
   `read (memory :> bytes (word_add stackpointer (word 128),8 * 7))` THEN
  GHOST_INTRO_TAC `v:num`
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 7))` THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (BIGNUM_TERMRANGE_TAC `8`) [`f:num`; `g:num`] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "f_"
   `read (memory :> bytes(stackpointer,8 * 8)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "g_"
   `read (memory :> bytes(word_add stackpointer (word 64),8 * 8)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "u_"
   `read (memory :> bytes(word_add stackpointer (word 128),8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "v_"
   `read (memory :> bytes(word_add stackpointer (word 192),8 * 7)) s0` THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--3) THEN
  MP_TAC(SPECL
   [`iword (divstep_d 1003 t):int64`;
    `f_0:int64`; `g_0:int64`; `pc:num`]
   LOCAL_WORD_DIVSTEP59_CORRECT) THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s4" THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN

  SUBGOAL_THEN `abs(divstep_d 1003 t) < &2 pow 62` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN W(MP_TAC o
     PART_MATCH (lhand o rand o lhand) DIVSTEP_D_BOUND o lhand o snd) THEN
    MATCH_MP_TAC(INT_ARITH
     `e:int < &1004
      ==> abs(x - abs(&1)) <= &2 * e ==> x < &2 pow 62`) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(iword(divstep_d 1003 t):int64) = divstep_d 1003 t`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN

  ANTS_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[DIVSTEP_D_PARITY] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    TRANS_TAC EQ_TRANS `divstep_f 1003 t rem &2` THEN
    EXPAND_TAC "t" THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ];
      MATCH_MP_TAC DIVSTEP_F_ODD THEN REWRITE_TAC[p_448] THEN
      CONV_TAC INT_REDUCE_CONV] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
              ==> (x == y) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `divstep_d 59 (divstep_d 1003 t,ival(f_0:int64),ival(g_0:int64)) =
    divstep_d 1062 t`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1062 = 59 + 1003`] THEN
    REWRITE_TAC[DIVSTEP_DFG_ADD] THEN
    MATCH_MP_TAC DIVSTEP_D_CONGRUENCE THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
              ==> (x == y) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    (CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC]) THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ALL_TAC] THEN

  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
  MAP_EVERY ABBREV_TAC
   [`mm = divstep_mat 59
           (divstep_d 1003 t,ival(f_0:int64),ival(g_0:int64))`;
    `m00 = (mm:int^2^2)$1$1`;
    `m01 = (mm:int^2^2)$1$2`;
    `m10 = (mm:int^2^2)$2$1`;
    `m11 = (mm:int^2^2)$2$2`] THEN
  STRIP_TAC THEN

  (*** Complete all the simulation first ***)

  ARM_ACCSTEPS_TAC CORE_INV_P448_EXEC
   [31;34;36;37;40;42;44;47;49;50;53;55;57;60;62;63;66;68;70;
    73;75;76;79;81;83;86;88;89;92;94;96;99;101;102;105;107;109;
    114;116;117;121;122;124;126;
    134;135;136;137;138;139;140;141;144;145;146;147;148;149;150;
    153;154;155;156;157;158;159]
   (5--170) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s170" THEN

  (*** Deploy the divstep bound to deduce g = 0 ***)

  MP_TAC(SPECL [`&p_448:int`; `&n rem &p_448`; `448`; `1062`]
        IDIVSTEP_ENDTOEND_BITS_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[p_448] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN

  (*** Sign-magnitude breakdown of matrix entries ***)

  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; COND_SWAP]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  SUBGOAL_THEN
   `abs(m00:int) <= &2 pow 59 /\
    abs(m01:int) <= &2 pow 59 /\
    abs(m10:int) <= &2 pow 59 /\
    abs(m11:int) <= &2 pow 59`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m00"; "m01"; "m10"; "m11"; "mm"] THEN
    SIMP_TAC[INT_ABS_BOUNDS; DIVSTEP_MAT_BOUNDS; INT_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ival(iword m00:int64) = m00 /\
    ival(iword m01:int64) = m01 /\
    ival(iword m10:int64) = m10 /\
    ival(iword m11:int64) = m11`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th)
  THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[INT_ARITH
     `abs(m:int) <= &2 pow 59 ==> --(&2 pow 63) <= m /\ m < &2 pow 63`];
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

  SUBGOAL_THEN
   `abs(real_of_int m00) = &(val(iword(abs m00):int64)) /\
    abs(real_of_int m01) = &(val(iword(abs m01):int64)) /\
    abs(real_of_int m10) = &(val(iword(abs m10):int64)) /\
    abs(real_of_int m11) = &(val(iword(abs m11):int64))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN REPEAT CONJ_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
    REWRITE_TAC[INT_ABS_POS; DIMINDEX_64] THEN
    ASM_SIMP_TAC[INT_ARITH `x:int <= &2 pow 59 ==> x < &2 pow 64`];
    ALL_TAC] THEN

  (*** Stepping mathematics for divstep ***)

  MP_TAC(SPECL
     [`divstep_d 1003 t`; `divstep_f 1003 t`; `divstep_g 1003 t`;
      `59`] DIVSTEP_MAT) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_F_ODD THEN
    REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV;
    GEN_REWRITE_TAC LAND_CONV [CART_EQ]] THEN
  SIMP_TAC[DIMINDEX_2; FORALL_2; imat_vmul; VECTOR_2;
           ISUM_2; LAMBDA_BETA; ARITH] THEN
  SUBGOAL_THEN
   `divstep_mat 59 (divstep_d 1003 t,divstep_f 1003 t,divstep_g 1003 t) = mm`
  SUBST1_TAC THENL
   [EXPAND_TAC "mm" THEN
    MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(z:int == y) (mod q)
      ==> !r. (p divides q /\ p divides r) /\ (z == x) (mod r)
              ==> (y == x) (mod p)`)) THEN
    EXISTS_TAC `(&2:int) pow 64` THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
    (CONJ_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC]) THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_MOD] THEN
    REWRITE_TAC[GSYM DIMINDEX_64; GSYM INT_OF_NUM_POW] THEN
    REWRITE_TAC[REWRITE_RULE[GSYM INT_REM_EQ] IVAL_VAL_CONG] THEN
    REWRITE_TAC[DIMINDEX_64; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
    SIMP_TAC[VAL_BOUND_64; MOD_LT];
    ASM_REWRITE_TAC[GSYM DIVSTEP_DFG_ADD] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC] THEN

  (*** Final f sign in non-degenerate case ***)

  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  MP_TAC(GEN `x:int64` (ISPEC `x:int64` WORD_ISHR_MSB)) THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ABBREV_TAC
   `bsgn <=> bit 63 (word
     (val(word(val(f_0:int64) * val(iword m00:int64)):int64) +
      val(g_0:int64) * val(iword m01:int64)):int64)` THEN

  (*** Accumulation of pre-reduction u value ***)

  ABBREV_TAC
   `uup = bignum_of_wordlist
           [sum_s42;sum_s55;sum_s68;sum_s81;sum_s94;sum_s107;
            sum_s124;sum_s126]` THEN
  SUBGOAL_THEN
   `(&uup:int ==
     --(&1) pow bitval bsgn *
     (m00 * &u + m01 * &v)) (mod (&2 pow 512))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_POW_NEG; EVEN_BITVAL; COND_SWAP; INT_POW_ONE] THEN
    MAP_EVERY
     (SUBST1_TAC o C SPEC
       (INT_ARITH `!m:int. m = if m < &0 then --(abs m) else abs m`))
     [`m00:int`; `m01:int`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev o
        snd o chop_list 22) THEN
    REPLICATE_TAC 3 (COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[WORD_XOR_MASK; WORD_AND_MASK; WORD_NOT_MASK] THEN
    REWRITE_TAC[WORD_AND_ISHR_CASES; WORD_SUB_LZERO; REAL_VAL_WORD_NOT;
      WORD_NEG_0; WORD_NEG_NEG; WORD_SUB_0; VAL_WORD_0; DIMINDEX_64] THEN
    STRIP_TAC THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ; REAL_OF_NUM_EQ] THEN
    MAP_EVERY EXPAND_TAC ["uup"; "u"; "v"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_ASSUM_LIST(fun ths ->
      ASSUM_LIST(fun cths ->
         let tts = filter (is_ratconst o rand o concl)
                          (GEN_DECARRY_RULE cths ths) in
         REWRITE_TAC tts)) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH] THEN
    REWRITE_TAC[BIT_WORD_NOT; COND_SWAP; DIMINDEX_64; ARITH] THEN
    ASM_REWRITE_TAC[WORD_NEG_0; VAL_WORD_0; REAL_VAL_WORD_NEG;
                    BITVAL_CLAUSES; DIMINDEX_64] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev o
      fst o chop_list 22) THEN
    STRIP_TAC] THEN

  (*** Bound on the updated u value ***)

  ABBREV_TAC `fsgn:int = -- &1 pow bitval bsgn` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `abs(fsgn * (m00 * &u + m01 * &v):int) <= &2 pow 508`
  ASSUME_TAC THENL
   [EXPAND_TAC "fsgn" THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NEG; INT_POW_ONE;
                INT_ABS_NUM; INT_MUL_LID] THEN
    MATCH_MP_TAC(INT_ARITH
     `abs(x) <= &2 pow 59 * &2 pow 448 /\
      abs(y) <= &2 pow 59 * &2 pow 448
      ==> abs(x + y:int) <= &2 pow 508`) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL2 THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; INT_POS; INT_ABS_POS] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
    MAP_EVERY EXPAND_TAC ["u"; "v"] THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Montgomery reduction of u ***)

  SUBGOAL_THEN
   `(&2 pow 64 *
     &(bignum_of_wordlist
        [sum_s144;sum_s145;sum_s146;sum_s147;sum_s148;sum_s149;
         sum_s150]):int ==
     fsgn * (m00 * &u + m01 * &v)) (mod &p_448)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(&uup:int == fsgn * (m00 * &u + m01 * &v)) (mod (&2 pow 512))` THEN
    EXPAND_TAC "uup" THEN
    AMONTRED_P448_TAC
     `[sum_s55:int64;sum_s68;sum_s134;sum_s135;sum_s136;sum_s137;sum_s140]`
     `sum_s141:int64`;
    ALL_TAC] THEN

  ABBREV_TAC
   `pra = bignum_of_wordlist
     [sum_s144;sum_s145;sum_s146;sum_s147;sum_s148;sum_s149;sum_s150]` THEN
  TRANS_TAC EQ_TRANS `&(pra MOD p_448):int` THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN MAP_EVERY EXISTS_TAC
     [`64 * 7`; `if pra < p_448 then &pra else &pra - &p_448:real`] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      ALL_TAC;
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; REAL_OF_NUM_SUB; GSYM COND_RAND] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM NOT_LT; COND_SWAP] THEN
      MATCH_MP_TAC MOD_CASES THEN REWRITE_TAC[p_448] THEN
      EXPAND_TAC "pra" THEN BOUNDER_TAC[]] THEN
    SUBGOAL_THEN `carry_s159 <=> pra < p_448` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
      EXPAND_TAC "pra" THEN
      REWRITE_TAC[bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; p_448;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE o
        rev o fst o chop_list 7) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(BINOP_CONV(BINOP_CONV REAL_POLY_CONV)) THEN BOUNDER_TAC[];
      EXPAND_TAC "pra" THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE o
        rev o fst o chop_list 7) THEN
      REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES]] THEN

  (*** Now finally handle the degenerate case ***)

  ASM_CASES_TAC `p_448 divides n` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM DIVIDES_MOD; num_divides] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(e * x:int == f * (a * u + b * v)) (mod p)
      ==> p divides u /\ b = &0 /\ coprime(p,e)
          ==> p divides x`)) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_divides; GSYM num_coprime;
                    COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM p_448] THEN
    SUBST1_TAC(SYM(ASSUME `(mm:int^2^2)$1$2 = m01`)) THEN EXPAND_TAC "mm" THEN
    MATCH_MP_TAC DIVSTEP_MAT_DIAGONAL_1 THEN
    SUBGOAL_THEN `g = 0` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ];
      EXPAND_TAC "g" THEN
      SIMP_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL; IVAL_WORD_0]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (MESON[INT_CONG_IMP_EQ;INT_SUB_RZERO]
      `(x == y) (mod n) ==> y:int = &0 /\ abs(x) < n ==> x = &0`)) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC DIVSTEP_G_ZERO THEN
      ASM_REWRITE_TAC[INT_REM_EQ_0; GSYM num_divides];
      REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_CLAUSES] THEN
      EXPAND_TAC "g" THEN BOUNDER_TAC[]];
    ASM_REWRITE_TAC[]] THEN

  (*** Deploy non-triviality ***)

  SUBGOAL_THEN `coprime(p_448,n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448]; ALL_TAC] THEN
  SUBGOAL_THEN `gcd(&p_448,&n rem &p_448) = &1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_COPRIME_GCD; INT_COPRIME_RREM] THEN
    ASM_SIMP_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&(val(word(val(word(val(f_0:int64) * val(iword m00:int64)):int64) +
                val(g_0:int64) * val(iword m01:int64)):int64)) ==
     &2 pow 59 * divstep_f 1062 t) (mod (&2 pow 64))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM DIMINDEX_64; GSYM IWORD_EQ] THEN
    CONV_TAC WORD_VAL_CONG_CONV THEN REWRITE_TAC[DIMINDEX_64] THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
     [INT_MUL_SYM] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_CONG_LMUL THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (INTEGER_RULE
       `(f:int == df) (mod q)
        ==> p divides q /\ (f == f0) (mod p) ==> (f0 == df) (mod p)`)) THEN
    SIMP_TAC[INT_DIVIDES_POW_LE_IMP; ARITH_LE; ARITH_LT] THEN
    MAP_EVERY EXPAND_TAC ["f"; "g"] THEN
    REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        TWOS_COMPLEMENT))] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[VAL_BOUND_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `abs (divstep_f 1062 t) = &1` THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; GSYM MSB_VAL] THEN
  ASM_REWRITE_TAC[DIMINDEX_64; NUM_SUB_CONV `64 - 1`] THEN
  REWRITE_TAC[INT_ARITH `&2 pow 59 * x < &0 <=> x:int < &0`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN

  (*** Final part of mathematics ***)

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INVERSE_MOD_UNIQUE THEN
  REWRITE_TAC[p_448] THEN CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  REWRITE_TAC[GSYM p_448; CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; num_congruent] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
   `!f f'. (e * pra:int == x) (mod p)
    ==> coprime(e,p) /\ f' * f = &1 /\
        (n * x == f' * f * e) (mod p)
        ==> (n * pra == &1) (mod p)`)) THEN
  MAP_EVERY EXISTS_TAC [`fsgn:int`; `divstep_f 1062 t`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_coprime] THEN
    REWRITE_TAC[COPRIME_LEXP; COPRIME_2; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    EXPAND_TAC "fsgn" THEN UNDISCH_TAC `abs(divstep_f 1062 t) = &1` THEN
    REWRITE_TAC[INT_ARITH `abs x:int = &1 <=> x = &1 \/ x = --(&1)`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV;
    MATCH_MP_TAC(INTEGER_RULE
     `(a * n * u + b * n * v:int == x * y) (mod p)
      ==> (n * f * (a * u + b * v) == x * f * y) (mod p)`)] THEN
  REWRITE_TAC[INT_ARITH `(x:int) * &2 pow 64 = &2 pow 5 * &2 pow 59 * x`] THEN
  FIRST_X_ASSUM(fun th ->
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[ARITH_RULE
   `e * (a * u + b * v):int = a * e * u + b * e * v`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
  MATCH_MP_TAC INT_CONG_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INT_CONG_LMUL THEN
  ONCE_REWRITE_TAC[INT_CONG_SYM] THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P448_CORRECT = time prove
 (`!z x n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x13e8); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,0x13e8) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
                  read PC s = word(pc + 0x10) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x13d4) /\
                  bignum_from_memory(z,7) s =
                  (if p_448 divides n then 0 else inverse_mod p_448 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,256)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_SUBROUTINE_SIM_TAC
      (bignum_inv_p448_mc,BIGNUM_INV_P448_EXEC,0x10,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC TRIM_LIST_CONV)
       `TRIM_LIST (16,20) bignum_inv_p448_mc`,
       CORE_INV_P448_CORRECT)
      [`read X0 s`; `read X1 s`;
       `read (memory :> bytes(read X1 s,8 * 7)) s`;
       `pc + 0x10`; `stackpointer:int64`] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let BIGNUM_INV_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 304),304))
            [word pc,0x13e8; z,8 * 7; x,8 * 7] /\
        nonoverlapping (word pc,0x13e8) (z,8 * 7)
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
                    memory :> bytes(word_sub stackpointer (word 304),304)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P448_EXEC BIGNUM_INV_P448_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 304);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let LOCAL_WORD_DIVSTEP59_SAFE = prove
 (`exists f_events. forall e pc.
       ensures arm
        (\s. aligned_bytes_loaded s (word pc)
                 (TRIM_LIST (16,20) bignum_inv_p448_mc) /\
             read PC s = word(pc + 0x7b8) /\
             read events s = e)
        (\s. read PC s = word(pc + 0x112c) /\
             (exists e2.
                read events s = APPEND e2 e /\
                // e2 is actually [], but let's keep it to make tactics happy
                e2 = f_events pc /\
                memaccess_inbounds e2 [] []))
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X7; X8; X9;
                    X10; X11; X12; X13; X14; X15; X16; X17] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,

  PROVE_SAFETY_SPEC_TAC CORE_INV_P448_EXEC);;

let CORE_INV_P448_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,256))
              [(word pc,0x13c4); (z,8 * 7); (x,8 * 7)] /\
          nonoverlapping (word pc,0x13c4) (z,8 * 7)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                       (TRIM_LIST (16,20) bignum_inv_p448_mc) /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0x13c4) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc stackpointer /\
                         memaccess_inbounds e2
                          [x,56; z,56; stackpointer,256]
                          [z,56; stackpointer,256]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                            X10; X11; X12; X13; X14; X15; X16; X17;
                            X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                            memory :> bytes(stackpointer,256)])`,

  (* Prepare the safety theorem of subroutine to be used! This is necessary to
     keep introduction of metavariable in the right order. *)
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_WORD_DIVSTEP59_SAFE
      "H_DIVSTEP59_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC
    `\(z:int64) (x:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post z x pc stackpointer)
        (APPEND
          (ENUMERATEL 17 (f_ev_loop z x pc stackpointer))
            (f_ev_loop_pre z x pc stackpointer))
      :(uarch_event) list` THEN

  REPEAT META_EXISTS_TAC THEN
  STRIP_TAC (* event e *) THEN

  (* functional correctness *)
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Set up the main loop invariant ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `17` `pc + 0x7ac` `pc + 0x7ac`
   `\i s.
      read SP s = stackpointer /\
      read X20 s = z /\
      read X21 s = word(18 - i)`
  THEN REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    (*** Initial holding of the invariant ***)

    ARM_SIM_TAC ~preprocess_tac:(TRY STRIP_EXISTS_ASSUM_TAC)
        ~canonicalize_pc_diff:false CORE_INV_P448_EXEC (1--41) THEN
    CONJ_TAC THENL [WORD_ARITH_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** Main invariant proof ***)

    REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC CORE_INV_P448_EXEC (1--3) THEN
    (* bigstep *)
    (* safety *)
    USE_THEN "H_DIVSTEP59_SAFE"
      (MP_TAC o SPECL [`e:(uarch_event)list`;`pc:num`]) THEN
    (* Finally turn '(forall e_stack_spill. ..) ==> ...' to
         'exists e_stack_spill. .. ==> ...' *)
    ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN
    META_EXISTS_TAC THEN
    REWRITE_TAC[SOME_FLAGS] THEN
    ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s4" THENL [
      CONV_TAC (LAND_CONV CONS_TO_APPEND_CONV) THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      BINOP_TAC THENL [ UNIFY_REFL_TAC; REFL_TAC ] THEN
      NO_TAC;
      ALL_TAC
    ] THEN

    (*** The trivial fact that we loop back ***)

    ARM_STEPS_TAC CORE_INV_P448_EXEC (5--7) THEN
    SUBGOAL_THEN
     `word_sub (word (18 - i)) (word 1):int64 = word(18 - (i + 1))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[ARITH_RULE `18 - (i + 1) = (18 - i) - 1`] THEN
      GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 17 ==> 1 <= 18 - i`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(word(18 - (i + 1)):int64) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL
     [VAL_INT64_TAC `18 - (i + 1)` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i < 17` THEN ARITH_TAC;
      ALL_TAC] THEN

    ARM_STEPS_TAC CORE_INV_P448_EXEC (8--457) THEN

    (*** Finish the simulation before proceeding ***)

    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [REWRITE_TAC[COND_ID]; ALL_TAC] THEN
    (* since automation of DISCHARGE_SAFETY_PROPERTY_TAC is insufficient,
       manually write the proof here *)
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

    ALL_TAC
  ] THEN

  (*** Start on the tail computation, with similar divstep reasoning ***)

  REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC CORE_INV_P448_EXEC (1--3) THEN

  USE_THEN "H_DIVSTEP59_SAFE"
      (MP_TAC o SPECL [`e:(uarch_event)list`;`pc:num`]) THEN
  (* Finally turn '(forall e_stack_spill. ..) ==> ...' to
        'exists e_stack_spill. .. ==> ...' *)
  ONCE_REWRITE_TAC[GSYM LEFT_EXISTS_IMP_THM] THEN
  META_EXISTS_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC CORE_INV_P448_EXEC "s4" THENL [
    CONV_TAC (LAND_CONV CONS_TO_APPEND_CONV) THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    BINOP_TAC THENL [ UNIFY_REFL_TAC; REFL_TAC ] THEN
    NO_TAC;
    ALL_TAC
  ] THEN

  (*** Complete all the simulation first ***)

  ARM_STEPS_TAC CORE_INV_P448_EXEC
   (5--170) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  (* since automation of DISCHARGE_SAFETY_PROPERTY_TAC is insufficient,
      manually write the proof here *)
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [ EXISTS_E2_TAC allowed_vars_e; ALL_TAC ] THEN
  CONJ_TAC THENL [
    PURE_REWRITE_TAC[APPEND_NIL;CONJUNCT1 APPEND] THEN
    REWRITE_TAC[APPEND_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC; ALL_TAC
  ] THEN
  DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let BIGNUM_INV_P448_SAFE = time prove
 (`exists f_events. forall e z x pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,256))
            [(word pc,0x13e8); (z,8 * 7); (x,8 * 7)] /\
        nonoverlapping (word pc,0x13e8) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_inv_p448_mc /\
                  read PC s = word(pc + 0x10) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x] s /\
                  read events s = e)
             (\s. read PC s = word (pc + 0x13d4) /\
                  (exists e2.
                      read events s = APPEND e2 e /\
                      e2 = f_events x z pc stackpointer /\
                      memaccess_inbounds e2 [x,56; z,56; stackpointer,256]
                                            [z,56; stackpointer,256]))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9;
                      X10; X11; X12; X13; X14; X15; X16; X17;
                      X19; X20; X21; X22; X23; X24] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(z,8 * 7);
                      memory :> bytes(stackpointer,256)])`,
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
      (bignum_inv_p448_mc,BIGNUM_INV_P448_EXEC,0x10,
       (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p448_mc] THENC
        TRIM_LIST_CONV)
       `TRIM_LIST (16,20) bignum_inv_p448_mc`,
       safe_th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       `pc + 0x10`; `stackpointer:int64`] 1) THEN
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
          ALL (nonoverlapping (word_sub stackpointer (word 304),304))
              [word pc,0x13e8; z,8 * 7; x,8 * 7] /\
          nonoverlapping (word pc,0x13e8) (z,8 * 7)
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
                         f_events x z pc (word_sub stackpointer (word 304))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; z,56;
                          word_sub stackpointer (word 304),304]
                         [z,56;
                          word_sub stackpointer (word 304),304]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 304),304)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_INV_P448_EXEC BIGNUM_INV_P448_SAFE
   `[X19;X20;X21;X22;X23;X24]` 304 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
