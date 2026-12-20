(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiply-add modulo n_448, the order of the edwards448 basepoint.         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_madd_n448.o";;
 ****)

let bignum_madd_n448_mc =
  define_assert_from_elf "bignum_madd_n448_mc" "arm/curve448/bignum_madd_n448.o"
[
  0xa9bb53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &80))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa9047ffb;       (* arm_STP X27 XZR SP (Immediate_Offset (iword (&64))) *)
  0xa9401424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422428;       (* arm_LDP X8 X9 X1 (Immediate_Offset (iword (&32))) *)
  0xf940182a;       (* arm_LDR X10 X1 (Immediate_Offset (word 48)) *)
  0xa940304b;       (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&0))) *)
  0xa940386d;       (* arm_LDP X13 X14 X3 (Immediate_Offset (iword (&0))) *)
  0xa941406f;       (* arm_LDP X15 X16 X3 (Immediate_Offset (iword (&16))) *)
  0xa9424c71;       (* arm_LDP X17 X19 X3 (Immediate_Offset (iword (&32))) *)
  0xf9401874;       (* arm_LDR X20 X3 (Immediate_Offset (word 48)) *)
  0x9b0b7c81;       (* arm_MUL X1 X4 X11 *)
  0x9b0b7ca3;       (* arm_MUL X3 X5 X11 *)
  0xab0101ad;       (* arm_ADDS X13 X13 X1 *)
  0x9b0b7cc1;       (* arm_MUL X1 X6 X11 *)
  0xba0301ce;       (* arm_ADCS X14 X14 X3 *)
  0x9b0b7ce3;       (* arm_MUL X3 X7 X11 *)
  0xba0101ef;       (* arm_ADCS X15 X15 X1 *)
  0x9b0b7d01;       (* arm_MUL X1 X8 X11 *)
  0xba030210;       (* arm_ADCS X16 X16 X3 *)
  0x9b0b7d23;       (* arm_MUL X3 X9 X11 *)
  0xba010231;       (* arm_ADCS X17 X17 X1 *)
  0x9b0b7d41;       (* arm_MUL X1 X10 X11 *)
  0xba030273;       (* arm_ADCS X19 X19 X3 *)
  0x9bcb7c83;       (* arm_UMULH X3 X4 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9bcb7ca1;       (* arm_UMULH X1 X5 X11 *)
  0x9a1f03f5;       (* arm_ADC X21 XZR XZR *)
  0xab0301ce;       (* arm_ADDS X14 X14 X3 *)
  0x9bcb7cc3;       (* arm_UMULH X3 X6 X11 *)
  0xba0101ef;       (* arm_ADCS X15 X15 X1 *)
  0x9bcb7ce1;       (* arm_UMULH X1 X7 X11 *)
  0xba030210;       (* arm_ADCS X16 X16 X3 *)
  0x9bcb7d03;       (* arm_UMULH X3 X8 X11 *)
  0xba010231;       (* arm_ADCS X17 X17 X1 *)
  0x9bcb7d21;       (* arm_UMULH X1 X9 X11 *)
  0xba030273;       (* arm_ADCS X19 X19 X3 *)
  0x9bcb7d43;       (* arm_UMULH X3 X10 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9a0302b5;       (* arm_ADC X21 X21 X3 *)
  0x9b0c7c81;       (* arm_MUL X1 X4 X12 *)
  0x9b0c7ca3;       (* arm_MUL X3 X5 X12 *)
  0xab0101ce;       (* arm_ADDS X14 X14 X1 *)
  0x9b0c7cc1;       (* arm_MUL X1 X6 X12 *)
  0xba0301ef;       (* arm_ADCS X15 X15 X3 *)
  0x9b0c7ce3;       (* arm_MUL X3 X7 X12 *)
  0xba010210;       (* arm_ADCS X16 X16 X1 *)
  0x9b0c7d01;       (* arm_MUL X1 X8 X12 *)
  0xba030231;       (* arm_ADCS X17 X17 X3 *)
  0x9b0c7d23;       (* arm_MUL X3 X9 X12 *)
  0xba010273;       (* arm_ADCS X19 X19 X1 *)
  0x9b0c7d41;       (* arm_MUL X1 X10 X12 *)
  0xba030294;       (* arm_ADCS X20 X20 X3 *)
  0x9bcc7c83;       (* arm_UMULH X3 X4 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9bcc7ca1;       (* arm_UMULH X1 X5 X12 *)
  0x9a1f03f6;       (* arm_ADC X22 XZR XZR *)
  0xab0301ef;       (* arm_ADDS X15 X15 X3 *)
  0x9bcc7cc3;       (* arm_UMULH X3 X6 X12 *)
  0xba010210;       (* arm_ADCS X16 X16 X1 *)
  0x9bcc7ce1;       (* arm_UMULH X1 X7 X12 *)
  0xba030231;       (* arm_ADCS X17 X17 X3 *)
  0x9bcc7d03;       (* arm_UMULH X3 X8 X12 *)
  0xba010273;       (* arm_ADCS X19 X19 X1 *)
  0x9bcc7d21;       (* arm_UMULH X1 X9 X12 *)
  0xba030294;       (* arm_ADCS X20 X20 X3 *)
  0x9bcc7d43;       (* arm_UMULH X3 X10 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9a0302d6;       (* arm_ADC X22 X22 X3 *)
  0xa941304b;       (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&16))) *)
  0x9b0b7c81;       (* arm_MUL X1 X4 X11 *)
  0x9b0b7ca3;       (* arm_MUL X3 X5 X11 *)
  0xab0101ef;       (* arm_ADDS X15 X15 X1 *)
  0x9b0b7cc1;       (* arm_MUL X1 X6 X11 *)
  0xba030210;       (* arm_ADCS X16 X16 X3 *)
  0x9b0b7ce3;       (* arm_MUL X3 X7 X11 *)
  0xba010231;       (* arm_ADCS X17 X17 X1 *)
  0x9b0b7d01;       (* arm_MUL X1 X8 X11 *)
  0xba030273;       (* arm_ADCS X19 X19 X3 *)
  0x9b0b7d23;       (* arm_MUL X3 X9 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9b0b7d41;       (* arm_MUL X1 X10 X11 *)
  0xba0302b5;       (* arm_ADCS X21 X21 X3 *)
  0x9bcb7c83;       (* arm_UMULH X3 X4 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9bcb7ca1;       (* arm_UMULH X1 X5 X11 *)
  0x9a1f03f7;       (* arm_ADC X23 XZR XZR *)
  0xab030210;       (* arm_ADDS X16 X16 X3 *)
  0x9bcb7cc3;       (* arm_UMULH X3 X6 X11 *)
  0xba010231;       (* arm_ADCS X17 X17 X1 *)
  0x9bcb7ce1;       (* arm_UMULH X1 X7 X11 *)
  0xba030273;       (* arm_ADCS X19 X19 X3 *)
  0x9bcb7d03;       (* arm_UMULH X3 X8 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9bcb7d21;       (* arm_UMULH X1 X9 X11 *)
  0xba0302b5;       (* arm_ADCS X21 X21 X3 *)
  0x9bcb7d43;       (* arm_UMULH X3 X10 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9a0302f7;       (* arm_ADC X23 X23 X3 *)
  0x9b0c7c81;       (* arm_MUL X1 X4 X12 *)
  0x9b0c7ca3;       (* arm_MUL X3 X5 X12 *)
  0xab010210;       (* arm_ADDS X16 X16 X1 *)
  0x9b0c7cc1;       (* arm_MUL X1 X6 X12 *)
  0xba030231;       (* arm_ADCS X17 X17 X3 *)
  0x9b0c7ce3;       (* arm_MUL X3 X7 X12 *)
  0xba010273;       (* arm_ADCS X19 X19 X1 *)
  0x9b0c7d01;       (* arm_MUL X1 X8 X12 *)
  0xba030294;       (* arm_ADCS X20 X20 X3 *)
  0x9b0c7d23;       (* arm_MUL X3 X9 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9b0c7d41;       (* arm_MUL X1 X10 X12 *)
  0xba0302d6;       (* arm_ADCS X22 X22 X3 *)
  0x9bcc7c83;       (* arm_UMULH X3 X4 X12 *)
  0xba0102f7;       (* arm_ADCS X23 X23 X1 *)
  0x9bcc7ca1;       (* arm_UMULH X1 X5 X12 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab030231;       (* arm_ADDS X17 X17 X3 *)
  0x9bcc7cc3;       (* arm_UMULH X3 X6 X12 *)
  0xba010273;       (* arm_ADCS X19 X19 X1 *)
  0x9bcc7ce1;       (* arm_UMULH X1 X7 X12 *)
  0xba030294;       (* arm_ADCS X20 X20 X3 *)
  0x9bcc7d03;       (* arm_UMULH X3 X8 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9bcc7d21;       (* arm_UMULH X1 X9 X12 *)
  0xba0302d6;       (* arm_ADCS X22 X22 X3 *)
  0x9bcc7d43;       (* arm_UMULH X3 X10 X12 *)
  0xba0102f7;       (* arm_ADCS X23 X23 X1 *)
  0x9a030318;       (* arm_ADC X24 X24 X3 *)
  0xa942304b;       (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&32))) *)
  0x9b0b7c81;       (* arm_MUL X1 X4 X11 *)
  0x9b0b7ca3;       (* arm_MUL X3 X5 X11 *)
  0xab010231;       (* arm_ADDS X17 X17 X1 *)
  0x9b0b7cc1;       (* arm_MUL X1 X6 X11 *)
  0xba030273;       (* arm_ADCS X19 X19 X3 *)
  0x9b0b7ce3;       (* arm_MUL X3 X7 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9b0b7d01;       (* arm_MUL X1 X8 X11 *)
  0xba0302b5;       (* arm_ADCS X21 X21 X3 *)
  0x9b0b7d23;       (* arm_MUL X3 X9 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9b0b7d41;       (* arm_MUL X1 X10 X11 *)
  0xba0302f7;       (* arm_ADCS X23 X23 X3 *)
  0x9bcb7c83;       (* arm_UMULH X3 X4 X11 *)
  0xba010318;       (* arm_ADCS X24 X24 X1 *)
  0x9bcb7ca1;       (* arm_UMULH X1 X5 X11 *)
  0x9a1f03f9;       (* arm_ADC X25 XZR XZR *)
  0xab030273;       (* arm_ADDS X19 X19 X3 *)
  0x9bcb7cc3;       (* arm_UMULH X3 X6 X11 *)
  0xba010294;       (* arm_ADCS X20 X20 X1 *)
  0x9bcb7ce1;       (* arm_UMULH X1 X7 X11 *)
  0xba0302b5;       (* arm_ADCS X21 X21 X3 *)
  0x9bcb7d03;       (* arm_UMULH X3 X8 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9bcb7d21;       (* arm_UMULH X1 X9 X11 *)
  0xba0302f7;       (* arm_ADCS X23 X23 X3 *)
  0x9bcb7d43;       (* arm_UMULH X3 X10 X11 *)
  0xba010318;       (* arm_ADCS X24 X24 X1 *)
  0x9a030339;       (* arm_ADC X25 X25 X3 *)
  0x9b0c7c81;       (* arm_MUL X1 X4 X12 *)
  0x9b0c7ca3;       (* arm_MUL X3 X5 X12 *)
  0xab010273;       (* arm_ADDS X19 X19 X1 *)
  0x9b0c7cc1;       (* arm_MUL X1 X6 X12 *)
  0xba030294;       (* arm_ADCS X20 X20 X3 *)
  0x9b0c7ce3;       (* arm_MUL X3 X7 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9b0c7d01;       (* arm_MUL X1 X8 X12 *)
  0xba0302d6;       (* arm_ADCS X22 X22 X3 *)
  0x9b0c7d23;       (* arm_MUL X3 X9 X12 *)
  0xba0102f7;       (* arm_ADCS X23 X23 X1 *)
  0x9b0c7d41;       (* arm_MUL X1 X10 X12 *)
  0xba030318;       (* arm_ADCS X24 X24 X3 *)
  0x9bcc7c83;       (* arm_UMULH X3 X4 X12 *)
  0xba010339;       (* arm_ADCS X25 X25 X1 *)
  0x9bcc7ca1;       (* arm_UMULH X1 X5 X12 *)
  0x9a1f03fa;       (* arm_ADC X26 XZR XZR *)
  0xab030294;       (* arm_ADDS X20 X20 X3 *)
  0x9bcc7cc3;       (* arm_UMULH X3 X6 X12 *)
  0xba0102b5;       (* arm_ADCS X21 X21 X1 *)
  0x9bcc7ce1;       (* arm_UMULH X1 X7 X12 *)
  0xba0302d6;       (* arm_ADCS X22 X22 X3 *)
  0x9bcc7d03;       (* arm_UMULH X3 X8 X12 *)
  0xba0102f7;       (* arm_ADCS X23 X23 X1 *)
  0x9bcc7d21;       (* arm_UMULH X1 X9 X12 *)
  0xba030318;       (* arm_ADCS X24 X24 X3 *)
  0x9bcc7d43;       (* arm_UMULH X3 X10 X12 *)
  0xba010339;       (* arm_ADCS X25 X25 X1 *)
  0x9a03035a;       (* arm_ADC X26 X26 X3 *)
  0xf940184b;       (* arm_LDR X11 X2 (Immediate_Offset (word 48)) *)
  0x9b0b7c81;       (* arm_MUL X1 X4 X11 *)
  0x9b0b7ca3;       (* arm_MUL X3 X5 X11 *)
  0xab010294;       (* arm_ADDS X20 X20 X1 *)
  0x9b0b7cc1;       (* arm_MUL X1 X6 X11 *)
  0xba0302b5;       (* arm_ADCS X21 X21 X3 *)
  0x9b0b7ce3;       (* arm_MUL X3 X7 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9b0b7d01;       (* arm_MUL X1 X8 X11 *)
  0xba0302f7;       (* arm_ADCS X23 X23 X3 *)
  0x9b0b7d23;       (* arm_MUL X3 X9 X11 *)
  0xba010318;       (* arm_ADCS X24 X24 X1 *)
  0x9b0b7d41;       (* arm_MUL X1 X10 X11 *)
  0xba030339;       (* arm_ADCS X25 X25 X3 *)
  0x9bcb7c83;       (* arm_UMULH X3 X4 X11 *)
  0xba01035a;       (* arm_ADCS X26 X26 X1 *)
  0x9bcb7ca1;       (* arm_UMULH X1 X5 X11 *)
  0x9a1f03fb;       (* arm_ADC X27 XZR XZR *)
  0xab0302b5;       (* arm_ADDS X21 X21 X3 *)
  0x9bcb7cc3;       (* arm_UMULH X3 X6 X11 *)
  0xba0102d6;       (* arm_ADCS X22 X22 X1 *)
  0x9bcb7ce1;       (* arm_UMULH X1 X7 X11 *)
  0xba0302f7;       (* arm_ADCS X23 X23 X3 *)
  0x9bcb7d03;       (* arm_UMULH X3 X8 X11 *)
  0xba010318;       (* arm_ADCS X24 X24 X1 *)
  0x9bcb7d21;       (* arm_UMULH X1 X9 X11 *)
  0xba030339;       (* arm_ADCS X25 X25 X3 *)
  0x9bcb7d43;       (* arm_UMULH X3 X10 X11 *)
  0xba01035a;       (* arm_ADCS X26 X26 X1 *)
  0x9a03037b;       (* arm_ADC X27 X27 X3 *)
  0xd29d8684;       (* arm_MOV X4 (rvalue (word 60468)) *)
  0xf2aa53c4;       (* arm_MOVK X4 (word 21150) 16 *)
  0xf2deb6a4;       (* arm_MOVK X4 (word 62901) 32 *)
  0xf2ee4384;       (* arm_MOVK X4 (word 29212) 48 *)
  0xd2985565;       (* arm_MOV X5 (rvalue (word 49835)) *)
  0xf2b91d25;       (* arm_MOVK X5 (word 51433) 16 *)
  0xf2dec6a5;       (* arm_MOVK X5 (word 63029) 32 *)
  0xf2ef4985;       (* arm_MOVK X5 (word 31308) 48 *)
  0xd284b7e6;       (* arm_MOV X6 (rvalue (word 9663)) *)
  0xf2a894e6;       (* arm_MOVK X6 (word 17575) 16 *)
  0xf2d25b26;       (* arm_MOVK X6 (word 37593) 32 *)
  0xf2fdd886;       (* arm_MOVK X6 (word 61124) 48 *)
  0xd28e0b07;       (* arm_MOV X7 (rvalue (word 28760)) *)
  0xf2a19ae7;       (* arm_MOVK X7 (word 3287) 16 *)
  0xf2c00047;       (* arm_MOVK X7 (word 2) 32 *)
  0x9b047f68;       (* arm_MUL X8 X27 X4 *)
  0x9bc47f69;       (* arm_UMULH X9 X27 X4 *)
  0x9b057f6c;       (* arm_MUL X12 X27 X5 *)
  0x9bc57f6a;       (* arm_UMULH X10 X27 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067f6c;       (* arm_MUL X12 X27 X6 *)
  0x9bc67f6b;       (* arm_UMULH X11 X27 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077f6c;       (* arm_MUL X12 X27 X7 *)
  0x9bc77f7b;       (* arm_UMULH X27 X27 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f037b;       (* arm_ADC X27 X27 XZR *)
  0xab080294;       (* arm_ADDS X20 X20 X8 *)
  0xba0902b5;       (* arm_ADCS X21 X21 X9 *)
  0xba0a02d6;       (* arm_ADCS X22 X22 X10 *)
  0xba0b02f7;       (* arm_ADCS X23 X23 X11 *)
  0xba1b0318;       (* arm_ADCS X24 X24 X27 *)
  0xba1f0339;       (* arm_ADCS X25 X25 XZR *)
  0xba1f035a;       (* arm_ADCS X26 X26 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab080294;       (* arm_ADDS X20 X20 X8 *)
  0xba0902b5;       (* arm_ADCS X21 X21 X9 *)
  0xba0a02d6;       (* arm_ADCS X22 X22 X10 *)
  0xba0b02f7;       (* arm_ADCS X23 X23 X11 *)
  0x9a1f0318;       (* arm_ADC X24 X24 XZR *)
  0x9b047f48;       (* arm_MUL X8 X26 X4 *)
  0x9bc47f49;       (* arm_UMULH X9 X26 X4 *)
  0x9b057f4c;       (* arm_MUL X12 X26 X5 *)
  0x9bc57f4a;       (* arm_UMULH X10 X26 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067f4c;       (* arm_MUL X12 X26 X6 *)
  0x9bc67f4b;       (* arm_UMULH X11 X26 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077f4c;       (* arm_MUL X12 X26 X7 *)
  0x9bc77f5a;       (* arm_UMULH X26 X26 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f035a;       (* arm_ADC X26 X26 XZR *)
  0xab080273;       (* arm_ADDS X19 X19 X8 *)
  0xba090294;       (* arm_ADCS X20 X20 X9 *)
  0xba0a02b5;       (* arm_ADCS X21 X21 X10 *)
  0xba0b02d6;       (* arm_ADCS X22 X22 X11 *)
  0xba1a02f7;       (* arm_ADCS X23 X23 X26 *)
  0xba1f0318;       (* arm_ADCS X24 X24 XZR *)
  0xba1f0339;       (* arm_ADCS X25 X25 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab080273;       (* arm_ADDS X19 X19 X8 *)
  0xba090294;       (* arm_ADCS X20 X20 X9 *)
  0xba0a02b5;       (* arm_ADCS X21 X21 X10 *)
  0xba0b02d6;       (* arm_ADCS X22 X22 X11 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0x9b047f28;       (* arm_MUL X8 X25 X4 *)
  0x9bc47f29;       (* arm_UMULH X9 X25 X4 *)
  0x9b057f2c;       (* arm_MUL X12 X25 X5 *)
  0x9bc57f2a;       (* arm_UMULH X10 X25 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067f2c;       (* arm_MUL X12 X25 X6 *)
  0x9bc67f2b;       (* arm_UMULH X11 X25 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077f2c;       (* arm_MUL X12 X25 X7 *)
  0x9bc77f39;       (* arm_UMULH X25 X25 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f0339;       (* arm_ADC X25 X25 XZR *)
  0xab080231;       (* arm_ADDS X17 X17 X8 *)
  0xba090273;       (* arm_ADCS X19 X19 X9 *)
  0xba0a0294;       (* arm_ADCS X20 X20 X10 *)
  0xba0b02b5;       (* arm_ADCS X21 X21 X11 *)
  0xba1902d6;       (* arm_ADCS X22 X22 X25 *)
  0xba1f02f7;       (* arm_ADCS X23 X23 XZR *)
  0xba1f0318;       (* arm_ADCS X24 X24 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab080231;       (* arm_ADDS X17 X17 X8 *)
  0xba090273;       (* arm_ADCS X19 X19 X9 *)
  0xba0a0294;       (* arm_ADCS X20 X20 X10 *)
  0xba0b02b5;       (* arm_ADCS X21 X21 X11 *)
  0x9a1f02d6;       (* arm_ADC X22 X22 XZR *)
  0x9b047f08;       (* arm_MUL X8 X24 X4 *)
  0x9bc47f09;       (* arm_UMULH X9 X24 X4 *)
  0x9b057f0c;       (* arm_MUL X12 X24 X5 *)
  0x9bc57f0a;       (* arm_UMULH X10 X24 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067f0c;       (* arm_MUL X12 X24 X6 *)
  0x9bc67f0b;       (* arm_UMULH X11 X24 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077f0c;       (* arm_MUL X12 X24 X7 *)
  0x9bc77f18;       (* arm_UMULH X24 X24 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f0318;       (* arm_ADC X24 X24 XZR *)
  0xab080210;       (* arm_ADDS X16 X16 X8 *)
  0xba090231;       (* arm_ADCS X17 X17 X9 *)
  0xba0a0273;       (* arm_ADCS X19 X19 X10 *)
  0xba0b0294;       (* arm_ADCS X20 X20 X11 *)
  0xba1802b5;       (* arm_ADCS X21 X21 X24 *)
  0xba1f02d6;       (* arm_ADCS X22 X22 XZR *)
  0xba1f02f7;       (* arm_ADCS X23 X23 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab080210;       (* arm_ADDS X16 X16 X8 *)
  0xba090231;       (* arm_ADCS X17 X17 X9 *)
  0xba0a0273;       (* arm_ADCS X19 X19 X10 *)
  0xba0b0294;       (* arm_ADCS X20 X20 X11 *)
  0x9a1f02b5;       (* arm_ADC X21 X21 XZR *)
  0x9b047ee8;       (* arm_MUL X8 X23 X4 *)
  0x9bc47ee9;       (* arm_UMULH X9 X23 X4 *)
  0x9b057eec;       (* arm_MUL X12 X23 X5 *)
  0x9bc57eea;       (* arm_UMULH X10 X23 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067eec;       (* arm_MUL X12 X23 X6 *)
  0x9bc67eeb;       (* arm_UMULH X11 X23 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077eec;       (* arm_MUL X12 X23 X7 *)
  0x9bc77ef7;       (* arm_UMULH X23 X23 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f02f7;       (* arm_ADC X23 X23 XZR *)
  0xab0801ef;       (* arm_ADDS X15 X15 X8 *)
  0xba090210;       (* arm_ADCS X16 X16 X9 *)
  0xba0a0231;       (* arm_ADCS X17 X17 X10 *)
  0xba0b0273;       (* arm_ADCS X19 X19 X11 *)
  0xba170294;       (* arm_ADCS X20 X20 X23 *)
  0xba1f02b5;       (* arm_ADCS X21 X21 XZR *)
  0xba1f02d6;       (* arm_ADCS X22 X22 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab0801ef;       (* arm_ADDS X15 X15 X8 *)
  0xba090210;       (* arm_ADCS X16 X16 X9 *)
  0xba0a0231;       (* arm_ADCS X17 X17 X10 *)
  0xba0b0273;       (* arm_ADCS X19 X19 X11 *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0x9b047ec8;       (* arm_MUL X8 X22 X4 *)
  0x9bc47ec9;       (* arm_UMULH X9 X22 X4 *)
  0x9b057ecc;       (* arm_MUL X12 X22 X5 *)
  0x9bc57eca;       (* arm_UMULH X10 X22 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067ecc;       (* arm_MUL X12 X22 X6 *)
  0x9bc67ecb;       (* arm_UMULH X11 X22 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077ecc;       (* arm_MUL X12 X22 X7 *)
  0x9bc77ed6;       (* arm_UMULH X22 X22 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f02d6;       (* arm_ADC X22 X22 XZR *)
  0xab0801ce;       (* arm_ADDS X14 X14 X8 *)
  0xba0901ef;       (* arm_ADCS X15 X15 X9 *)
  0xba0a0210;       (* arm_ADCS X16 X16 X10 *)
  0xba0b0231;       (* arm_ADCS X17 X17 X11 *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0xba1f0294;       (* arm_ADCS X20 X20 XZR *)
  0xba1f02b5;       (* arm_ADCS X21 X21 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab0801ce;       (* arm_ADDS X14 X14 X8 *)
  0xba0901ef;       (* arm_ADCS X15 X15 X9 *)
  0xba0a0210;       (* arm_ADCS X16 X16 X10 *)
  0xba0b0231;       (* arm_ADCS X17 X17 X11 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0x9b047ea8;       (* arm_MUL X8 X21 X4 *)
  0x9bc47ea9;       (* arm_UMULH X9 X21 X4 *)
  0x9b057eac;       (* arm_MUL X12 X21 X5 *)
  0x9bc57eaa;       (* arm_UMULH X10 X21 X5 *)
  0xab0c0129;       (* arm_ADDS X9 X9 X12 *)
  0x9b067eac;       (* arm_MUL X12 X21 X6 *)
  0x9bc67eab;       (* arm_UMULH X11 X21 X6 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x9b077eac;       (* arm_MUL X12 X21 X7 *)
  0x9bc77eb5;       (* arm_UMULH X21 X21 X7 *)
  0xba0c016b;       (* arm_ADCS X11 X11 X12 *)
  0x9a1f02b5;       (* arm_ADC X21 X21 XZR *)
  0xab0801ad;       (* arm_ADDS X13 X13 X8 *)
  0xba0901ce;       (* arm_ADCS X14 X14 X9 *)
  0xba0a01ef;       (* arm_ADCS X15 X15 X10 *)
  0xba0b0210;       (* arm_ADCS X16 X16 X11 *)
  0xba150231;       (* arm_ADCS X17 X17 X21 *)
  0xba1f0273;       (* arm_ADCS X19 X19 XZR *)
  0xba1f0294;       (* arm_ADCS X20 X20 XZR *)
  0x9a9f2088;       (* arm_CSEL X8 X4 XZR Condition_CS *)
  0x9a9f20a9;       (* arm_CSEL X9 X5 XZR Condition_CS *)
  0x9a9f20ca;       (* arm_CSEL X10 X6 XZR Condition_CS *)
  0x9a9f20eb;       (* arm_CSEL X11 X7 XZR Condition_CS *)
  0xab0801ad;       (* arm_ADDS X13 X13 X8 *)
  0xba0901ce;       (* arm_ADCS X14 X14 X9 *)
  0xba0a01ef;       (* arm_ADCS X15 X15 X10 *)
  0xba0b0210;       (* arm_ADCS X16 X16 X11 *)
  0x9a1f0231;       (* arm_ADC X17 X17 XZR *)
  0x93c408a4;       (* arm_EXTR X4 X5 X4 2 *)
  0x93c508c5;       (* arm_EXTR X5 X6 X5 2 *)
  0x93c608e6;       (* arm_EXTR X6 X7 X6 2 *)
  0xd342fce7;       (* arm_LSR X7 X7 2 *)
  0xd37efe88;       (* arm_LSR X8 X20 62 *)
  0x9240f694;       (* arm_AND X20 X20 (rvalue (word 4611686018427387903)) *)
  0x9b047d09;       (* arm_MUL X9 X8 X4 *)
  0x9bc47d0a;       (* arm_UMULH X10 X8 X4 *)
  0x9b057d01;       (* arm_MUL X1 X8 X5 *)
  0x9bc57d0b;       (* arm_UMULH X11 X8 X5 *)
  0xab01014a;       (* arm_ADDS X10 X10 X1 *)
  0x9b067d01;       (* arm_MUL X1 X8 X6 *)
  0x9bc67d0c;       (* arm_UMULH X12 X8 X6 *)
  0xba01016b;       (* arm_ADCS X11 X11 X1 *)
  0x9b077d01;       (* arm_MUL X1 X8 X7 *)
  0x9a01018c;       (* arm_ADC X12 X12 X1 *)
  0xab0901ad;       (* arm_ADDS X13 X13 X9 *)
  0xba0a01ce;       (* arm_ADCS X14 X14 X10 *)
  0xba0b01ef;       (* arm_ADCS X15 X15 X11 *)
  0xba0c0210;       (* arm_ADCS X16 X16 X12 *)
  0xba1f0231;       (* arm_ADCS X17 X17 XZR *)
  0xba1f0273;       (* arm_ADCS X19 X19 XZR *)
  0x9a1f0294;       (* arm_ADC X20 X20 XZR *)
  0xd2f80001;       (* arm_MOVZ X1 (word 49152) 48 *)
  0xab0401a4;       (* arm_ADDS X4 X13 X4 *)
  0xba0501c5;       (* arm_ADCS X5 X14 X5 *)
  0xba0601e6;       (* arm_ADCS X6 X15 X6 *)
  0xba070207;       (* arm_ADCS X7 X16 X7 *)
  0xba1f0229;       (* arm_ADCS X9 X17 XZR *)
  0xba1f026a;       (* arm_ADCS X10 X19 XZR *)
  0xba01028b;       (* arm_ADCS X11 X20 X1 *)
  0x9a8d208d;       (* arm_CSEL X13 X4 X13 Condition_CS *)
  0x9a8e20ae;       (* arm_CSEL X14 X5 X14 Condition_CS *)
  0x9a8f20cf;       (* arm_CSEL X15 X6 X15 Condition_CS *)
  0x9a9020f0;       (* arm_CSEL X16 X7 X16 Condition_CS *)
  0x9a912131;       (* arm_CSEL X17 X9 X17 Condition_CS *)
  0x9a932153;       (* arm_CSEL X19 X10 X19 Condition_CS *)
  0x9a942174;       (* arm_CSEL X20 X11 X20 Condition_CS *)
  0xa900380d;       (* arm_STP X13 X14 X0 (Immediate_Offset (iword (&0))) *)
  0xa901400f;       (* arm_STP X15 X16 X0 (Immediate_Offset (iword (&16))) *)
  0xa9024c11;       (* arm_STP X17 X19 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001814;       (* arm_STR X20 X0 (Immediate_Offset (word 48)) *)
  0xa9447ffb;       (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&64))) *)
  0xa9436bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c553f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&80))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MADD_N448_EXEC = ARM_MK_EXEC_RULE bignum_madd_n448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas and tactics for the reduction steps. A step folds the top digit h  *)
(* of the 7-digit state [m0;...;m6] (h = m6) into the next digit w and the   *)
(* rest of the state using 2^448 == 4 * c (mod n_448), c = 2^446 - n_448,    *)
(* forming B + 2^448 * cf = [w;m0;...;m5] + h * 4 * c, and then adding       *)
(* 4 * c to the bottom 5 digits of B if cf.                                  *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_CSEL_0 = prove
 (`!b k. val(if b then word k else word 0:int64) = bitval b * k MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; VAL_WORD_0; VAL_WORD; DIMINDEX_64]);;

let N448_FOLD_LEMMA = prove
 (`!l t b blo bhi clo cf cc k.
        l < 2 EXP 448 /\ t < 2 EXP 290 /\ k < 2 EXP 226 /\
        b = blo + 2 EXP 320 * bhi /\ blo < 2 EXP 320 /\
        b + 2 EXP 448 * bitval cf = l + t /\
        clo + 2 EXP 320 * bitval cc = blo + bitval cf * k
        ==> clo + 2 EXP 320 * bhi + 2 EXP 448 * bitval cf =
            l + t + bitval cf * k`,
  REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `cf:bool` THEN BOOL_CASES_TAC `cc:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

let N448_CONG_STEP = prove
 (`!a q (w:int64) m l.
        a + 4 * q * n_448 = val w + 2 EXP 64 * m
        ==> (m == bignum_of_wordlist l) (mod n_448)
            ==> (a == bignum_of_wordlist (CONS w l)) (mod n_448)`,
  REWRITE_TAC[bignum_of_wordlist] THEN NUMBER_TAC);;

(*** Simulate one 28-instruction step from the start of the current
 *** simulation, with state digits named by mns and next digit wn, leaving
 *** new + 4 * (val m6 + bitval cf) * n_448 = val w + 2^64 * [m0;...;m6]
 ***)

let N448_LAZY_STEP_TAC execth mns wn =
  let sn i = "sum_s" ^ string_of_int i in
  let wl l = "bignum_of_wordlist[" ^ String.concat ";" l ^ "]" in
  let twords = wl ("mullo_s1" :: map sn [5;8;11;12])
  and bwords = wl (map sn (13--19))
  and blo = wl (map sn (13--17))
  and bhi = wl (map sn [18;19])
  and cwords = wl (map sn (24--28))
  and nwords = wl (map sn ((24--28) @ [18;19]))
  and mlo = wl (map (fun s -> "(" ^ s ^ ":int64)") (butlast mns))
  and mall = wl (map (fun s -> "(" ^ s ^ ":int64)") mns)
  and h = "(" ^ last mns ^ ":int64)"
  and w = "(" ^ wn ^ ":int64)"
  and kk = "0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34" in
  let tm s = parse_term s in
  let tfact = tm(twords ^ " = val " ^ h ^ " * " ^ kk)
  and bfact = tm(bwords ^ " + 2 EXP 448 * bitval carry_s19 = (val " ^ w ^
                 " + 2 EXP 64 * " ^ mlo ^ ") + " ^ twords)
  and cfact = tm(cwords ^ " + 2 EXP 320 * bitval carry_s28 = " ^ blo ^
                 " + bitval carry_s19 * " ^ kk)
  and lemma_inst = map tm
   ["val " ^ w ^ " + 2 EXP 64 * " ^ mlo; twords; bwords; blo; bhi; cwords;
    "carry_s19:bool"; "carry_s28:bool"; kk]
  and final = tm(nwords ^ " + 4 * (val " ^ h ^
                 " + bitval carry_s19) * n_448 = val " ^ w ^
                 " + 2 EXP 64 * " ^ mall)
  and tlhs = tm twords in
  ARM_ACCSTEPS_TAC execth [1;3;5;6;8;9;11;12] (1--12) THEN
  SUBGOAL_THEN tfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ARM_ACCSTEPS_TAC execth ((13--19) @ (24--28)) (13--28) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_CSEL_0]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC NUM_EXP_CONV))) THEN
  SUBGOAL_THEN bfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN cfact ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE o
      map (CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM REAL_OF_NUM_MUL])))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  MP_TAC(SPECL lemma_inst N448_FOLD_LEMMA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN BOUNDER_TAC[];
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = tlhs
        then SUBST1_TAC th else NO_TAC) THEN
      MP_TAC(ISPEC (tm h) VAL_BOUND_64) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN BOUNDER_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN final ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      is_eq c &&
      (can (find_term ((=) `carry_s19:bool`)) c || lhand c = tlhs)))) THEN
    REWRITE_TAC[bignum_of_wordlist; n_448] THEN ARITH_TAC;
    ALL_TAC];;

(*** After ENSURES_FINAL_STATE_TAC, deduce the congruence for the new state
 *** from the step equation and the congruence for the old one (trivial if
 *** the old state digits are literally the right ones, the first step).
 ***)

let N448_CONG_STEP_TAC first =
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP N448_CONG_STEP o check (fun th ->
    can (term_match [] `(a:num) + 4 * (q:num) * n_448 = (b:num)`)
        (concl th))) THEN
  (if first then REWRITE_TAC[CONG_REFL] else ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The final reduction of [d6;...;d0] < 2^448 modulo n_448, starting with    *)
(* the digits of 4 * c in X4..X7, until after the stores, which is k + 42    *)
(* instructions.                                                             *)
(* ------------------------------------------------------------------------- *)

let N448_FINAL_TAC execth k =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i)
  and ml i = "mullo_s" ^ string_of_int (k + i) in
  let tm s = parse_term s in
  let tword = tm("bignum_of_wordlist[" ^ ml 7 ^ ";" ^ sn 11 ^ ";" ^
                 sn 14 ^ ";" ^ sn 16 ^ "]")
  and vlist = "[" ^ String.concat ";" (map sn (17--23)) ^ "]"
  and wcarry = tm(cn 31 ^ ":bool") in
  let vword = tm("bignum_of_wordlist" ^ vlist) in
  let qtm = `&(val(word_ushr (d6:int64) 62)):real` in
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) [7;9;11;12;14;15;16])
                   (1--(k+16)) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`(&):num->real`,tword),
                      mk_binop `( * ):real->real->real` qtm
                       `&13818066809895115352007386748515426880336692474882178609894547503885:real`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a + b * (c + d * (e + f * (g + h * &0))):real = x
    ==> a = x - b * c - b * d * e - b * d * f * g`) o
   REWRITE_RULE[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] o
   check (is_eq o concl)) THEN
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) (17--23))
                   ((k+17)--(k+23)) THEN
  SUBGOAL_THEN
   `&(val(word_and (d6:int64) (word 4611686018427387903))):real =
    &(val d6) - &2 pow 62 * &(val(word_ushr d6 62))`
  ASSUME_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`(&):num->real`,vword),
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]) -
      &(val(word_ushr (d6:int64) 62)) * &n_448`))
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_and d6 (word 4611686018427387903)]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 7,`:int64`)))
      then REWRITE_TAC[th] else NO_TAC) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 7,`:int64`)))
      then ALL_TAC else NO_TAC)] THEN
  ABBREV_TAC (mk_eq(`v:num`,vword)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v < 2 * n_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_and d6 (word 4611686018427387903)]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  DISCH_TAC THEN
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) (25--31))
                   ((k+24)--(k+31)) THEN
  SUBGOAL_THEN (mk_iff(wcarry,`n_448 <= v`)) ASSUME_TAC THENL
   [SUBGOAL_THEN
     `n_448 <= v <=> 2 EXP 448 <= v + (2 EXP 448 - n_448)`
    SUBST1_TAC THENL [REWRITE_TAC[n_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "v" THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC execth ((k+32)--(k+42)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int(k+42)) THEN
  UNDISCH_TAC
   `v + val (word_ushr (d6:int64) 62) * n_448 =
    bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [`v:num`; `n_448`] MOD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC `n_448 <= v` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "v" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[n_448] THEN REAL_ARITH_TAC;;

let BIGNUM_MADD_N448_CORRECT = time prove
 (`!z x m y n c r pc.
      nonoverlapping (word pc,0x77c) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_madd_n448_mc /\
                read PC s = word(pc + 0x14) /\
                C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read PC s = word (pc + 0x764) /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23;
                      X24; X25; X26; X27] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `m:num`; `y:int64`; `n:num`;
    `c:int64`; `r:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** The multiply-add x * y + c, in X13..X17 and X19..X27 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x3ac`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        bignum_of_wordlist
         [read X13 s; read X14 s; read X15 s; read X16 s; read X17 s;
          read X19 s; read X20 s; read X21 s; read X22 s; read X23 s;
          read X24 s; read X25 s; read X26 s; read X27 s] =
        m * n + r` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "x_" `read(memory :> bytes(x,8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y_" `read(memory :> bytes(y,8 * 7)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "c_" `read(memory :> bytes(c,8 * 7)) s0` THEN
    ARM_ACCSTEPS_TAC BIGNUM_MADD_N448_EXEC (10--215) (1--230) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"; "r"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** Names for the digits of the product, low l0..l6, high h0..h6 ***)

  GHOST_INTRO_TAC `l0:int64` `read X13` THEN
  GHOST_INTRO_TAC `l1:int64` `read X14` THEN
  GHOST_INTRO_TAC `l2:int64` `read X15` THEN
  GHOST_INTRO_TAC `l3:int64` `read X16` THEN
  GHOST_INTRO_TAC `l4:int64` `read X17` THEN
  GHOST_INTRO_TAC `l5:int64` `read X19` THEN
  GHOST_INTRO_TAC `l6:int64` `read X20` THEN
  GHOST_INTRO_TAC `h0:int64` `read X21` THEN
  GHOST_INTRO_TAC `h1:int64` `read X22` THEN
  GHOST_INTRO_TAC `h2:int64` `read X23` THEN
  GHOST_INTRO_TAC `h3:int64` `read X24` THEN
  GHOST_INTRO_TAC `h4:int64` `read X25` THEN
  GHOST_INTRO_TAC `h5:int64` `read X26` THEN
  GHOST_INTRO_TAC `h6:int64` `read X27` THEN
  GLOBALIZE_PRECONDITION_TAC THEN

  (*** Reduction step 1, folding in l6 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x41c`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\ read X14 s = l1 /\ read X15 s = l2 /\
        read X16 s = l3 /\ read X17 s = l4 /\ read X19 s = l5 /\
        (bignum_of_wordlist
          [read X20 s; read X21 s; read X22 s; read X23 s;
           read X24 s; read X25 s; read X26 s] ==
         bignum_of_wordlist[l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["h0";"h1";"h2";"h3";"h4";"h5";"h6"] "l6" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC true;
    ALL_TAC] THEN

  (*** Reduction step 2, folding in l5 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x48c`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\ read X14 s = l1 /\ read X15 s = l2 /\
        read X16 s = l3 /\ read X17 s = l4 /\
        (bignum_of_wordlist
          [read X19 s; read X20 s; read X21 s; read X22 s;
           read X23 s; read X24 s; read X25 s] ==
         bignum_of_wordlist[l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X20` THEN
    GHOST_INTRO_TAC `m1:int64` `read X21` THEN
    GHOST_INTRO_TAC `m2:int64` `read X22` THEN
    GHOST_INTRO_TAC `m3:int64` `read X23` THEN
    GHOST_INTRO_TAC `m4:int64` `read X24` THEN
    GHOST_INTRO_TAC `m5:int64` `read X25` THEN
    GHOST_INTRO_TAC `m6:int64` `read X26` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l5" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** Reduction step 3, folding in l4 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x4fc`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\ read X14 s = l1 /\ read X15 s = l2 /\
        read X16 s = l3 /\
        (bignum_of_wordlist
          [read X17 s; read X19 s; read X20 s; read X21 s;
           read X22 s; read X23 s; read X24 s] ==
         bignum_of_wordlist[l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X19` THEN
    GHOST_INTRO_TAC `m1:int64` `read X20` THEN
    GHOST_INTRO_TAC `m2:int64` `read X21` THEN
    GHOST_INTRO_TAC `m3:int64` `read X22` THEN
    GHOST_INTRO_TAC `m4:int64` `read X23` THEN
    GHOST_INTRO_TAC `m5:int64` `read X24` THEN
    GHOST_INTRO_TAC `m6:int64` `read X25` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l4" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** Reduction step 4, folding in l3 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x56c`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\ read X14 s = l1 /\ read X15 s = l2 /\
        (bignum_of_wordlist
          [read X16 s; read X17 s; read X19 s; read X20 s;
           read X21 s; read X22 s; read X23 s] ==
         bignum_of_wordlist[l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X17` THEN
    GHOST_INTRO_TAC `m1:int64` `read X19` THEN
    GHOST_INTRO_TAC `m2:int64` `read X20` THEN
    GHOST_INTRO_TAC `m3:int64` `read X21` THEN
    GHOST_INTRO_TAC `m4:int64` `read X22` THEN
    GHOST_INTRO_TAC `m5:int64` `read X23` THEN
    GHOST_INTRO_TAC `m6:int64` `read X24` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l3" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** Reduction step 5, folding in l2 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x5dc`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\ read X14 s = l1 /\
        (bignum_of_wordlist
          [read X15 s; read X16 s; read X17 s; read X19 s;
           read X20 s; read X21 s; read X22 s] ==
         bignum_of_wordlist
          [l2;l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X16` THEN
    GHOST_INTRO_TAC `m1:int64` `read X17` THEN
    GHOST_INTRO_TAC `m2:int64` `read X19` THEN
    GHOST_INTRO_TAC `m3:int64` `read X20` THEN
    GHOST_INTRO_TAC `m4:int64` `read X21` THEN
    GHOST_INTRO_TAC `m5:int64` `read X22` THEN
    GHOST_INTRO_TAC `m6:int64` `read X23` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l2" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** Reduction step 6, folding in l1 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x64c`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        read X13 s = l0 /\
        (bignum_of_wordlist
          [read X14 s; read X15 s; read X16 s; read X17 s;
           read X19 s; read X20 s; read X21 s] ==
         bignum_of_wordlist
          [l1;l2;l3;l4;l5;l6;h0;h1;h2;h3;h4;h5;h6]) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X15` THEN
    GHOST_INTRO_TAC `m1:int64` `read X16` THEN
    GHOST_INTRO_TAC `m2:int64` `read X17` THEN
    GHOST_INTRO_TAC `m3:int64` `read X19` THEN
    GHOST_INTRO_TAC `m4:int64` `read X20` THEN
    GHOST_INTRO_TAC `m5:int64` `read X21` THEN
    GHOST_INTRO_TAC `m6:int64` `read X22` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l1" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** Reduction step 7, folding in l0 ***)

  ENSURES_SEQUENCE_TAC `pc + 0x6bc`
   `\s. read X0 s = z /\
        read X4 s = word 0x721cf5b5529eec34 /\
        read X5 s = word 0x7a4cf635c8e9c2ab /\
        read X6 s = word 0xeec492d944a725bf /\
        read X7 s = word 0x20cd77058 /\
        (bignum_of_wordlist
          [read X13 s; read X14 s; read X15 s; read X16 s;
           read X17 s; read X19 s; read X20 s] ==
         m * n + r) (mod n_448)` THEN
  CONJ_TAC THENL
   [GHOST_INTRO_TAC `m0:int64` `read X14` THEN
    GHOST_INTRO_TAC `m1:int64` `read X15` THEN
    GHOST_INTRO_TAC `m2:int64` `read X16` THEN
    GHOST_INTRO_TAC `m3:int64` `read X17` THEN
    GHOST_INTRO_TAC `m4:int64` `read X19` THEN
    GHOST_INTRO_TAC `m5:int64` `read X20` THEN
    GHOST_INTRO_TAC `m6:int64` `read X21` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    ENSURES_INIT_TAC "s0" THEN
    N448_LAZY_STEP_TAC BIGNUM_MADD_N448_EXEC
      ["m0";"m1";"m2";"m3";"m4";"m5";"m6"] "l0" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m * n + r:num`)) THEN
    N448_CONG_STEP_TAC false;
    ALL_TAC] THEN

  (*** The final reduction ***)

  GHOST_INTRO_TAC `d0:int64` `read X13` THEN
  GHOST_INTRO_TAC `d1:int64` `read X14` THEN
  GHOST_INTRO_TAC `d2:int64` `read X15` THEN
  GHOST_INTRO_TAC `d3:int64` `read X16` THEN
  GHOST_INTRO_TAC `d4:int64` `read X17` THEN
  GHOST_INTRO_TAC `d5:int64` `read X19` THEN
  GHOST_INTRO_TAC `d6:int64` `read X20` THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [CONG]) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  N448_FINAL_TAC BIGNUM_MADD_N448_EXEC 0);;

let BIGNUM_MADD_N448_SUBROUTINE_CORRECT = time prove
 (`!z x m y n c r pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 80),80))
          [(word pc,0x77c); (x,8 * 7); (y,8 * 7); (c,8 * 7); (z,8 * 7)] /\
      nonoverlapping (word pc,0x77c) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_madd_n448_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x; y; c] s /\
                bignum_from_memory (x,7) s = m /\
                bignum_from_memory (y,7) s = n /\
                bignum_from_memory (c,7) s = r)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = (m * n + r) MOD n_448)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC BIGNUM_MADD_N448_EXEC BIGNUM_MADD_N448_CORRECT
    `[X19;X20;X21;X22;X23;X24;X25;X26;X27]` 80);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_madd_n448" subroutine_signatures)
    BIGNUM_MADD_N448_SUBROUTINE_CORRECT
    BIGNUM_MADD_N448_EXEC;;

let BIGNUM_MADD_N448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y c pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 80),80))
           [word pc,1916; x,8 * 7; y,8 * 7; c,8 * 7; z,8 * 7] /\
           nonoverlapping (word pc,1916) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_madd_n448_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y; c] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x y c z pc
                         (word_sub stackpointer (word 80))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; y,56; c,56; z,56;
                          word_sub stackpointer (word 80),80]
                         [z,56; word_sub stackpointer (word 80),80]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MADD_N448_EXEC);;
