(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The x448 function for curve448 (alternative version).                     *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "EC/x448.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/bignum_inv_p448.ml";;
needs "arm/proofs/utils/p448_radix56.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/curve448/curve448_x448_alt.o";;
 ****)

let curve448_x448_alt_mc = define_assert_from_elf
  "curve448_x448_alt_mc" "arm/curve448/curve448_x448_alt.o"
[
  0xa9b653f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &160))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa90473fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  0xa9057bfd;       (* arm_STP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  0x6d0627e8;       (* arm_STP D8 D9 SP (Immediate_Offset (iword (&96))) *)
  0x6d072fea;       (* arm_STP D10 D11 SP (Immediate_Offset (iword (&112))) *)
  0x6d0837ec;       (* arm_STP D12 D13 SP (Immediate_Offset (iword (&128))) *)
  0x6d093fee;       (* arm_STP D14 D15 SP (Immediate_Offset (iword (&144))) *)
  0xd11703ff;       (* arm_SUB SP SP (rvalue (word 1472)) *)
  0xf902bfe0;       (* arm_STR X0 SP (Immediate_Offset (word 1400)) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401829;       (* arm_LDR X9 X1 (Immediate_Offset (word 48)) *)
  0x911503ea;       (* arm_ADD X10 SP (rvalue (word 1344)) *)
  0xa9001143;       (* arm_STP X3 X4 X10 (Immediate_Offset (iword (&0))) *)
  0xa9011945;       (* arm_STP X5 X6 X10 (Immediate_Offset (iword (&16))) *)
  0xa9022147;       (* arm_STP X7 X8 X10 (Immediate_Offset (iword (&32))) *)
  0xf9001949;       (* arm_STR X9 X10 (Immediate_Offset (word 48)) *)
  0x910803e0;       (* arm_ADD X0 SP (rvalue (word 512)) *)
  0xa9401043;       (* arm_LDP X3 X4 X2 (Immediate_Offset (iword (&0))) *)
  0xa9411845;       (* arm_LDP X5 X6 X2 (Immediate_Offset (iword (&16))) *)
  0xa9422047;       (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&32))) *)
  0xf9401849;       (* arm_LDR X9 X2 (Immediate_Offset (word 48)) *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9240dc63;       (* arm_AND X3 X3 (rvalue (word 72057594037927935)) *)
  0x93c4c0a4;       (* arm_EXTR X4 X5 X4 48 *)
  0x9240dc84;       (* arm_AND X4 X4 (rvalue (word 72057594037927935)) *)
  0x93c5a0c5;       (* arm_EXTR X5 X6 X5 40 *)
  0x9240dca5;       (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  0x93c680e6;       (* arm_EXTR X6 X7 X6 32 *)
  0x9240dcc6;       (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  0x93c76107;       (* arm_EXTR X7 X8 X7 24 *)
  0x9240dce7;       (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  0x93c84128;       (* arm_EXTR X8 X9 X8 16 *)
  0x9240dd08;       (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  0xd348fd29;       (* arm_LSR X9 X9 8 *)
  0xa9100c0a;       (* arm_STP X10 X3 X0 (Immediate_Offset (iword (&256))) *)
  0xa9111404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&272))) *)
  0xa9121c06;       (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&288))) *)
  0xa9132408;       (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&304))) *)
  0xa9501003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&256))) *)
  0xa9511805;       (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&272))) *)
  0xa9522007;       (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&288))) *)
  0xa9532809;       (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&304))) *)
  0xa9081003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&128))) *)
  0xa9091805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&144))) *)
  0xa90a2007;       (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&160))) *)
  0xa90b2809;       (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&176))) *)
  0xa9001003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  0xa9022007;       (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&32))) *)
  0xa9032809;       (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&48))) *)
  0xd2800023;       (* arm_MOV X3 (rvalue (word 1)) *)
  0xa90c7c03;       (* arm_STP X3 XZR X0 (Immediate_Offset (iword (&192))) *)
  0xa90d7c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&208))) *)
  0xa90e7c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&224))) *)
  0xa90f7c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&240))) *)
  0xa9047c03;       (* arm_STP X3 XZR X0 (Immediate_Offset (iword (&64))) *)
  0xa9057c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&80))) *)
  0xa9067c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&96))) *)
  0xa9077c1f;       (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&112))) *)
  0x94000ac2;       (* arm_BL (word 11016) *)
  0xd28037d3;       (* arm_MOV X19 (rvalue (word 446)) *)
  0xd2800034;       (* arm_MOV X20 (rvalue (word 1)) *)
  0x911503e1;       (* arm_ADD X1 SP (rvalue (word 1344)) *)
  0xd346fe62;       (* arm_LSR X2 X19 6 *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0xf8627822;       (* arm_LDR X2 X1 (Shiftreg_Offset X2 3) *)
  0x9ad32442;       (* arm_LSRV X2 X2 X19 *)
  0x6f7c0400;       (* arm_USHR_VEC Q0 Q0 4 64 128 *)
  0x92400042;       (* arm_AND X2 X2 (rvalue (word 1)) *)
  0xeb14005f;       (* arm_CMP X2 X20 *)
  0xaa0203f4;       (* arm_MOV X20 X2 *)
  0xb27fdfe2;       (* arm_MOV X2 (rvalue (word 144115188075855870)) *)
  0xb27edbe3;       (* arm_MOV X3 (rvalue (word 144115188075855868)) *)
  0xa9401404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  0xa9441c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&64))) *)
  0xa9482408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&128))) *)
  0xa94c2c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&192))) *)
  0x8b06008c;       (* arm_ADD X12 X4 X6 *)
  0x8b0a010d;       (* arm_ADD X13 X8 X10 *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b020106;       (* arm_ADD X6 X8 X2 *)
  0xcb0a00c6;       (* arm_SUB X6 X6 X10 *)
  0x9a8c11a8;       (* arm_CSEL X8 X13 X12 Condition_NE *)
  0x9a8410ca;       (* arm_CSEL X10 X6 X4 Condition_NE *)
  0x9240dc8e;       (* arm_AND X14 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x9240dccf;       (* arm_AND X15 X6 (rvalue (word 72057594037927935)) *)
  0xd378fcc6;       (* arm_LSR X6 X6 56 *)
  0x8b0700b0;       (* arm_ADD X16 X5 X7 *)
  0x8b0b0131;       (* arm_ADD X17 X9 X11 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0x8b020127;       (* arm_ADD X7 X9 X2 *)
  0xcb0b00e7;       (* arm_SUB X7 X7 X11 *)
  0x9a901229;       (* arm_CSEL X9 X17 X16 Condition_NE *)
  0x9a8510eb;       (* arm_CSEL X11 X7 X5 Condition_NE *)
  0x8b0400a4;       (* arm_ADD X4 X5 X4 *)
  0x9240dc85;       (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b0600e6;       (* arm_ADD X6 X7 X6 *)
  0x9240dcc7;       (* arm_AND X7 X6 (rvalue (word 72057594037927935)) *)
  0xd378fcc6;       (* arm_LSR X6 X6 56 *)
  0xa9142408;       (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&320))) *)
  0xa9182c0a;       (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&384))) *)
  0xa90c43ec;       (* arm_STP X12 X16 SP (Immediate_Offset (iword (&192))) *)
  0x3dc033e1;       (* arm_LDR Q1 SP (Immediate_Offset (word 192)) *)
  0xa91047ed;       (* arm_STP X13 X17 SP (Immediate_Offset (iword (&256))) *)
  0x3dc043e2;       (* arm_LDR Q2 SP (Immediate_Offset (word 256)) *)
  0x4ec22823;       (* arm_TRN1 Q3 Q1 Q2 64 128 *)
  0x4e201c64;       (* arm_AND_VEC Q4 Q3 Q0 128 *)
  0x6f640463;       (* arm_USHR_VEC Q3 Q3 28 64 128 *)
  0x4e831883;       (* arm_UZP1 Q3 Q4 Q3 32 *)
  0x4ec26821;       (* arm_TRN2 Q1 Q1 Q2 64 128 *)
  0x4e201c22;       (* arm_AND_VEC Q2 Q1 Q0 128 *)
  0x6f640421;       (* arm_USHR_VEC Q1 Q1 28 64 128 *)
  0x4e811841;       (* arm_UZP1 Q1 Q2 Q1 32 *)
  0xa9412408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&16))) *)
  0xa9452c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&80))) *)
  0xa949340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&144))) *)
  0xa94d4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
  0x8b0a0115;       (* arm_ADD X21 X8 X10 *)
  0x8b100196;       (* arm_ADD X22 X12 X16 *)
  0x8b020108;       (* arm_ADD X8 X8 X2 *)
  0xcb0a0108;       (* arm_SUB X8 X8 X10 *)
  0x8b02018a;       (* arm_ADD X10 X12 X2 *)
  0xcb10014a;       (* arm_SUB X10 X10 X16 *)
  0x9a9512cc;       (* arm_CSEL X12 X22 X21 Condition_NE *)
  0x9a881150;       (* arm_CSEL X16 X10 X8 Condition_NE *)
  0x8b040104;       (* arm_ADD X4 X8 X4 *)
  0x9240dc88;       (* arm_AND X8 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b060146;       (* arm_ADD X6 X10 X6 *)
  0x9240dcca;       (* arm_AND X10 X6 (rvalue (word 72057594037927935)) *)
  0xd378fcc6;       (* arm_LSR X6 X6 56 *)
  0x8b0b0137;       (* arm_ADD X23 X9 X11 *)
  0x8b1101b8;       (* arm_ADD X24 X13 X17 *)
  0x8b020129;       (* arm_ADD X9 X9 X2 *)
  0xcb0b0129;       (* arm_SUB X9 X9 X11 *)
  0x8b0201ab;       (* arm_ADD X11 X13 X2 *)
  0xcb11016b;       (* arm_SUB X11 X11 X17 *)
  0x9a97130d;       (* arm_CSEL X13 X24 X23 Condition_NE *)
  0x9a891171;       (* arm_CSEL X17 X11 X9 Condition_NE *)
  0x8b040124;       (* arm_ADD X4 X9 X4 *)
  0x9240dc89;       (* arm_AND X9 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b060166;       (* arm_ADD X6 X11 X6 *)
  0x9240dccb;       (* arm_AND X11 X6 (rvalue (word 72057594037927935)) *)
  0xd378fcc6;       (* arm_LSR X6 X6 56 *)
  0xa915340c;       (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&336))) *)
  0xa9194410;       (* arm_STP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
  0xa90d5ff5;       (* arm_STP X21 X23 SP (Immediate_Offset (iword (&208))) *)
  0x3dc037e2;       (* arm_LDR Q2 SP (Immediate_Offset (word 208)) *)
  0xa91163f6;       (* arm_STP X22 X24 SP (Immediate_Offset (iword (&272))) *)
  0x3dc047e4;       (* arm_LDR Q4 SP (Immediate_Offset (word 272)) *)
  0x4ec42845;       (* arm_TRN1 Q5 Q2 Q4 64 128 *)
  0x4e201ca6;       (* arm_AND_VEC Q6 Q5 Q0 128 *)
  0x6f6404a5;       (* arm_USHR_VEC Q5 Q5 28 64 128 *)
  0x4e8518c5;       (* arm_UZP1 Q5 Q6 Q5 32 *)
  0x4ec46842;       (* arm_TRN2 Q2 Q2 Q4 64 128 *)
  0x4e201c44;       (* arm_AND_VEC Q4 Q2 Q0 128 *)
  0x6f640442;       (* arm_USHR_VEC Q2 Q2 28 64 128 *)
  0x4e821882;       (* arm_UZP1 Q2 Q4 Q2 32 *)
  0xa91527e8;       (* arm_STP X8 X9 SP (Immediate_Offset (iword (&336))) *)
  0xa9192fea;       (* arm_STP X10 X11 SP (Immediate_Offset (iword (&400))) *)
  0xa9422408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  0xa9462c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&96))) *)
  0xa94a340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&160))) *)
  0xa94e4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  0x8b0a0115;       (* arm_ADD X21 X8 X10 *)
  0x8b100196;       (* arm_ADD X22 X12 X16 *)
  0x8b030108;       (* arm_ADD X8 X8 X3 *)
  0xcb0a0108;       (* arm_SUB X8 X8 X10 *)
  0x8b030183;       (* arm_ADD X3 X12 X3 *)
  0xcb100063;       (* arm_SUB X3 X3 X16 *)
  0x9a9512ca;       (* arm_CSEL X10 X22 X21 Condition_NE *)
  0x9a88106c;       (* arm_CSEL X12 X3 X8 Condition_NE *)
  0x8b040104;       (* arm_ADD X4 X8 X4 *)
  0x9240dc88;       (* arm_AND X8 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b060063;       (* arm_ADD X3 X3 X6 *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0b0130;       (* arm_ADD X16 X9 X11 *)
  0x8b1101b7;       (* arm_ADD X23 X13 X17 *)
  0x8b020129;       (* arm_ADD X9 X9 X2 *)
  0xcb0b0129;       (* arm_SUB X9 X9 X11 *)
  0x8b0201ab;       (* arm_ADD X11 X13 X2 *)
  0xcb11016b;       (* arm_SUB X11 X11 X17 *)
  0x9a9012ed;       (* arm_CSEL X13 X23 X16 Condition_NE *)
  0x9a891171;       (* arm_CSEL X17 X11 X9 Condition_NE *)
  0x8b040124;       (* arm_ADD X4 X9 X4 *)
  0x9240dc89;       (* arm_AND X9 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b030163;       (* arm_ADD X3 X11 X3 *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0xa916340a;       (* arm_STP X10 X13 X0 (Immediate_Offset (iword (&352))) *)
  0xa91a440c;       (* arm_STP X12 X17 X0 (Immediate_Offset (iword (&416))) *)
  0xa90e43f5;       (* arm_STP X21 X16 SP (Immediate_Offset (iword (&224))) *)
  0x3dc03be4;       (* arm_LDR Q4 SP (Immediate_Offset (word 224)) *)
  0xa9125ff6;       (* arm_STP X22 X23 SP (Immediate_Offset (iword (&288))) *)
  0x3dc04be6;       (* arm_LDR Q6 SP (Immediate_Offset (word 288)) *)
  0x4ec62887;       (* arm_TRN1 Q7 Q4 Q6 64 128 *)
  0x4e201ce8;       (* arm_AND_VEC Q8 Q7 Q0 128 *)
  0x6f6404e7;       (* arm_USHR_VEC Q7 Q7 28 64 128 *)
  0x4e871907;       (* arm_UZP1 Q7 Q8 Q7 32 *)
  0x4ec66884;       (* arm_TRN2 Q4 Q4 Q6 64 128 *)
  0x4e201c86;       (* arm_AND_VEC Q6 Q4 Q0 128 *)
  0x6f640484;       (* arm_USHR_VEC Q4 Q4 28 64 128 *)
  0x4e8418c4;       (* arm_UZP1 Q4 Q6 Q4 32 *)
  0xa943300a;       (* arm_LDP X10 X12 X0 (Immediate_Offset (iword (&48))) *)
  0xa947400d;       (* arm_LDP X13 X16 X0 (Immediate_Offset (iword (&112))) *)
  0xa94b5411;       (* arm_LDP X17 X21 X0 (Immediate_Offset (iword (&176))) *)
  0xa94f5c16;       (* arm_LDP X22 X23 X0 (Immediate_Offset (iword (&240))) *)
  0x8b0d0158;       (* arm_ADD X24 X10 X13 *)
  0x8b160239;       (* arm_ADD X25 X17 X22 *)
  0x8b02014a;       (* arm_ADD X10 X10 X2 *)
  0xcb0d014a;       (* arm_SUB X10 X10 X13 *)
  0x8b02022d;       (* arm_ADD X13 X17 X2 *)
  0xcb1601ad;       (* arm_SUB X13 X13 X22 *)
  0x9a981331;       (* arm_CSEL X17 X25 X24 Condition_NE *)
  0x9a8a11b6;       (* arm_CSEL X22 X13 X10 Condition_NE *)
  0x8b040144;       (* arm_ADD X4 X10 X4 *)
  0x9240dc8a;       (* arm_AND X10 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b0301a3;       (* arm_ADD X3 X13 X3 *)
  0x9240dc6d;       (* arm_AND X13 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b10019a;       (* arm_ADD X26 X12 X16 *)
  0x8b1702bb;       (* arm_ADD X27 X21 X23 *)
  0x8b02018c;       (* arm_ADD X12 X12 X2 *)
  0xcb10018c;       (* arm_SUB X12 X12 X16 *)
  0x8b0202a2;       (* arm_ADD X2 X21 X2 *)
  0xcb170042;       (* arm_SUB X2 X2 X23 *)
  0x9a9a1370;       (* arm_CSEL X16 X27 X26 Condition_NE *)
  0x9a8c1055;       (* arm_CSEL X21 X2 X12 Condition_NE *)
  0x8b040184;       (* arm_ADD X4 X12 X4 *)
  0x9240dc8c;       (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b030042;       (* arm_ADD X2 X2 X3 *)
  0x9240dc43;       (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0xa9174011;       (* arm_STP X17 X16 X0 (Immediate_Offset (iword (&368))) *)
  0xa91b5416;       (* arm_STP X22 X21 X0 (Immediate_Offset (iword (&432))) *)
  0xa90f6bf8;       (* arm_STP X24 X26 SP (Immediate_Offset (iword (&240))) *)
  0x3dc03fe6;       (* arm_LDR Q6 SP (Immediate_Offset (word 240)) *)
  0xa9136ff9;       (* arm_STP X25 X27 SP (Immediate_Offset (iword (&304))) *)
  0x3dc04fe8;       (* arm_LDR Q8 SP (Immediate_Offset (word 304)) *)
  0x4ec828c9;       (* arm_TRN1 Q9 Q6 Q8 64 128 *)
  0x4e201d2a;       (* arm_AND_VEC Q10 Q9 Q0 128 *)
  0x6f640529;       (* arm_USHR_VEC Q9 Q9 28 64 128 *)
  0x4e891949;       (* arm_UZP1 Q9 Q10 Q9 32 *)
  0x4ec868c6;       (* arm_TRN2 Q6 Q6 Q8 64 128 *)
  0x4e201cc8;       (* arm_AND_VEC Q8 Q6 Q0 128 *)
  0x6f6404c6;       (* arm_USHR_VEC Q6 Q6 28 64 128 *)
  0x4e861906;       (* arm_UZP1 Q6 Q8 Q6 32 *)
  0xa91733ea;       (* arm_STP X10 X12 SP (Immediate_Offset (iword (&368))) *)
  0xa91b0fed;       (* arm_STP X13 X3 SP (Immediate_Offset (iword (&432))) *)
  0x8b0401c3;       (* arm_ADD X3 X14 X4 *)
  0xa91417e3;       (* arm_STP X3 X5 SP (Immediate_Offset (iword (&320))) *)
  0x8b040103;       (* arm_ADD X3 X8 X4 *)
  0xa91627e3;       (* arm_STP X3 X9 SP (Immediate_Offset (iword (&352))) *)
  0x8b0201e3;       (* arm_ADD X3 X15 X2 *)
  0xa9181fe3;       (* arm_STP X3 X7 SP (Immediate_Offset (iword (&384))) *)
  0x3dc063e8;       (* arm_LDR Q8 SP (Immediate_Offset (word 384)) *)
  0x3dc053ea;       (* arm_LDR Q10 SP (Immediate_Offset (word 320)) *)
  0x4eca290b;       (* arm_TRN1 Q11 Q8 Q10 64 128 *)
  0x4e201d6c;       (* arm_AND_VEC Q12 Q11 Q0 128 *)
  0x6f64056b;       (* arm_USHR_VEC Q11 Q11 28 64 128 *)
  0x4e8b198b;       (* arm_UZP1 Q11 Q12 Q11 32 *)
  0x4eca6908;       (* arm_TRN2 Q8 Q8 Q10 64 128 *)
  0x4e201d0a;       (* arm_AND_VEC Q10 Q8 Q0 128 *)
  0x6f640508;       (* arm_USHR_VEC Q8 Q8 28 64 128 *)
  0x4e881948;       (* arm_UZP1 Q8 Q10 Q8 32 *)
  0x3dc067ea;       (* arm_LDR Q10 SP (Immediate_Offset (word 400)) *)
  0x3dc057ec;       (* arm_LDR Q12 SP (Immediate_Offset (word 336)) *)
  0x4ecc294d;       (* arm_TRN1 Q13 Q10 Q12 64 128 *)
  0x4e201dae;       (* arm_AND_VEC Q14 Q13 Q0 128 *)
  0x6f6405ad;       (* arm_USHR_VEC Q13 Q13 28 64 128 *)
  0x4e8d19cd;       (* arm_UZP1 Q13 Q14 Q13 32 *)
  0x4ecc694a;       (* arm_TRN2 Q10 Q10 Q12 64 128 *)
  0x4e201d4c;       (* arm_AND_VEC Q12 Q10 Q0 128 *)
  0x6f64054a;       (* arm_USHR_VEC Q10 Q10 28 64 128 *)
  0x4e8a198a;       (* arm_UZP1 Q10 Q12 Q10 32 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0xa91a2fe2;       (* arm_STP X2 X11 SP (Immediate_Offset (iword (&416))) *)
  0x3dc06bec;       (* arm_LDR Q12 SP (Immediate_Offset (word 416)) *)
  0x3dc05bee;       (* arm_LDR Q14 SP (Immediate_Offset (word 352)) *)
  0x4ece298f;       (* arm_TRN1 Q15 Q12 Q14 64 128 *)
  0x4e201df0;       (* arm_AND_VEC Q16 Q15 Q0 128 *)
  0x6f6405ef;       (* arm_USHR_VEC Q15 Q15 28 64 128 *)
  0x4e8f1a0f;       (* arm_UZP1 Q15 Q16 Q15 32 *)
  0x4ece698c;       (* arm_TRN2 Q12 Q12 Q14 64 128 *)
  0x4e201d8e;       (* arm_AND_VEC Q14 Q12 Q0 128 *)
  0x6f64058c;       (* arm_USHR_VEC Q12 Q12 28 64 128 *)
  0x4e8c19cc;       (* arm_UZP1 Q12 Q14 Q12 32 *)
  0x3dc06fee;       (* arm_LDR Q14 SP (Immediate_Offset (word 432)) *)
  0x3dc05ff0;       (* arm_LDR Q16 SP (Immediate_Offset (word 368)) *)
  0x4ed029d1;       (* arm_TRN1 Q17 Q14 Q16 64 128 *)
  0x4e201e32;       (* arm_AND_VEC Q18 Q17 Q0 128 *)
  0x6f640631;       (* arm_USHR_VEC Q17 Q17 28 64 128 *)
  0x4e911a51;       (* arm_UZP1 Q17 Q18 Q17 32 *)
  0x4ed069ce;       (* arm_TRN2 Q14 Q14 Q16 64 128 *)
  0x4e201dc0;       (* arm_AND_VEC Q0 Q14 Q0 128 *)
  0x6f6405ce;       (* arm_USHR_VEC Q14 Q14 28 64 128 *)
  0x4e8e1800;       (* arm_UZP1 Q0 Q0 Q14 32 *)
  0x911203e2;       (* arm_ADD X2 SP (rvalue (word 1152)) *)
  0x4eaf856e;       (* arm_ADD_VEC Q14 Q11 Q15 32 128 *)
  0x4eac8510;       (* arm_ADD_VEC Q16 Q8 Q12 32 128 *)
  0x4eb185b2;       (* arm_ADD_VEC Q18 Q13 Q17 32 128 *)
  0x4ea08553;       (* arm_ADD_VEC Q19 Q10 Q0 32 128 *)
  0x4eaf85d4;       (* arm_ADD_VEC Q20 Q14 Q15 32 128 *)
  0x4eac8615;       (* arm_ADD_VEC Q21 Q16 Q12 32 128 *)
  0x4eb18656;       (* arm_ADD_VEC Q22 Q18 Q17 32 128 *)
  0x4ea08677;       (* arm_ADD_VEC Q23 Q19 Q0 32 128 *)
  0xad3ca04b;       (* arm_STP Q11 Q8 X2 (Immediate_Offset (iword (-- &112))) *)
  0xad3da84d;       (* arm_STP Q13 Q10 X2 (Immediate_Offset (iword (-- &80))) *)
  0xad3eb04f;       (* arm_STP Q15 Q12 X2 (Immediate_Offset (iword (-- &48))) *)
  0xad3f8051;       (* arm_STP Q17 Q0 X2 (Immediate_Offset (iword (-- &16))) *)
  0xad01404e;       (* arm_STP Q14 Q16 X2 (Immediate_Offset (iword (&32))) *)
  0xa9541003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&320))) *)
  0xa9551805;       (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&336))) *)
  0xad024c52;       (* arm_STP Q18 Q19 X2 (Immediate_Offset (iword (&64))) *)
  0xa9562007;       (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&352))) *)
  0xad03d454;       (* arm_STP Q20 Q21 X2 (Immediate_Offset (iword (&112))) *)
  0xa9572809;       (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&368))) *)
  0x8b07006b;       (* arm_ADD X11 X3 X7 *)
  0xad04dc56;       (* arm_STP Q22 Q23 X2 (Immediate_Offset (iword (&144))) *)
  0x8b08008c;       (* arm_ADD X12 X4 X8 *)
  0x8b0900ad;       (* arm_ADD X13 X5 X9 *)
  0x3cd90040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551504)) *)
  0x8b0a00ce;       (* arm_ADD X14 X6 X10 *)
  0xd37ff86f;       (* arm_LSL X15 X3 1 *)
  0x2ea0c068;       (* arm_UMULL_VEC Q8 Q3 Q0 32 *)
  0xd37ff890;       (* arm_LSL X16 X4 1 *)
  0x6ea0c06a;       (* arm_UMULL2_VEC Q10 Q3 Q0 32 *)
  0xd37ff8b1;       (* arm_LSL X17 X5 1 *)
  0xd37ff8c6;       (* arm_LSL X6 X6 1 *)
  0x2ea0802a;       (* arm_UMLAL_VEC Q10 Q1 Q0 32 *)
  0xd37ff8f5;       (* arm_LSL X21 X7 1 *)
  0xd37ff916;       (* arm_LSL X22 X8 1 *)
  0x6ea0c02b;       (* arm_UMULL2_VEC Q11 Q1 Q0 32 *)
  0xd37ff937;       (* arm_LSL X23 X9 1 *)
  0x2ea080ab;       (* arm_UMLAL_VEC Q11 Q5 Q0 32 *)
  0xd37ff94a;       (* arm_LSL X10 X10 1 *)
  0xd37ff978;       (* arm_LSL X24 X11 1 *)
  0x6ea0c0ac;       (* arm_UMULL2_VEC Q12 Q5 Q0 32 *)
  0xd37ff999;       (* arm_LSL X25 X12 1 *)
  0xd37ff9ba;       (* arm_LSL X26 X13 1 *)
  0x2ea0804c;       (* arm_UMLAL_VEC Q12 Q2 Q0 32 *)
  0xd37ff9db;       (* arm_LSL X27 X14 1 *)
  0x3cdd0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551568)) *)
  0xa90033eb;       (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  0xa9013bed;       (* arm_STP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  0x2ea0c0ed;       (* arm_UMULL_VEC Q13 Q7 Q0 32 *)
  0xa90267f8;       (* arm_STP X24 X25 SP (Immediate_Offset (iword (&32))) *)
  0xa9036ffa;       (* arm_STP X26 X27 SP (Immediate_Offset (iword (&48))) *)
  0x6ea08048;       (* arm_UMLAL2_VEC Q8 Q2 Q0 32 *)
  0xa90443ef;       (* arm_STP X15 X16 SP (Immediate_Offset (iword (&64))) *)
  0xa9051bf1;       (* arm_STP X17 X6 SP (Immediate_Offset (iword (&80))) *)
  0x6ea0c0ee;       (* arm_UMULL2_VEC Q14 Q7 Q0 32 *)
  0xa9065bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  0x2ea0808e;       (* arm_UMLAL_VEC Q14 Q4 Q0 32 *)
  0xa9072bf7;       (* arm_STP X23 X10 SP (Immediate_Offset (iword (&112))) *)
  0x9b037c6e;       (* arm_MUL X14 X3 X3 *)
  0x6ea0c08f;       (* arm_UMULL2_VEC Q15 Q4 Q0 32 *)
  0x9bc37c63;       (* arm_UMULH X3 X3 X3 *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x2ea0812f;       (* arm_UMLAL_VEC Q15 Q9 Q0 32 *)
  0x9bc67c84;       (* arm_UMULH X4 X4 X6 *)
  0x6ea0c130;       (* arm_UMULL2_VEC Q16 Q9 Q0 32 *)
  0xeb0f01c6;       (* arm_SUBS X6 X14 X15 *)
  0xda040064;       (* arm_SBC X4 X3 X4 *)
  0x2ea080d0;       (* arm_UMLAL_VEC Q16 Q6 Q0 32 *)
  0x9b057caf;       (* arm_MUL X15 X5 X5 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0x3dc00040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 0)) *)
  0xeb0f00c6;       (* arm_SUBS X6 X6 X15 *)
  0x6ea08068;       (* arm_UMLAL2_VEC Q8 Q3 Q0 32 *)
  0xda050084;       (* arm_SBC X4 X4 X5 *)
  0x9b1b7d85;       (* arm_MUL X5 X12 X27 *)
  0x2ea08028;       (* arm_UMLAL_VEC Q8 Q1 Q0 32 *)
  0x9bdb7d8c;       (* arm_UMULH X12 X12 X27 *)
  0x9b0d7daf;       (* arm_MUL X15 X13 X13 *)
  0x6ea0802a;       (* arm_UMLAL2_VEC Q10 Q1 Q0 32 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0f00a5;       (* arm_ADDS X5 X5 X15 *)
  0x2ea080aa;       (* arm_UMLAL_VEC Q10 Q5 Q0 32 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x6ea080ab;       (* arm_UMLAL2_VEC Q11 Q5 Q0 32 *)
  0xab0500c6;       (* arm_ADDS X6 X6 X5 *)
  0x9a0c0084;       (* arm_ADC X4 X4 X12 *)
  0x2ea0804b;       (* arm_UMLAL_VEC Q11 Q2 Q0 32 *)
  0xeb0e00a5;       (* arm_SUBS X5 X5 X14 *)
  0xda030183;       (* arm_SBC X3 X12 X3 *)
  0x2ea080f0;       (* arm_UMLAL_VEC Q16 Q7 Q0 32 *)
  0x9b0b7d6c;       (* arm_MUL X12 X11 X11 *)
  0x6ea0804c;       (* arm_UMLAL2_VEC Q12 Q2 Q0 32 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab0c00a5;       (* arm_ADDS X5 X5 X12 *)
  0x3dc01440;       (* arm_LDR Q0 X2 (Immediate_Offset (word 80)) *)
  0x9a0b0063;       (* arm_ADC X3 X3 X11 *)
  0x9b077ceb;       (* arm_MUL X11 X7 X7 *)
  0x6ea080ed;       (* arm_UMLAL2_VEC Q13 Q7 Q0 32 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x2ea0808d;       (* arm_UMLAL_VEC Q13 Q4 Q0 32 *)
  0xab0b00c6;       (* arm_ADDS X6 X6 X11 *)
  0x9a070084;       (* arm_ADC X4 X4 X7 *)
  0x6ea0808e;       (* arm_UMLAL2_VEC Q14 Q4 Q0 32 *)
  0x9b0a7d07;       (* arm_MUL X7 X8 X10 *)
  0x9bca7d08;       (* arm_UMULH X8 X8 X10 *)
  0x2ea0812e;       (* arm_UMLAL_VEC Q14 Q9 Q0 32 *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x6ea0812f;       (* arm_UMLAL2_VEC Q15 Q9 Q0 32 *)
  0x9a080063;       (* arm_ADC X3 X3 X8 *)
  0x9b097d27;       (* arm_MUL X7 X9 X9 *)
  0x2ea080cf;       (* arm_UMLAL_VEC Q15 Q6 Q0 32 *)
  0x9bc97d28;       (* arm_UMULH X8 X9 X9 *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x6ea080d0;       (* arm_UMLAL2_VEC Q16 Q6 Q0 32 *)
  0x9a080063;       (* arm_ADC X3 X3 X8 *)
  0x9240dcc7;       (* arm_AND X7 X6 (rvalue (word 72057594037927935)) *)
  0x3cdf0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551600)) *)
  0x93c6e084;       (* arm_EXTR X4 X4 X6 56 *)
  0x6ea08028;       (* arm_UMLAL2_VEC Q8 Q1 Q0 32 *)
  0x9240dca6;       (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x2ea080a8;       (* arm_UMLAL_VEC Q8 Q5 Q0 32 *)
  0xa9542005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&320))) *)
  0xa94427e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&64))) *)
  0x6ea080aa;       (* arm_UMLAL2_VEC Q10 Q5 Q0 32 *)
  0x9b097ca8;       (* arm_MUL X8 X5 X9 *)
  0x2ea0804a;       (* arm_UMLAL_VEC Q10 Q2 Q0 32 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0xa9552809;       (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&336))) *)
  0x2ea080ef;       (* arm_UMLAL_VEC Q15 Q7 Q0 32 *)
  0xa9452fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  0x9b0b7d2a;       (* arm_MUL X10 X9 X11 *)
  0x6ea0804b;       (* arm_UMLAL2_VEC Q11 Q2 Q0 32 *)
  0x9bcb7d29;       (* arm_UMULH X9 X9 X11 *)
  0x6ea080f0;       (* arm_UMLAL2_VEC Q16 Q7 Q0 32 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0900a9;       (* arm_SBC X9 X5 X9 *)
  0x2ea08090;       (* arm_UMLAL_VEC Q16 Q4 Q0 32 *)
  0xa94133eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x3dc01040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 64)) *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x6ea0808d;       (* arm_UMLAL2_VEC Q13 Q4 Q0 32 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x2ea0812d;       (* arm_UMLAL_VEC Q13 Q9 Q0 32 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0x6ea0812e;       (* arm_UMLAL2_VEC Q14 Q9 Q0 32 *)
  0xda050165;       (* arm_SBC X5 X11 X5 *)
  0xa94033eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  0x2ea080ce;       (* arm_UMLAL_VEC Q14 Q6 Q0 32 *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x6ea080cf;       (* arm_UMLAL2_VEC Q15 Q6 Q0 32 *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x3cde0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551584)) *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x6ea080a8;       (* arm_UMLAL2_VEC Q8 Q5 Q0 32 *)
  0xa956300b;       (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&352))) *)
  0x2ea08048;       (* arm_UMLAL_VEC Q8 Q2 Q0 32 *)
  0xa94637ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x2ea080ee;       (* arm_UMLAL_VEC Q14 Q7 Q0 32 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6ea0804a;       (* arm_UMLAL2_VEC Q10 Q2 Q0 32 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xa957300b;       (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&368))) *)
  0x6ea080ef;       (* arm_UMLAL2_VEC Q15 Q7 Q0 32 *)
  0xa94737ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&112))) *)
  0x2ea0808f;       (* arm_UMLAL_VEC Q15 Q4 Q0 32 *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x6ea08090;       (* arm_UMLAL2_VEC Q16 Q4 Q0 32 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2ea08130;       (* arm_UMLAL_VEC Q16 Q9 Q0 32 *)
  0xab040144;       (* arm_ADDS X4 X10 X4 *)
  0x3dc00c40;       (* arm_LDR Q0 X2 (Immediate_Offset (word 48)) *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0x9240dc8a;       (* arm_AND X10 X4 (rvalue (word 72057594037927935)) *)
  0x6ea0812d;       (* arm_UMLAL2_VEC Q13 Q9 Q0 32 *)
  0x93c4e124;       (* arm_EXTR X4 X9 X4 56 *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x2ea080cd;       (* arm_UMLAL_VEC Q13 Q6 Q0 32 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6ea080ce;       (* arm_UMLAL2_VEC Q14 Q6 Q0 32 *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x3dc00840;       (* arm_LDR Q0 X2 (Immediate_Offset (word 32)) *)
  0xa9542405;       (* arm_LDP X5 X9 X0 (Immediate_Offset (iword (&320))) *)
  0xa94533eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  0x6ea080cd;       (* arm_UMLAL2_VEC Q13 Q6 Q0 32 *)
  0x9b0b7cac;       (* arm_MUL X12 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0x3cda0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551520)) *)
  0x9b097d2b;       (* arm_MUL X11 X9 X9 *)
  0x2ea0806a;       (* arm_UMLAL_VEC Q10 Q3 Q0 32 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0xab0b018b;       (* arm_ADDS X11 X12 X11 *)
  0x6ea0806b;       (* arm_UMLAL2_VEC Q11 Q3 Q0 32 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0xa9553009;       (* arm_LDP X9 X12 X0 (Immediate_Offset (iword (&336))) *)
  0x2ea0802b;       (* arm_UMLAL_VEC Q11 Q1 Q0 32 *)
  0x9b0c7d89;       (* arm_MUL X9 X12 X12 *)
  0x6ea0802c;       (* arm_UMLAL2_VEC Q12 Q1 Q0 32 *)
  0x9bcc7d8c;       (* arm_UMULH X12 X12 X12 *)
  0xeb090169;       (* arm_SUBS X9 X11 X9 *)
  0x2ea080ac;       (* arm_UMLAL_VEC Q12 Q5 Q0 32 *)
  0xda0c00ac;       (* arm_SBC X12 X5 X12 *)
  0xa9413bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  0x3cdb0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551536)) *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x2ea0806b;       (* arm_UMLAL_VEC Q11 Q3 Q0 32 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d0129;       (* arm_ADDS X9 X9 X13 *)
  0x6ea0806c;       (* arm_UMLAL2_VEC Q12 Q3 Q0 32 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0xeb0b01ab;       (* arm_SUBS X11 X13 X11 *)
  0x2ea0802c;       (* arm_UMLAL_VEC Q12 Q1 Q0 32 *)
  0xda0501c5;       (* arm_SBC X5 X14 X5 *)
  0x3cdc0040;       (* arm_LDR Q0 X2 (Immediate_Offset (word 18446744073709551552)) *)
  0xa9403bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&0))) *)
  0xa94343ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  0x2ea0806c;       (* arm_UMLAL_VEC Q12 Q3 Q0 32 *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0x4ee885a0;       (* arm_ADD_VEC Q0 Q13 Q8 64 128 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x4eea85cd;       (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x4eeb85ee;       (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x4eec860f;       (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0xa956380d;       (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&352))) *)
  0x3dc00850;       (* arm_LDR Q16 X2 (Immediate_Offset (word 32)) *)
  0xa94743ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  0x4ea78471;       (* arm_ADD_VEC Q17 Q3 Q7 32 128 *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0x4ea48432;       (* arm_ADD_VEC Q18 Q1 Q4 32 128 *)
  0xab100129;       (* arm_ADDS X9 X9 X16 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x4ea984b3;       (* arm_ADD_VEC Q19 Q5 Q9 32 128 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x4ea68454;       (* arm_ADD_VEC Q20 Q2 Q6 32 128 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d0129;       (* arm_ADDS X9 X9 X13 *)
  0x2eb0c235;       (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0xa957380d;       (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&368))) *)
  0x6eb0c236;       (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0x2eb08256;       (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x6eb0c257;       (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0xab040124;       (* arm_ADDS X4 X9 X4 *)
  0x2eb08277;       (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  0x9a1f0189;       (* arm_ADC X9 X12 XZR *)
  0x9240dc8c;       (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  0x6eb0c278;       (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  0x93c4e124;       (* arm_EXTR X4 X9 X4 56 *)
  0x2eb08298;       (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  0xab030163;       (* arm_ADDS X3 X11 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x3dc02850;       (* arm_LDR Q16 X2 (Immediate_Offset (word 160)) *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x6eb08235;       (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  0xa9542c05;       (* arm_LDP X5 X11 X0 (Immediate_Offset (iword (&320))) *)
  0x2eb08255;       (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  0xa9453bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&80))) *)
  0x9b0e7caf;       (* arm_MUL X15 X5 X14 *)
  0x6eb08256;       (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0x9b0d7d6e;       (* arm_MUL X14 X11 X13 *)
  0x2eb08276;       (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0xab0e01ed;       (* arm_ADDS X13 X15 X14 *)
  0x6eb08277;       (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2eb08297;       (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  0xa9403beb;       (* arm_LDP X11 X14 SP (Immediate_Offset (iword (&0))) *)
  0xa94343ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  0x6eb08298;       (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  0x9b107d71;       (* arm_MUL X17 X11 X16 *)
  0x9bd07d6b;       (* arm_UMULH X11 X11 X16 *)
  0x3dc02450;       (* arm_LDR Q16 X2 (Immediate_Offset (word 144)) *)
  0x9b0f7dd0;       (* arm_MUL X16 X14 X15 *)
  0x6eb08255;       (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  0x9bcf7dce;       (* arm_UMULH X14 X14 X15 *)
  0xab10022f;       (* arm_ADDS X15 X17 X16 *)
  0x2eb08275;       (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  0x9a0e016b;       (* arm_ADC X11 X11 X14 *)
  0xeb0d01ee;       (* arm_SUBS X14 X15 X13 *)
  0x6eb08276;       (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  0xda05016b;       (* arm_SBC X11 X11 X5 *)
  0x2eb08296;       (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  0xa956400f;       (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&352))) *)
  0xa94757f1;       (* arm_LDP X17 X21 SP (Immediate_Offset (iword (&112))) *)
  0x6eb08297;       (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  0x9b157df6;       (* arm_MUL X22 X15 X21 *)
  0x9bd57def;       (* arm_UMULH X15 X15 X21 *)
  0x3dc02050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 128)) *)
  0xab1601ad;       (* arm_ADDS X13 X13 X22 *)
  0x6eb08275;       (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b117e0f;       (* arm_MUL X15 X16 X17 *)
  0x2eb08295;       (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  0x9bd17e10;       (* arm_UMULH X16 X16 X17 *)
  0xab0f01ad;       (* arm_ADDS X13 X13 X15 *)
  0x6eb08296;       (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  0x9a1000a5;       (* arm_ADC X5 X5 X16 *)
  0xab0401a4;       (* arm_ADDS X4 X13 X4 *)
  0x3dc01c50;       (* arm_LDR Q16 X2 (Immediate_Offset (word 112)) *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6eb08295;       (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  0x9240dc8d;       (* arm_AND X13 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e0a4;       (* arm_EXTR X4 X5 X4 56 *)
  0x3dc00c50;       (* arm_LDR Q16 X2 (Immediate_Offset (word 48)) *)
  0xa91d340c;       (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0x2eb08236;       (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  0x9a1f0165;       (* arm_ADC X5 X11 XZR *)
  0x6eb08237;       (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x2eb08257;       (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  0xa91f2c09;       (* arm_STP X9 X11 X0 (Immediate_Offset (iword (&496))) *)
  0x8b0400c4;       (* arm_ADD X4 X6 X4 *)
  0x6eb08258;       (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  0x8b030084;       (* arm_ADD X4 X4 X3 *)
  0x2eb08278;       (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc85;       (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  0x3dc01050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 64)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b040104;       (* arm_ADD X4 X8 X4 *)
  0x2eb08237;       (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x6eb08238;       (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  0x8b030143;       (* arm_ADD X3 X10 X3 *)
  0x2eb08258;       (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  0xa91c0c06;       (* arm_STP X6 X3 X0 (Immediate_Offset (iword (&448))) *)
  0xa91e1005;       (* arm_STP X5 X4 X0 (Immediate_Offset (iword (&480))) *)
  0x3dc01450;       (* arm_LDR Q16 X2 (Immediate_Offset (word 80)) *)
  0xa9581003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&384))) *)
  0xa9591805;       (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&400))) *)
  0x2eb08238;       (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  0xa95a2007;       (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&416))) *)
  0x6ee886a8;       (* arm_SUB_VEC Q8 Q21 Q8 64 128 *)
  0xa95b2809;       (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&432))) *)
  0x8b07006b;       (* arm_ADD X11 X3 X7 *)
  0x6eea86ca;       (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  0x8b08008c;       (* arm_ADD X12 X4 X8 *)
  0x8b0900ad;       (* arm_ADD X13 X5 X9 *)
  0x6eeb86eb;       (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  0x8b0a00ce;       (* arm_ADD X14 X6 X10 *)
  0x6eec870c;       (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  0xd37ff86f;       (* arm_LSL X15 X3 1 *)
  0xd37ff890;       (* arm_LSL X16 X4 1 *)
  0x3cd98050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551512)) *)
  0xd37ff8b1;       (* arm_LSL X17 X5 1 *)
  0xd37ff8c6;       (* arm_LSL X6 X6 1 *)
  0x2eb0c075;       (* arm_UMULL_VEC Q21 Q3 Q16 32 *)
  0xd37ff8f5;       (* arm_LSL X21 X7 1 *)
  0xd37ff916;       (* arm_LSL X22 X8 1 *)
  0x6eb0c076;       (* arm_UMULL2_VEC Q22 Q3 Q16 32 *)
  0xd37ff937;       (* arm_LSL X23 X9 1 *)
  0x2eb08036;       (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  0xd37ff94a;       (* arm_LSL X10 X10 1 *)
  0xd37ff978;       (* arm_LSL X24 X11 1 *)
  0x6eb0c037;       (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  0xd37ff999;       (* arm_LSL X25 X12 1 *)
  0xd37ff9ba;       (* arm_LSL X26 X13 1 *)
  0x2eb080b7;       (* arm_UMLAL_VEC Q23 Q5 Q16 32 *)
  0xd37ff9db;       (* arm_LSL X27 X14 1 *)
  0x6eb0c0b8;       (* arm_UMULL2_VEC Q24 Q5 Q16 32 *)
  0xa90033eb;       (* arm_STP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  0xa9013bed;       (* arm_STP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  0x2eb08058;       (* arm_UMLAL_VEC Q24 Q2 Q16 32 *)
  0xa90267f8;       (* arm_STP X24 X25 SP (Immediate_Offset (iword (&32))) *)
  0xa9036ffa;       (* arm_STP X26 X27 SP (Immediate_Offset (iword (&48))) *)
  0x3cdd8050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551576)) *)
  0xa90443ef;       (* arm_STP X15 X16 SP (Immediate_Offset (iword (&64))) *)
  0x2eb0c0f9;       (* arm_UMULL_VEC Q25 Q7 Q16 32 *)
  0xa9051bf1;       (* arm_STP X17 X6 SP (Immediate_Offset (iword (&80))) *)
  0xa9065bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  0x6eb08055;       (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  0xa9072bf7;       (* arm_STP X23 X10 SP (Immediate_Offset (iword (&112))) *)
  0x9b037c6e;       (* arm_MUL X14 X3 X3 *)
  0x6eb0c0fa;       (* arm_UMULL2_VEC Q26 Q7 Q16 32 *)
  0x9bc37c63;       (* arm_UMULH X3 X3 X3 *)
  0x2eb0809a;       (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  0x9b067c8f;       (* arm_MUL X15 X4 X6 *)
  0x9bc67c84;       (* arm_UMULH X4 X4 X6 *)
  0x6eb0c09b;       (* arm_UMULL2_VEC Q27 Q4 Q16 32 *)
  0xeb0f01c6;       (* arm_SUBS X6 X14 X15 *)
  0xda040064;       (* arm_SBC X4 X3 X4 *)
  0x2eb0813b;       (* arm_UMLAL_VEC Q27 Q9 Q16 32 *)
  0x9b057caf;       (* arm_MUL X15 X5 X5 *)
  0x9bc57ca5;       (* arm_UMULH X5 X5 X5 *)
  0x6eb0c13c;       (* arm_UMULL2_VEC Q28 Q9 Q16 32 *)
  0xeb0f00c6;       (* arm_SUBS X6 X6 X15 *)
  0x2eb080dc;       (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  0xda050084;       (* arm_SBC X4 X4 X5 *)
  0x9b1b7d85;       (* arm_MUL X5 X12 X27 *)
  0x3cd88050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551496)) *)
  0x9bdb7d8c;       (* arm_UMULH X12 X12 X27 *)
  0x9b0d7daf;       (* arm_MUL X15 X13 X13 *)
  0x6eb08075;       (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0x6eb08036;       (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  0xab0f00a5;       (* arm_ADDS X5 X5 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x6eb080b7;       (* arm_UMLAL2_VEC Q23 Q5 Q16 32 *)
  0xab0500c6;       (* arm_ADDS X6 X6 X5 *)
  0x9a0c0084;       (* arm_ADC X4 X4 X12 *)
  0x6eb08058;       (* arm_UMLAL2_VEC Q24 Q2 Q16 32 *)
  0xeb0e00a5;       (* arm_SUBS X5 X5 X14 *)
  0x3cdc8050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551560)) *)
  0xda030183;       (* arm_SBC X3 X12 X3 *)
  0x9b0b7d6c;       (* arm_MUL X12 X11 X11 *)
  0x6eb080f9;       (* arm_UMLAL2_VEC Q25 Q7 Q16 32 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xab0c00a5;       (* arm_ADDS X5 X5 X12 *)
  0x6eb0809a;       (* arm_UMLAL2_VEC Q26 Q4 Q16 32 *)
  0x9a0b0063;       (* arm_ADC X3 X3 X11 *)
  0x9b077ceb;       (* arm_MUL X11 X7 X7 *)
  0x6eb0813b;       (* arm_UMLAL2_VEC Q27 Q9 Q16 32 *)
  0x9bc77ce7;       (* arm_UMULH X7 X7 X7 *)
  0x2eb08078;       (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  0xab0b00c6;       (* arm_ADDS X6 X6 X11 *)
  0x9a070084;       (* arm_ADC X4 X4 X7 *)
  0x6eb080dc;       (* arm_UMLAL2_VEC Q28 Q6 Q16 32 *)
  0x9b0a7d07;       (* arm_MUL X7 X8 X10 *)
  0x9bca7d08;       (* arm_UMULH X8 X8 X10 *)
  0x3cc08050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 8)) *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x2eb08035;       (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  0x9a080063;       (* arm_ADC X3 X3 X8 *)
  0x9b097d27;       (* arm_MUL X7 X9 X9 *)
  0x2eb080b6;       (* arm_UMLAL_VEC Q22 Q5 Q16 32 *)
  0x9bc97d28;       (* arm_UMULH X8 X9 X9 *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x2eb08057;       (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  0x9a080063;       (* arm_ADC X3 X3 X8 *)
  0x2eb080fc;       (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  0x9240dcc7;       (* arm_AND X7 X6 (rvalue (word 72057594037927935)) *)
  0x93c6e084;       (* arm_EXTR X4 X4 X6 56 *)
  0x3cc58050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 88)) *)
  0x9240dca6;       (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x2eb08099;       (* arm_UMLAL_VEC Q25 Q4 Q16 32 *)
  0xa9582005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&384))) *)
  0xa94427e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&64))) *)
  0x2eb0813a;       (* arm_UMLAL_VEC Q26 Q9 Q16 32 *)
  0x9b097ca8;       (* arm_MUL X8 X5 X9 *)
  0x2eb080db;       (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0xa9592809;       (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&400))) *)
  0x3cdf8050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551608)) *)
  0xa9452fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  0x9b0b7d2a;       (* arm_MUL X10 X9 X11 *)
  0x6eb08035;       (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  0x9bcb7d29;       (* arm_UMULH X9 X9 X11 *)
  0x2eb080b5;       (* arm_UMLAL_VEC Q21 Q5 Q16 32 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0900a9;       (* arm_SBC X9 X5 X9 *)
  0x6eb080b6;       (* arm_UMLAL2_VEC Q22 Q5 Q16 32 *)
  0xa94133eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x2eb08056;       (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x2eb080fb;       (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6eb08057;       (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0x6eb080fc;       (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  0xda050165;       (* arm_SBC X5 X11 X5 *)
  0xa94033eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  0x2eb0809c;       (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x3cc48050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 72)) *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x6eb08099;       (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2eb08139;       (* arm_UMLAL_VEC Q25 Q9 Q16 32 *)
  0xa95a300b;       (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&416))) *)
  0x6eb0813a;       (* arm_UMLAL2_VEC Q26 Q9 Q16 32 *)
  0xa94637ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x2eb080da;       (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6eb080db;       (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0x3cde8050;       (* arm_LDR Q16 X2 (Immediate_Offset (word 18446744073709551592)) *)
  0xa95b300b;       (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&432))) *)
  0xa94737ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&112))) *)
  0x6eb080b5;       (* arm_UMLAL2_VEC Q21 Q5 Q16 32 *)
  0x9b0d7d6c;       (* arm_MUL X12 X11 X13 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x2eb08055;       (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x2eb080fa;       (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xab040144;       (* arm_ADDS X4 X10 X4 *)
  0x6eb08056;       (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0x9240dc8a;       (* arm_AND X10 X4 (rvalue (word 72057594037927935)) *)
  0x6eb080fb;       (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  0x93c4e124;       (* arm_EXTR X4 X9 X4 56 *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x2eb0809b;       (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6eb0809c;       (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x2eb0813c;       (* arm_UMLAL_VEC Q28 Q9 Q16 32 *)
  0xa9582405;       (* arm_LDP X5 X9 X0 (Immediate_Offset (iword (&384))) *)
  0xa94533eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  0x3cc38042;       (* arm_LDR Q2 X2 (Immediate_Offset (word 56)) *)
  0x9b0b7cac;       (* arm_MUL X12 X5 X11 *)
  0x6ea28139;       (* arm_UMLAL2_VEC Q25 Q9 Q2 32 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0x9b097d2b;       (* arm_MUL X11 X9 X9 *)
  0x2ea280d9;       (* arm_UMLAL_VEC Q25 Q6 Q2 32 *)
  0x9bc97d29;       (* arm_UMULH X9 X9 X9 *)
  0xab0b018b;       (* arm_ADDS X11 X12 X11 *)
  0x6ea280da;       (* arm_UMLAL2_VEC Q26 Q6 Q2 32 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x3cc28042;       (* arm_LDR Q2 X2 (Immediate_Offset (word 40)) *)
  0xa9593009;       (* arm_LDP X9 X12 X0 (Immediate_Offset (iword (&400))) *)
  0x9b0c7d89;       (* arm_MUL X9 X12 X12 *)
  0x6ea280d9;       (* arm_UMLAL2_VEC Q25 Q6 Q2 32 *)
  0x9bcc7d8c;       (* arm_UMULH X12 X12 X12 *)
  0xeb090169;       (* arm_SUBS X9 X11 X9 *)
  0x3cda8042;       (* arm_LDR Q2 X2 (Immediate_Offset (word 18446744073709551528)) *)
  0xda0c00ac;       (* arm_SBC X12 X5 X12 *)
  0xa9413bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  0x2ea28076;       (* arm_UMLAL_VEC Q22 Q3 Q2 32 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x6ea28077;       (* arm_UMLAL2_VEC Q23 Q3 Q2 32 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d0129;       (* arm_ADDS X9 X9 X13 *)
  0x2ea28037;       (* arm_UMLAL_VEC Q23 Q1 Q2 32 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0xeb0b01ab;       (* arm_SUBS X11 X13 X11 *)
  0x6ea28038;       (* arm_UMLAL2_VEC Q24 Q1 Q2 32 *)
  0xda0501c5;       (* arm_SBC X5 X14 X5 *)
  0x2ea280b8;       (* arm_UMLAL_VEC Q24 Q5 Q2 32 *)
  0xa9403bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&0))) *)
  0xa94343ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  0x3cdb8042;       (* arm_LDR Q2 X2 (Immediate_Offset (word 18446744073709551544)) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0x2ea28077;       (* arm_UMLAL_VEC Q23 Q3 Q2 32 *)
  0xab10016b;       (* arm_ADDS X11 X11 X16 *)
  0x6ea28078;       (* arm_UMLAL2_VEC Q24 Q3 Q2 32 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x2ea28038;       (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x4ef58721;       (* arm_ADD_VEC Q1 Q25 Q21 64 128 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0xa95a380d;       (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&416))) *)
  0x4ef68742;       (* arm_ADD_VEC Q2 Q26 Q22 64 128 *)
  0xa94743ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  0x4ef78763;       (* arm_ADD_VEC Q3 Q27 Q23 64 128 *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0x4ef88784;       (* arm_ADD_VEC Q4 Q28 Q24 64 128 *)
  0xab100129;       (* arm_ADDS X9 X9 X16 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x3cc28045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 40)) *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x2ea5c226;       (* arm_UMULL_VEC Q6 Q17 Q5 32 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d0129;       (* arm_ADDS X9 X9 X13 *)
  0x6ea5c227;       (* arm_UMULL2_VEC Q7 Q17 Q5 32 *)
  0x9a0e018c;       (* arm_ADC X12 X12 X14 *)
  0xa95b380d;       (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&432))) *)
  0x2ea58247;       (* arm_UMLAL_VEC Q7 Q18 Q5 32 *)
  0x9b0e7dcd;       (* arm_MUL X13 X14 X14 *)
  0x6ea5c249;       (* arm_UMULL2_VEC Q9 Q18 Q5 32 *)
  0x9bce7dce;       (* arm_UMULH X14 X14 X14 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x2ea58269;       (* arm_UMLAL_VEC Q9 Q19 Q5 32 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0xab040124;       (* arm_ADDS X4 X9 X4 *)
  0x6ea5c270;       (* arm_UMULL2_VEC Q16 Q19 Q5 32 *)
  0x9a1f0189;       (* arm_ADC X9 X12 XZR *)
  0x2ea58290;       (* arm_UMLAL_VEC Q16 Q20 Q5 32 *)
  0x9240dc8c;       (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e124;       (* arm_EXTR X4 X9 X4 56 *)
  0x3cc18045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 24)) *)
  0xab030163;       (* arm_ADDS X3 X11 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6ea58226;       (* arm_UMLAL2_VEC Q6 Q17 Q5 32 *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x6ea58247;       (* arm_UMLAL2_VEC Q7 Q18 Q5 32 *)
  0xa9582c05;       (* arm_LDP X5 X11 X0 (Immediate_Offset (iword (&384))) *)
  0x6ea58269;       (* arm_UMLAL2_VEC Q9 Q19 Q5 32 *)
  0xa9453bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&80))) *)
  0x9b0e7caf;       (* arm_MUL X15 X5 X14 *)
  0x6ea58290;       (* arm_UMLAL2_VEC Q16 Q20 Q5 32 *)
  0x9bce7ca5;       (* arm_UMULH X5 X5 X14 *)
  0x9b0d7d6e;       (* arm_MUL X14 X11 X13 *)
  0x3cca8045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 168)) *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x2ea58246;       (* arm_UMLAL_VEC Q6 Q18 Q5 32 *)
  0xab0e01ed;       (* arm_ADDS X13 X15 X14 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2ea58267;       (* arm_UMLAL_VEC Q7 Q19 Q5 32 *)
  0xa9403beb;       (* arm_LDP X11 X14 SP (Immediate_Offset (iword (&0))) *)
  0xa94343ef;       (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&48))) *)
  0x2ea58289;       (* arm_UMLAL_VEC Q9 Q20 Q5 32 *)
  0x9b107d71;       (* arm_MUL X17 X11 X16 *)
  0x3cc98045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 152)) *)
  0x9bd07d6b;       (* arm_UMULH X11 X11 X16 *)
  0x9b0f7dd0;       (* arm_MUL X16 X14 X15 *)
  0x6ea58246;       (* arm_UMLAL2_VEC Q6 Q18 Q5 32 *)
  0x9bcf7dce;       (* arm_UMULH X14 X14 X15 *)
  0xab10022f;       (* arm_ADDS X15 X17 X16 *)
  0x2ea58266;       (* arm_UMLAL_VEC Q6 Q19 Q5 32 *)
  0x9a0e016b;       (* arm_ADC X11 X11 X14 *)
  0xeb0d01ee;       (* arm_SUBS X14 X15 X13 *)
  0x6ea58267;       (* arm_UMLAL2_VEC Q7 Q19 Q5 32 *)
  0xda05016b;       (* arm_SBC X11 X11 X5 *)
  0x2ea58287;       (* arm_UMLAL_VEC Q7 Q20 Q5 32 *)
  0xa95a400f;       (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&416))) *)
  0xa94757f1;       (* arm_LDP X17 X21 SP (Immediate_Offset (iword (&112))) *)
  0x6ea58289;       (* arm_UMLAL2_VEC Q9 Q20 Q5 32 *)
  0x9b157df6;       (* arm_MUL X22 X15 X21 *)
  0x9bd57def;       (* arm_UMULH X15 X15 X21 *)
  0x3cc88045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 136)) *)
  0xab1601ad;       (* arm_ADDS X13 X13 X22 *)
  0x6ea58266;       (* arm_UMLAL2_VEC Q6 Q19 Q5 32 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b117e0f;       (* arm_MUL X15 X16 X17 *)
  0x2ea58286;       (* arm_UMLAL_VEC Q6 Q20 Q5 32 *)
  0x9bd17e10;       (* arm_UMULH X16 X16 X17 *)
  0xab0f01ad;       (* arm_ADDS X13 X13 X15 *)
  0x6ea58287;       (* arm_UMLAL2_VEC Q7 Q20 Q5 32 *)
  0x9a1000a5;       (* arm_ADC X5 X5 X16 *)
  0x3cc78045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 120)) *)
  0xab0401a4;       (* arm_ADDS X4 X13 X4 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6ea58286;       (* arm_UMLAL2_VEC Q6 Q20 Q5 32 *)
  0x9240dc8d;       (* arm_AND X13 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e0a4;       (* arm_EXTR X4 X5 X4 56 *)
  0x3cc38045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 56)) *)
  0xa90937ec;       (* arm_STP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0x2ea58227;       (* arm_UMLAL_VEC Q7 Q17 Q5 32 *)
  0x9a1f0165;       (* arm_ADC X5 X11 XZR *)
  0x6ea58229;       (* arm_UMLAL2_VEC Q9 Q17 Q5 32 *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x2ea58249;       (* arm_UMLAL_VEC Q9 Q18 Q5 32 *)
  0xa90b2fe9;       (* arm_STP X9 X11 SP (Immediate_Offset (iword (&176))) *)
  0x8b0400c4;       (* arm_ADD X4 X6 X4 *)
  0x6ea58250;       (* arm_UMLAL2_VEC Q16 Q18 Q5 32 *)
  0x8b030084;       (* arm_ADD X4 X4 X3 *)
  0x2ea58270;       (* arm_UMLAL_VEC Q16 Q19 Q5 32 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc85;       (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  0x3cc48045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 72)) *)
  0xd378fc84;       (* arm_LSR X4 X4 56 *)
  0x8b040104;       (* arm_ADD X4 X8 X4 *)
  0x2ea58229;       (* arm_UMLAL_VEC Q9 Q17 Q5 32 *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0x6ea58230;       (* arm_UMLAL2_VEC Q16 Q17 Q5 32 *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b030143;       (* arm_ADD X3 X10 X3 *)
  0x2ea58250;       (* arm_UMLAL_VEC Q16 Q18 Q5 32 *)
  0xa9080fe6;       (* arm_STP X6 X3 SP (Immediate_Offset (iword (&128))) *)
  0xa90a13e5;       (* arm_STP X5 X4 SP (Immediate_Offset (iword (&160))) *)
  0x3cc58045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 88)) *)
  0xb27fdfe2;       (* arm_MOV X2 (rvalue (word 144115188075855870)) *)
  0x2ea58230;       (* arm_UMLAL_VEC Q16 Q17 Q5 32 *)
  0xb27edbe3;       (* arm_MOV X3 (rvalue (word 144115188075855868)) *)
  0xa95c1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&448))) *)
  0x6ef584c5;       (* arm_SUB_VEC Q5 Q6 Q21 64 128 *)
  0xa9481fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0x6ef684e6;       (* arm_SUB_VEC Q6 Q7 Q22 64 128 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0x6ef78527;       (* arm_SUB_VEC Q7 Q9 Q23 64 128 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0x6ef88609;       (* arm_SUB_VEC Q9 Q16 Q24 64 128 *)
  0xa91c17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&448))) *)
  0xa95d1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&464))) *)
  0x6f00e5f0;       (* arm_MOVI Q16 (word 4294967295) *)
  0xa9491fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0x6f7c0610;       (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x6f641401;       (* arm_USRA_VEC Q1 Q0 28 64 128 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0x4e301c00;       (* arm_AND_VEC Q0 Q0 Q16 128 *)
  0xa91d17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&464))) *)
  0xa95e1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&480))) *)
  0x6f641505;       (* arm_USRA_VEC Q5 Q8 28 64 128 *)
  0xa94a1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  0x4e301d08;       (* arm_AND_VEC Q8 Q8 Q16 128 *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0xcb060063;       (* arm_SUB X3 X3 X6 *)
  0x6f64142d;       (* arm_USRA_VEC Q13 Q1 28 64 128 *)
  0x8b0200a4;       (* arm_ADD X4 X5 X2 *)
  0xcb070084;       (* arm_SUB X4 X4 X7 *)
  0x4e301c21;       (* arm_AND_VEC Q1 Q1 Q16 128 *)
  0xa91e13e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&480))) *)
  0xa95f1003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&496))) *)
  0x6f6414aa;       (* arm_USRA_VEC Q10 Q5 28 64 128 *)
  0xa94b1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  0x4e301ca5;       (* arm_AND_VEC Q5 Q5 Q16 128 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0xcb050063;       (* arm_SUB X3 X3 X5 *)
  0x6f6415a2;       (* arm_USRA_VEC Q2 Q13 28 64 128 *)
  0x8b020082;       (* arm_ADD X2 X4 X2 *)
  0xcb060042;       (* arm_SUB X2 X2 X6 *)
  0x4e301dad;       (* arm_AND_VEC Q13 Q13 Q16 128 *)
  0xa91f0be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&496))) *)
  0x6f641546;       (* arm_USRA_VEC Q6 Q10 28 64 128 *)
  0xd2931542;       (* arm_MOV X2 (rvalue (word 39082)) *)
  0xa95c13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&448))) *)
  0x4e301d4a;       (* arm_AND_VEC Q10 Q10 Q16 128 *)
  0xa9481be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  0x9b027c67;       (* arm_MUL X7 X3 X2 *)
  0x6f64144e;       (* arm_USRA_VEC Q14 Q2 28 64 128 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0x4e301c42;       (* arm_AND_VEC Q2 Q2 Q16 128 *)
  0xab0500e5;       (* arm_ADDS X5 X7 X5 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x6f6414cb;       (* arm_USRA_VEC Q11 Q6 28 64 128 *)
  0x9240dca7;       (* arm_AND X7 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x4e301cc6;       (* arm_AND_VEC Q6 Q6 Q16 128 *)
  0x9b027c85;       (* arm_MUL X5 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0x6f6415c3;       (* arm_USRA_VEC Q3 Q14 28 64 128 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x4e301dce;       (* arm_AND_VEC Q14 Q14 Q16 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0x6f641567;       (* arm_USRA_VEC Q7 Q11 28 64 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc65;       (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  0x4e301d6b;       (* arm_AND_VEC Q11 Q11 Q16 128 *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x6f64146f;       (* arm_USRA_VEC Q15 Q3 28 64 128 *)
  0xa95d1be4;       (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&464))) *)
  0xa94927e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  0x4e301c63;       (* arm_AND_VEC Q3 Q3 Q16 128 *)
  0x9b027c8a;       (* arm_MUL X10 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0x6f6414ec;       (* arm_USRA_VEC Q12 Q7 28 64 128 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x4e301ce7;       (* arm_AND_VEC Q7 Q7 Q16 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x6f6415e4;       (* arm_USRA_VEC Q4 Q15 28 64 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x4e301def;       (* arm_AND_VEC Q15 Q15 Q16 128 *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9b027cc4;       (* arm_MUL X4 X6 X2 *)
  0x6f641589;       (* arm_USRA_VEC Q9 Q12 28 64 128 *)
  0x9bc27cc6;       (* arm_UMULH X6 X6 X2 *)
  0x4e301d8c;       (* arm_AND_VEC Q12 Q12 Q16 128 *)
  0xab090084;       (* arm_ADDS X4 X4 X9 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0x6f641488;       (* arm_USRA_VEC Q8 Q4 28 64 128 *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x9a1f00c4;       (* arm_ADC X4 X6 XZR *)
  0x6f641528;       (* arm_USRA_VEC Q8 Q9 28 64 128 *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0x6f641520;       (* arm_USRA_VEC Q0 Q9 28 64 128 *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa9191808;       (* arm_STP X8 X6 X0 (Immediate_Offset (iword (&400))) *)
  0x4e301c84;       (* arm_AND_VEC Q4 Q4 Q16 128 *)
  0xa95e1be4;       (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&480))) *)
  0xa94a27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  0x4e301d29;       (* arm_AND_VEC Q9 Q9 Q16 128 *)
  0x9b027c8a;       (* arm_MUL X10 X4 X2 *)
  0x6f641401;       (* arm_USRA_VEC Q1 Q0 28 64 128 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x4e301c00;       (* arm_AND_VEC Q0 Q0 Q16 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x6f641505;       (* arm_USRA_VEC Q5 Q8 28 64 128 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x4e301d08;       (* arm_AND_VEC Q8 Q8 Q16 128 *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x6f07e7f0;       (* arm_MOVI Q16 (word 18446744073709551615) *)
  0x9b027cc4;       (* arm_MUL X4 X6 X2 *)
  0x9bc27cc6;       (* arm_UMULH X6 X6 X2 *)
  0x6f3c0611;       (* arm_USHR_VEC Q17 Q16 4 32 128 *)
  0xab090084;       (* arm_ADDS X4 X4 X9 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0x4f215631;       (* arm_SHL_VEC Q17 Q17 1 32 128 *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x6f3b0610;       (* arm_USHR_VEC Q16 Q16 5 32 128 *)
  0x9a1f00c4;       (* arm_ADC X4 X6 XZR *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0x4f225610;       (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa95f27e4;       (* arm_LDP X4 X9 SP (Immediate_Offset (iword (&496))) *)
  0x4ed13a10;       (* arm_ZIP1 Q16 Q16 Q17 64 128 *)
  0xa94b2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  0x4e811800;       (* arm_UZP1 Q0 Q0 Q1 32 *)
  0x9b027c8c;       (* arm_MUL X12 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0x4e8219a1;       (* arm_UZP1 Q1 Q13 Q2 32 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x4e8319c2;       (* arm_UZP1 Q2 Q14 Q3 32 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x4e8419e3;       (* arm_UZP1 Q3 Q15 Q4 32 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x4e851904;       (* arm_UZP1 Q4 Q8 Q5 32 *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9b027d24;       (* arm_MUL X4 X9 X2 *)
  0x4e861945;       (* arm_UZP1 Q5 Q10 Q6 32 *)
  0x9bc27d22;       (* arm_UMULH X2 X9 X2 *)
  0xab0b0084;       (* arm_ADDS X4 X4 X11 *)
  0x4e871966;       (* arm_UZP1 Q6 Q11 Q7 32 *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0x4e891987;       (* arm_UZP1 Q7 Q12 Q9 32 *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0x4ea00808;       (* arm_REV64_VEC Q8 Q0 32 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e042;       (* arm_EXTR X2 X2 X3 56 *)
  0x4eb18409;       (* arm_ADD_VEC Q9 Q0 Q17 32 128 *)
  0xa91b100a;       (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&432))) *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x8b0200e3;       (* arm_ADD X3 X7 X2 *)
  0x8b020102;       (* arm_ADD X2 X8 X2 *)
  0x4ea88400;       (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  0xa9181403;       (* arm_STP X3 X5 X0 (Immediate_Offset (iword (&384))) *)
  0xa91a1802;       (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&416))) *)
  0x4e802920;       (* arm_TRN1 Q0 Q9 Q0 32 128 *)
  0xa95c0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&448))) *)
  0x4ea00828;       (* arm_REV64_VEC Q8 Q1 32 *)
  0xa95d1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&464))) *)
  0xa95e1c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&480))) *)
  0x4eb18429;       (* arm_ADD_VEC Q9 Q1 Q17 32 128 *)
  0xa95f2408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&496))) *)
  0xa9482fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xa94a3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  0x4ea88421;       (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0x4e812921;       (* arm_TRN1 Q1 Q9 Q1 32 128 *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x4ea00848;       (* arm_REV64_VEC Q8 Q2 32 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x4eb18449;       (* arm_ADD_VEC Q9 Q2 Q17 32 128 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x4ea88442;       (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0x4e822922;       (* arm_TRN1 Q2 Q9 Q2 32 128 *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0x4ea00868;       (* arm_REV64_VEC Q8 Q3 32 *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x4eb18469;       (* arm_ADD_VEC Q9 Q3 Q17 32 128 *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x4ea88463;       (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0x4e832923;       (* arm_TRN1 Q3 Q9 Q3 32 128 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x4ea00888;       (* arm_REV64_VEC Q8 Q4 32 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0x4eb08489;       (* arm_ADD_VEC Q9 Q4 Q16 32 128 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0x4ea88484;       (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x4e842924;       (* arm_TRN1 Q4 Q9 Q4 32 128 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x4ea008a8;       (* arm_REV64_VEC Q8 Q5 32 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x4eb184a9;       (* arm_ADD_VEC Q9 Q5 Q17 32 128 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x4ea884a5;       (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0x4e852925;       (* arm_TRN1 Q5 Q9 Q5 32 128 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x4ea008c8;       (* arm_REV64_VEC Q8 Q6 32 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0x4eb184c9;       (* arm_ADD_VEC Q9 Q6 Q17 32 128 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x4ea884c6;       (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x4e862926;       (* arm_TRN1 Q6 Q9 Q6 32 128 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x4ea008e8;       (* arm_REV64_VEC Q8 Q7 32 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0x4eb184e9;       (* arm_ADD_VEC Q9 Q7 Q17 32 128 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x6ea88529;       (* arm_SUB_VEC Q9 Q9 Q8 32 128 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x4ea884e7;       (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x4e872927;       (* arm_TRN1 Q7 Q9 Q7 32 128 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x6f07e7e8;       (* arm_MOVI Q8 (word 18446744073709551615) *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x6f3c0508;       (* arm_USHR_VEC Q8 Q8 4 32 128 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x6f240409;       (* arm_USHR_VEC Q9 Q0 28 32 128 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0x6f24042a;       (* arm_USHR_VEC Q10 Q1 28 32 128 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x6f24044b;       (* arm_USHR_VEC Q11 Q2 28 32 128 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x6f24046c;       (* arm_USHR_VEC Q12 Q3 28 32 128 *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x6f24048d;       (* arm_USHR_VEC Q13 Q4 28 32 128 *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa95c1c05;       (* arm_LDP X5 X7 X0 (Immediate_Offset (iword (&448))) *)
  0x6f2404ae;       (* arm_USHR_VEC Q14 Q5 28 32 128 *)
  0xa94827e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  0x6f2404cf;       (* arm_USHR_VEC Q15 Q6 28 32 128 *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x6f2404f0;       (* arm_USHR_VEC Q16 Q7 28 32 128 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0x4e281c00;       (* arm_AND_VEC Q0 Q0 Q8 128 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x4e281c21;       (* arm_AND_VEC Q1 Q1 Q8 128 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa95d2407;       (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&464))) *)
  0x4e281c42;       (* arm_AND_VEC Q2 Q2 Q8 128 *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x4e281c63;       (* arm_AND_VEC Q3 Q3 Q8 128 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0x4e281c84;       (* arm_AND_VEC Q4 Q4 Q8 128 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x4e281ca5;       (* arm_AND_VEC Q5 Q5 Q8 128 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0x4e281cc6;       (* arm_AND_VEC Q6 Q6 Q8 128 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0x4e281ce7;       (* arm_AND_VEC Q7 Q7 Q8 128 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0x6e094208;       (* arm_EXT Q8 Q16 Q9 64 *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x4ea88400;       (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x6e0a4128;       (* arm_EXT Q8 Q9 Q10 64 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x4ea88421;       (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0x6e0b4148;       (* arm_EXT Q8 Q10 Q11 64 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x4ea88442;       (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0x6e0c4168;       (* arm_EXT Q8 Q11 Q12 64 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0x4ea88463;       (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x4eb08588;       (* arm_ADD_VEC Q8 Q12 Q16 32 128 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x6e0d4108;       (* arm_EXT Q8 Q8 Q13 64 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x4ea88484;       (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x6e0e41a8;       (* arm_EXT Q8 Q13 Q14 64 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x4ea884a5;       (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  0xa95e2c09;       (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&480))) *)
  0x6e0f41c8;       (* arm_EXT Q8 Q14 Q15 64 *)
  0xa94a37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x4ea884c6;       (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x6e1041e8;       (* arm_EXT Q8 Q15 Q16 64 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x4ea884e7;       (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x4ea48408;       (* arm_ADD_VEC Q8 Q0 Q4 32 128 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0x4ea58429;       (* arm_ADD_VEC Q9 Q1 Q5 32 128 *)
  0xa95f2c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&496))) *)
  0xa94b37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  0x4ea6844a;       (* arm_ADD_VEC Q10 Q2 Q6 32 128 *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x4ea7846b;       (* arm_ADD_VEC Q11 Q3 Q7 32 128 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x6eabc10c;       (* arm_UMULL2_VEC Q12 Q8 Q11 32 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x6eabc10d;       (* arm_UMULL2_VEC Q13 Q8 Q11 32 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x2eab812c;       (* arm_UMLAL_VEC Q12 Q9 Q11 32 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2eab812d;       (* arm_UMLAL_VEC Q13 Q9 Q11 32 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x6eabc12e;       (* arm_UMULL2_VEC Q14 Q9 Q11 32 *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0x6eabc12f;       (* arm_UMULL2_VEC Q15 Q9 Q11 32 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x2eab814e;       (* arm_UMLAL_VEC Q14 Q10 Q11 32 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x2eab814f;       (* arm_UMLAL_VEC Q15 Q10 Q11 32 *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa95c2005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&448))) *)
  0x6eabc150;       (* arm_UMULL2_VEC Q16 Q10 Q11 32 *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0x6eabc151;       (* arm_UMULL2_VEC Q17 Q10 Q11 32 *)
  0xa94837ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  0xa95d3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  0x2eabc112;       (* arm_UMULL_VEC Q18 Q8 Q11 32 *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x6eaa812c;       (* arm_UMLAL2_VEC Q12 Q9 Q10 32 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x6eaa812d;       (* arm_UMLAL2_VEC Q13 Q9 Q10 32 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x2eaa8111;       (* arm_UMLAL_VEC Q17 Q8 Q10 32 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x6eaa8112;       (* arm_UMLAL2_VEC Q18 Q8 Q10 32 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0x2eaa8132;       (* arm_UMLAL_VEC Q18 Q9 Q10 32 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x6ea7808d;       (* arm_UMLAL2_VEC Q13 Q4 Q7 32 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0x2ea780ad;       (* arm_UMLAL_VEC Q13 Q5 Q7 32 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0x6ea780af;       (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0x2ea780cf;       (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x6ea780d1;       (* arm_UMLAL2_VEC Q17 Q6 Q7 32 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x2ea7c093;       (* arm_UMULL_VEC Q19 Q4 Q7 32 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x6ea680ad;       (* arm_UMLAL2_VEC Q13 Q5 Q6 32 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0x2ea68090;       (* arm_UMLAL_VEC Q16 Q4 Q6 32 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x6ea68093;       (* arm_UMLAL2_VEC Q19 Q4 Q6 32 *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x2ea680b3;       (* arm_UMLAL_VEC Q19 Q5 Q6 32 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x2ea5808e;       (* arm_UMLAL_VEC Q14 Q4 Q5 32 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x6ea58090;       (* arm_UMLAL2_VEC Q16 Q4 Q5 32 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x2ea9810f;       (* arm_UMLAL_VEC Q15 Q8 Q9 32 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x6ea98111;       (* arm_UMLAL2_VEC Q17 Q8 Q9 32 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0x2ea38013;       (* arm_UMLAL_VEC Q19 Q0 Q3 32 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x6ea3a00c;       (* arm_UMLSL2_VEC Q12 Q0 Q3 32 *)
  0xa95e340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&480))) *)
  0x2ea3a02c;       (* arm_UMLSL_VEC Q12 Q1 Q3 32 *)
  0xa94b3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  0xa94a47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&160))) *)
  0x6ea3a02e;       (* arm_UMLSL2_VEC Q14 Q1 Q3 32 *)
  0xa95f5815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&496))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x2ea3a04e;       (* arm_UMLSL_VEC Q14 Q2 Q3 32 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0x6ea3a050;       (* arm_UMLSL2_VEC Q16 Q2 Q3 32 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x2ea3a012;       (* arm_UMLSL_VEC Q18 Q0 Q3 32 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0x2ea28010;       (* arm_UMLAL_VEC Q16 Q0 Q2 32 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x6ea28013;       (* arm_UMLAL2_VEC Q19 Q0 Q2 32 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x2ea28033;       (* arm_UMLAL_VEC Q19 Q1 Q2 32 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6ea2a02c;       (* arm_UMLSL2_VEC Q12 Q1 Q2 32 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x2ea2a011;       (* arm_UMLSL_VEC Q17 Q0 Q2 32 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0x6ea2a012;       (* arm_UMLSL2_VEC Q18 Q0 Q2 32 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x2ea2a032;       (* arm_UMLSL_VEC Q18 Q1 Q2 32 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x2ea1800e;       (* arm_UMLAL_VEC Q14 Q0 Q1 32 *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x6ea18010;       (* arm_UMLAL2_VEC Q16 Q0 Q1 32 *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x2ea1a00f;       (* arm_UMLSL_VEC Q15 Q0 Q1 32 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x6ea1a011;       (* arm_UMLSL2_VEC Q17 Q0 Q1 32 *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0x4eec858c;       (* arm_ADD_VEC Q12 Q12 Q12 64 128 *)
  0xa95c2805;       (* arm_LDP X5 X10 X0 (Immediate_Offset (iword (&448))) *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0x4eed85ad;       (* arm_ADD_VEC Q13 Q13 Q13 64 128 *)
  0xa95d3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  0xa94847f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  0x4eee85ce;       (* arm_ADD_VEC Q14 Q14 Q14 64 128 *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x4eef85ef;       (* arm_ADD_VEC Q15 Q15 Q15 64 128 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x4ef08610;       (* arm_ADD_VEC Q16 Q16 Q16 64 128 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x4ef18631;       (* arm_ADD_VEC Q17 Q17 Q17 64 128 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0x4ef28652;       (* arm_ADD_VEC Q18 Q18 Q18 64 128 *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0x4ef38673;       (* arm_ADD_VEC Q19 Q19 Q19 64 128 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x2ea0800c;       (* arm_UMLAL_VEC Q12 Q0 Q0 32 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0x2eaa814c;       (* arm_UMLAL_VEC Q12 Q10 Q10 32 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x2eaa814d;       (* arm_UMLAL_VEC Q13 Q10 Q10 32 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0x2ea4808c;       (* arm_UMLAL_VEC Q12 Q4 Q4 32 *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0x2ea680cd;       (* arm_UMLAL_VEC Q13 Q6 Q6 32 *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x2ea8810d;       (* arm_UMLAL_VEC Q13 Q8 Q8 32 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x6ea0800e;       (* arm_UMLAL2_VEC Q14 Q0 Q0 32 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0x6eaa814e;       (* arm_UMLAL2_VEC Q14 Q10 Q10 32 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x6eaa814f;       (* arm_UMLAL2_VEC Q15 Q10 Q10 32 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x6ea4808e;       (* arm_UMLAL2_VEC Q14 Q4 Q4 32 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x6ea680cf;       (* arm_UMLAL2_VEC Q15 Q6 Q6 32 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x6ea8810f;       (* arm_UMLAL2_VEC Q15 Q8 Q8 32 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0x2ea18030;       (* arm_UMLAL_VEC Q16 Q1 Q1 32 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x2eab8170;       (* arm_UMLAL_VEC Q16 Q11 Q11 32 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0x2eab8171;       (* arm_UMLAL_VEC Q17 Q11 Q11 32 *)
  0xa95e3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0x2ea580b0;       (* arm_UMLAL_VEC Q16 Q5 Q5 32 *)
  0xa95f5815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&496))) *)
  0x2ea780f1;       (* arm_UMLAL_VEC Q17 Q7 Q7 32 *)
  0xa94a63f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&160))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x2ea98131;       (* arm_UMLAL_VEC Q17 Q9 Q9 32 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x6ea18033;       (* arm_UMLAL2_VEC Q19 Q1 Q1 32 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x6eab8173;       (* arm_UMLAL2_VEC Q19 Q11 Q11 32 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0x6eab8172;       (* arm_UMLAL2_VEC Q18 Q11 Q11 32 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x6ea580b3;       (* arm_UMLAL2_VEC Q19 Q5 Q5 32 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x6ea780f2;       (* arm_UMLAL2_VEC Q18 Q7 Q7 32 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x6ea98132;       (* arm_UMLAL2_VEC Q18 Q9 Q9 32 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x2ea0a00d;       (* arm_UMLSL_VEC Q13 Q0 Q0 32 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0x2ea2a04c;       (* arm_UMLSL_VEC Q12 Q2 Q2 32 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x6ea0a00f;       (* arm_UMLSL2_VEC Q15 Q0 Q0 32 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x6ea2a04e;       (* arm_UMLSL2_VEC Q14 Q2 Q2 32 *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0x2ea1a031;       (* arm_UMLSL_VEC Q17 Q1 Q1 32 *)
  0xa901280b;       (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&16))) *)
  0x2ea3a070;       (* arm_UMLSL_VEC Q16 Q3 Q3 32 *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x6ea1a032;       (* arm_UMLSL2_VEC Q18 Q1 Q1 32 *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0x6ea3a073;       (* arm_UMLSL2_VEC Q19 Q3 Q3 32 *)
  0xa9032808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&48))) *)
  0x6e0b4174;       (* arm_EXT Q20 Q11 Q11 64 *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x2eb4c135;       (* arm_UMULL_VEC Q21 Q9 Q20 32 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0x2eb4c136;       (* arm_UMULL_VEC Q22 Q9 Q20 32 *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x2eb4c157;       (* arm_UMULL_VEC Q23 Q10 Q20 32 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0x2eb4c158;       (* arm_UMULL_VEC Q24 Q10 Q20 32 *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0x2eb4c179;       (* arm_UMULL_VEC Q25 Q11 Q20 32 *)
  0xa9000805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&0))) *)
  0xa9020c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&32))) *)
  0x2eb4c17a;       (* arm_UMULL_VEC Q26 Q11 Q20 32 *)
  0xa95c0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&448))) *)
  0x2eb4c114;       (* arm_UMULL_VEC Q20 Q8 Q20 32 *)
  0xa95d17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&464))) *)
  0xa95e1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&480))) *)
  0x6e0b414b;       (* arm_EXT Q11 Q10 Q11 64 *)
  0xa95f27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&496))) *)
  0xa9582c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&384))) *)
  0x6eab8135;       (* arm_UMLAL2_VEC Q21 Q9 Q11 32 *)
  0xa959340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  0x6eab8136;       (* arm_UMLAL2_VEC Q22 Q9 Q11 32 *)
  0xa95a3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  0xa95b4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  0x2eab8155;       (* arm_UMLAL_VEC Q21 Q10 Q11 32 *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x2eab8156;       (* arm_UMLAL_VEC Q22 Q10 Q11 32 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x6eab8157;       (* arm_UMLAL2_VEC Q23 Q10 Q11 32 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x6eab8158;       (* arm_UMLAL2_VEC Q24 Q10 Q11 32 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x2eab811a;       (* arm_UMLAL_VEC Q26 Q8 Q11 32 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0x6eab8114;       (* arm_UMLAL2_VEC Q20 Q8 Q11 32 *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0x2eab8134;       (* arm_UMLAL_VEC Q20 Q9 Q11 32 *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x6e05408b;       (* arm_EXT Q11 Q4 Q5 64 *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x2eab8095;       (* arm_UMLAL_VEC Q21 Q4 Q11 32 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x6eab8097;       (* arm_UMLAL2_VEC Q23 Q4 Q11 32 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0x6e0740eb;       (* arm_EXT Q11 Q7 Q7 64 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x2eab80b6;       (* arm_UMLAL_VEC Q22 Q5 Q11 32 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0x2eab80d8;       (* arm_UMLAL_VEC Q24 Q6 Q11 32 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x2eab80fa;       (* arm_UMLAL_VEC Q26 Q7 Q11 32 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0x2eabc08b;       (* arm_UMULL_VEC Q11 Q4 Q11 32 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x6e0740c7;       (* arm_EXT Q7 Q6 Q7 64 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x6ea780b6;       (* arm_UMLAL2_VEC Q22 Q5 Q7 32 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x2ea780d6;       (* arm_UMLAL_VEC Q22 Q6 Q7 32 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x6ea780d8;       (* arm_UMLAL2_VEC Q24 Q6 Q7 32 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x2ea78099;       (* arm_UMLAL_VEC Q25 Q4 Q7 32 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0x6ea7808b;       (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x2ea780ab;       (* arm_UMLAL_VEC Q11 Q5 Q7 32 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x6e094107;       (* arm_EXT Q7 Q8 Q9 64 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0x2ea78116;       (* arm_UMLAL_VEC Q22 Q8 Q7 32 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x6ea78118;       (* arm_UMLAL2_VEC Q24 Q8 Q7 32 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0x6e0640a6;       (* arm_EXT Q6 Q5 Q6 64 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x2ea68097;       (* arm_UMLAL_VEC Q23 Q4 Q6 32 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0x6ea68099;       (* arm_UMLAL2_VEC Q25 Q4 Q6 32 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x2ea680b9;       (* arm_UMLAL_VEC Q25 Q5 Q6 32 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x6ea680ab;       (* arm_UMLAL2_VEC Q11 Q5 Q6 32 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x6e0a4125;       (* arm_EXT Q5 Q9 Q10 64 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x2ea58118;       (* arm_UMLAL_VEC Q24 Q8 Q5 32 *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0x6ea5811a;       (* arm_UMLAL2_VEC Q26 Q8 Q5 32 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x2ea5813a;       (* arm_UMLAL_VEC Q26 Q9 Q5 32 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0x6ea58134;       (* arm_UMLAL2_VEC Q20 Q9 Q5 32 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x6e014005;       (* arm_EXT Q5 Q0 Q1 64 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x2ea58015;       (* arm_UMLAL_VEC Q21 Q0 Q5 32 *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x6ea58017;       (* arm_UMLAL2_VEC Q23 Q0 Q5 32 *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa95c1fe5;       (* arm_LDP X5 X7 SP (Immediate_Offset (iword (&448))) *)
  0x2ea5a016;       (* arm_UMLSL_VEC Q22 Q0 Q5 32 *)
  0xa9582408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&384))) *)
  0x6ea5a018;       (* arm_UMLSL2_VEC Q24 Q0 Q5 32 *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x6e044064;       (* arm_EXT Q4 Q3 Q4 64 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0x2ea4800b;       (* arm_UMLAL_VEC Q11 Q0 Q4 32 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x2ea4a035;       (* arm_UMLSL_VEC Q21 Q1 Q4 32 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa95d27e7;       (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&464))) *)
  0x2ea4a057;       (* arm_UMLSL_VEC Q23 Q2 Q4 32 *)
  0xa9592c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&400))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x2ea4a079;       (* arm_UMLSL_VEC Q25 Q3 Q4 32 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0x2ea4a014;       (* arm_UMLSL_VEC Q20 Q0 Q4 32 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x6e034043;       (* arm_EXT Q3 Q2 Q3 64 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0x2ea38019;       (* arm_UMLAL_VEC Q25 Q0 Q3 32 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0x6ea3800b;       (* arm_UMLAL2_VEC Q11 Q0 Q3 32 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0x2ea3802b;       (* arm_UMLAL_VEC Q11 Q1 Q3 32 *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x6ea3a035;       (* arm_UMLSL2_VEC Q21 Q1 Q3 32 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x2ea3a055;       (* arm_UMLSL_VEC Q21 Q2 Q3 32 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x6ea3a057;       (* arm_UMLSL2_VEC Q23 Q2 Q3 32 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0x2ea3a01a;       (* arm_UMLSL_VEC Q26 Q0 Q3 32 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x6ea3a014;       (* arm_UMLSL2_VEC Q20 Q0 Q3 32 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0x2ea3a034;       (* arm_UMLSL_VEC Q20 Q1 Q3 32 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0x6e024022;       (* arm_EXT Q2 Q1 Q2 64 *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x2ea28017;       (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x6ea28019;       (* arm_UMLAL2_VEC Q25 Q0 Q2 32 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x2ea28039;       (* arm_UMLAL_VEC Q25 Q1 Q2 32 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x6ea2802b;       (* arm_UMLAL2_VEC Q11 Q1 Q2 32 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x2ea2a018;       (* arm_UMLSL_VEC Q24 Q0 Q2 32 *)
  0xa95e2fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&480))) *)
  0x6ea2a01a;       (* arm_UMLSL2_VEC Q26 Q0 Q2 32 *)
  0xa95a340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&416))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x2ea2a03a;       (* arm_UMLSL_VEC Q26 Q1 Q2 32 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x6ea2a034;       (* arm_UMLSL2_VEC Q20 Q1 Q2 32 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x4ef586a0;       (* arm_ADD_VEC Q0 Q21 Q21 64 128 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x4ef686c1;       (* arm_ADD_VEC Q1 Q22 Q22 64 128 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0x4ef786e2;       (* arm_ADD_VEC Q2 Q23 Q23 64 128 *)
  0xa95f2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&496))) *)
  0x4ef88703;       (* arm_ADD_VEC Q3 Q24 Q24 64 128 *)
  0xa95b340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x4ef98724;       (* arm_ADD_VEC Q4 Q25 Q25 64 128 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x4efa8745;       (* arm_ADD_VEC Q5 Q26 Q26 64 128 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x4ef48686;       (* arm_ADD_VEC Q6 Q20 Q20 64 128 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0x4eeb8567;       (* arm_ADD_VEC Q7 Q11 Q11 64 128 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0x6f00e5e8;       (* arm_MOVI Q8 (word 4294967295) *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x6f7c0508;       (* arm_USHR_VEC Q8 Q8 4 64 128 *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x6f641580;       (* arm_USRA_VEC Q0 Q12 28 64 128 *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x4e281d89;       (* arm_AND_VEC Q9 Q12 Q8 128 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x6f6415a1;       (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0x4e281daa;       (* arm_AND_VEC Q10 Q13 Q8 128 *)
  0xa95c23e5;       (* arm_LDP X5 X8 SP (Immediate_Offset (iword (&448))) *)
  0xa9592c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&400))) *)
  0x6f64140e;       (* arm_USRA_VEC Q14 Q0 28 64 128 *)
  0xa958340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&384))) *)
  0xa95d3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&464))) *)
  0x4e281c00;       (* arm_AND_VEC Q0 Q0 Q8 128 *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x6f64142f;       (* arm_USRA_VEC Q15 Q1 28 64 128 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x4e281c21;       (* arm_AND_VEC Q1 Q1 Q8 128 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x6f6415c2;       (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x4e281dcb;       (* arm_AND_VEC Q11 Q14 Q8 128 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0x6f6415e3;       (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x4e281dec;       (* arm_AND_VEC Q12 Q15 Q8 128 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0x6f641450;       (* arm_USRA_VEC Q16 Q2 28 64 128 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0x4e281c42;       (* arm_AND_VEC Q2 Q2 Q8 128 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0x6f641471;       (* arm_USRA_VEC Q17 Q3 28 64 128 *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x4e281c63;       (* arm_AND_VEC Q3 Q3 Q8 128 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x6f641604;       (* arm_USRA_VEC Q4 Q16 28 64 128 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x4e281e0d;       (* arm_AND_VEC Q13 Q16 Q8 128 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0x6f641625;       (* arm_USRA_VEC Q5 Q17 28 64 128 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x4e281e2e;       (* arm_AND_VEC Q14 Q17 Q8 128 *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x6f641493;       (* arm_USRA_VEC Q19 Q4 28 64 128 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x4e281c84;       (* arm_AND_VEC Q4 Q4 Q8 128 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x6f6414b2;       (* arm_USRA_VEC Q18 Q5 28 64 128 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0x4e281ca5;       (* arm_AND_VEC Q5 Q5 Q8 128 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x6f641667;       (* arm_USRA_VEC Q7 Q19 28 64 128 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0x4e281e6f;       (* arm_AND_VEC Q15 Q19 Q8 128 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x6f641646;       (* arm_USRA_VEC Q6 Q18 28 64 128 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0xa95e37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&480))) *)
  0x4e281e50;       (* arm_AND_VEC Q16 Q18 Q8 128 *)
  0xa95b3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&432))) *)
  0xa95a4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  0x6f6414ea;       (* arm_USRA_VEC Q10 Q7 28 64 128 *)
  0xa95f5bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&496))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x6f6414ca;       (* arm_USRA_VEC Q10 Q6 28 64 128 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0x6f6414c9;       (* arm_USRA_VEC Q9 Q6 28 64 128 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x4e281ce7;       (* arm_AND_VEC Q7 Q7 Q8 128 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0x4e281cc6;       (* arm_AND_VEC Q6 Q6 Q8 128 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6f641520;       (* arm_USRA_VEC Q0 Q9 28 64 128 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x4e281d29;       (* arm_AND_VEC Q9 Q9 Q8 128 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x6f641541;       (* arm_USRA_VEC Q1 Q10 28 64 128 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x4e281d48;       (* arm_AND_VEC Q8 Q10 Q8 128 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0x6f5c5409;       (* arm_SLI_VEC Q9 Q0 28 128 64 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x6f5c544b;       (* arm_SLI_VEC Q11 Q2 28 128 64 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x6f5c548d;       (* arm_SLI_VEC Q13 Q4 28 128 64 *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x6f5c54ef;       (* arm_SLI_VEC Q15 Q7 28 128 64 *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x6f5c5428;       (* arm_SLI_VEC Q8 Q1 28 128 64 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x6f5c546c;       (* arm_SLI_VEC Q12 Q3 28 128 64 *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0x6f5c54ae;       (* arm_SLI_VEC Q14 Q5 28 128 64 *)
  0xa95c2be5;       (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&448))) *)
  0xa959340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  0x6f5c54d0;       (* arm_SLI_VEC Q16 Q6 28 128 64 *)
  0xa95d3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&464))) *)
  0xa9584410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&384))) *)
  0x4ecb2920;       (* arm_TRN1 Q0 Q9 Q11 64 128 *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x4ecf29a1;       (* arm_TRN1 Q1 Q13 Q15 64 128 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x4ecc2902;       (* arm_TRN1 Q2 Q8 Q12 64 128 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x4ed029c3;       (* arm_TRN1 Q3 Q14 Q16 64 128 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0xad0607e0;       (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&192))) *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0xad070fe2;       (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&224))) *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x4ecb6920;       (* arm_TRN2 Q0 Q9 Q11 64 128 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0x4ecf69a1;       (* arm_TRN2 Q1 Q13 Q15 64 128 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x4ecc6902;       (* arm_TRN2 Q2 Q8 Q12 64 128 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0x4ed069c3;       (* arm_TRN2 Q3 Q14 Q16 64 128 *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0xad040400;       (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&128))) *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0xad050c02;       (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&160))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0xa95e3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&480))) *)
  0xa95b4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  0xa95f5bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&496))) *)
  0xa95a6017;       (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&416))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0xa905280b;       (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&80))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9072808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&112))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa9040805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&64))) *)
  0xa9060c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&96))) *)
  0xa9500c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&256))) *)
  0xa9511404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&272))) *)
  0xa9521c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&288))) *)
  0xa9532408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&304))) *)
  0xa94c2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&192))) *)
  0xa94d37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&208))) *)
  0xa94e3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&224))) *)
  0xa94f47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&240))) *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa9501c05;       (* arm_LDP X5 X7 X0 (Immediate_Offset (iword (&256))) *)
  0xa94c27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&192))) *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa9512407;       (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&272))) *)
  0xa94d2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xa9522c09;       (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&288))) *)
  0xa94e37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&224))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0xa9532c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&304))) *)
  0xa94f37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9502005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&256))) *)
  0xa94d2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  0xa94c37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&192))) *)
  0xa9513c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0xa952340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&288))) *)
  0xa94f3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&240))) *)
  0xa94e47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&224))) *)
  0xa9535815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&304))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9502805;       (* arm_LDP X5 X10 X0 (Immediate_Offset (iword (&256))) *)
  0xa94d37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&208))) *)
  0xa9513c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  0xa94c47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&192))) *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0xa9523c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&288))) *)
  0xa94f47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&240))) *)
  0xa9535815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&304))) *)
  0xa94e63f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&224))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0xa90d280b;       (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&208))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa90f2808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&240))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa90c0805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&192))) *)
  0xa90e0c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&224))) *)
  0xd1000673;       (* arm_SUB X19 X19 (rvalue (word 1)) *)
  0xf1000a7f;       (* arm_CMP X19 (rvalue (word 2)) *)
  0x54fee382;       (* arm_BCS (word 2088048) *)
  0xeb1f029f;       (* arm_CMP X20 XZR *)
  0xa9480c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&128))) *)
  0xa9401404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9000c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9490c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&144))) *)
  0xa9411404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9010c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  0xa94a0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&160))) *)
  0xa9421404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9020c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&32))) *)
  0xa94b0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&176))) *)
  0xa9431404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9030c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&48))) *)
  0xa94c0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&192))) *)
  0xa9441404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9040c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&64))) *)
  0xa94d0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&208))) *)
  0xa9451404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9050c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&80))) *)
  0xa94e0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&224))) *)
  0xa9461404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9060c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&96))) *)
  0xa94f0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&240))) *)
  0xa9471404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  0x9a841042;       (* arm_CSEL X2 X2 X4 Condition_NE *)
  0x9a851063;       (* arm_CSEL X3 X3 X5 Condition_NE *)
  0xa9070c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&112))) *)
  0x940001b0;       (* arm_BL (word 1728) *)
  0x940001af;       (* arm_BL (word 1724) *)
  0xa9440c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&64))) *)
  0xa9451404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  0xa9461c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&96))) *)
  0xa9472408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&112))) *)
  0xd378fd2a;       (* arm_LSR X10 X9 56 *)
  0xd2c0002b;       (* arm_MOVZ X11 (word 1) 32 *)
  0xab03e042;       (* arm_ADDS X2 X2 (Shiftedreg X3 LSL 56) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0xd3503c8c;       (* arm_LSL X12 X4 48 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0xd350fc84;       (* arm_LSR X4 X4 16 *)
  0xd3585cac;       (* arm_LSL X12 X5 40 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0xd358fca5;       (* arm_LSR X5 X5 24 *)
  0xd3607ccc;       (* arm_LSL X12 X6 32 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xd360fcc6;       (* arm_LSR X6 X6 32 *)
  0xd3689cec;       (* arm_LSL X12 X7 24 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0xd368fce7;       (* arm_LSR X7 X7 40 *)
  0xd370bd0c;       (* arm_LSL X12 X8 16 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0xd370fd08;       (* arm_LSR X8 X8 48 *)
  0xd378dd29;       (* arm_LSL X9 X9 8 *)
  0xba090108;       (* arm_ADCS X8 X8 X9 *)
  0x9a1f0149;       (* arm_ADC X9 X10 XZR *)
  0xd3607d2a;       (* arm_LSL X10 X9 32 *)
  0xab090042;       (* arm_ADDS X2 X2 X9 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a9f2169;       (* arm_CSEL X9 X11 XZR Condition_CS *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x911603e9;       (* arm_ADD X9 SP (rvalue (word 1408)) *)
  0xa9000d22;       (* arm_STP X2 X3 X9 (Immediate_Offset (iword (&0))) *)
  0xa9011524;       (* arm_STP X4 X5 X9 (Immediate_Offset (iword (&16))) *)
  0xa9021d26;       (* arm_STP X6 X7 X9 (Immediate_Offset (iword (&32))) *)
  0xf9001928;       (* arm_STR X8 X9 (Immediate_Offset (word 48)) *)
  0x911603e0;       (* arm_ADD X0 SP (rvalue (word 1408)) *)
  0x911603e1;       (* arm_ADD X1 SP (rvalue (word 1408)) *)
  0x94000600;       (* arm_BL (word 6144) *)
  0x910803e0;       (* arm_ADD X0 SP (rvalue (word 512)) *)
  0x911603e2;       (* arm_ADD X2 SP (rvalue (word 1408)) *)
  0xa9401043;       (* arm_LDP X3 X4 X2 (Immediate_Offset (iword (&0))) *)
  0xa9411845;       (* arm_LDP X5 X6 X2 (Immediate_Offset (iword (&16))) *)
  0xa9422047;       (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&32))) *)
  0xf9401842;       (* arm_LDR X2 X2 (Immediate_Offset (word 48)) *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9240dc63;       (* arm_AND X3 X3 (rvalue (word 72057594037927935)) *)
  0x93c4c0a4;       (* arm_EXTR X4 X5 X4 48 *)
  0x9240dc84;       (* arm_AND X4 X4 (rvalue (word 72057594037927935)) *)
  0x93c5a0c5;       (* arm_EXTR X5 X6 X5 40 *)
  0x9240dca5;       (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  0x93c680e6;       (* arm_EXTR X6 X7 X6 32 *)
  0x9240dcc6;       (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  0x93c76107;       (* arm_EXTR X7 X8 X7 24 *)
  0x9240dce7;       (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  0x93c84048;       (* arm_EXTR X8 X2 X8 16 *)
  0x9240dd08;       (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  0xd348fc42;       (* arm_LSR X2 X2 8 *)
  0xa9080fe9;       (* arm_STP X9 X3 SP (Immediate_Offset (iword (&128))) *)
  0xa90917e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  0xa90a1fe6;       (* arm_STP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  0xa90b0be8;       (* arm_STP X8 X2 SP (Immediate_Offset (iword (&176))) *)
  0xa9400c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9411404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9421c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xa9432408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&48))) *)
  0xa9482fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xa94a3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa9401c05;       (* arm_LDP X5 X7 X0 (Immediate_Offset (iword (&0))) *)
  0xa94827e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa9412407;       (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&16))) *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xa9422c09;       (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&32))) *)
  0xa94a37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0xa9432c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  0xa94b37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9402005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&0))) *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0xa94837ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  0xa9413c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&16))) *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0xa942340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&32))) *)
  0xa94b3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  0xa94a47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&160))) *)
  0xa9435815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9402805;       (* arm_LDP X5 X10 X0 (Immediate_Offset (iword (&0))) *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xa9413c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&16))) *)
  0xa94847f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0xa9423c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&32))) *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0xa9435815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  0xa94a63f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&160))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0xa90d2beb;       (* arm_STP X11 X10 SP (Immediate_Offset (iword (&208))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa90f2be8;       (* arm_STP X8 X10 SP (Immediate_Offset (iword (&240))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa90c0be5;       (* arm_STP X5 X2 SP (Immediate_Offset (iword (&192))) *)
  0xa90e0fe4;       (* arm_STP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  0xa94c0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  0xa94d17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  0xa94e1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&224))) *)
  0xa94f27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&240))) *)
  0xd378fd2a;       (* arm_LSR X10 X9 56 *)
  0xd2c0002b;       (* arm_MOVZ X11 (word 1) 32 *)
  0xab03e042;       (* arm_ADDS X2 X2 (Shiftedreg X3 LSL 56) *)
  0xd348fc63;       (* arm_LSR X3 X3 8 *)
  0xd3503c8c;       (* arm_LSL X12 X4 48 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0xd350fc84;       (* arm_LSR X4 X4 16 *)
  0xd3585cac;       (* arm_LSL X12 X5 40 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0xd358fca5;       (* arm_LSR X5 X5 24 *)
  0xd3607ccc;       (* arm_LSL X12 X6 32 *)
  0xba0c00a5;       (* arm_ADCS X5 X5 X12 *)
  0xd360fcc6;       (* arm_LSR X6 X6 32 *)
  0xd3689cec;       (* arm_LSL X12 X7 24 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0xd368fce7;       (* arm_LSR X7 X7 40 *)
  0xd370bd0c;       (* arm_LSL X12 X8 16 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0xd370fd08;       (* arm_LSR X8 X8 48 *)
  0xd378dd29;       (* arm_LSL X9 X9 8 *)
  0xba090108;       (* arm_ADCS X8 X8 X9 *)
  0x9a1f0149;       (* arm_ADC X9 X10 XZR *)
  0xd3607d2a;       (* arm_LSL X10 X9 32 *)
  0xab090042;       (* arm_ADDS X2 X2 X9 *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a9f2169;       (* arm_CSEL X9 X11 XZR Condition_CS *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0xba1f0063;       (* arm_ADCS X3 X3 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x92800009;       (* arm_MOVN X9 (word 0) 0 *)
  0x92c0002a;       (* arm_MOVN X10 (word 1) 32 *)
  0xeb09004b;       (* arm_SUBS X11 X2 X9 *)
  0xfa09006c;       (* arm_SBCS X12 X3 X9 *)
  0xfa09008d;       (* arm_SBCS X13 X4 X9 *)
  0xfa0a00aa;       (* arm_SBCS X10 X5 X10 *)
  0xfa0900ce;       (* arm_SBCS X14 X6 X9 *)
  0xfa0900ef;       (* arm_SBCS X15 X7 X9 *)
  0xfa090109;       (* arm_SBCS X9 X8 X9 *)
  0x9a8b3042;       (* arm_CSEL X2 X2 X11 Condition_CC *)
  0x9a8c3063;       (* arm_CSEL X3 X3 X12 Condition_CC *)
  0x9a8d3084;       (* arm_CSEL X4 X4 X13 Condition_CC *)
  0x9a8a30a5;       (* arm_CSEL X5 X5 X10 Condition_CC *)
  0x9a8e30c6;       (* arm_CSEL X6 X6 X14 Condition_CC *)
  0x9a8f30e7;       (* arm_CSEL X7 X7 X15 Condition_CC *)
  0x9a893108;       (* arm_CSEL X8 X8 X9 Condition_CC *)
  0xf942bfe9;       (* arm_LDR X9 SP (Immediate_Offset (word 1400)) *)
  0xa9000d22;       (* arm_STP X2 X3 X9 (Immediate_Offset (iword (&0))) *)
  0xa9011524;       (* arm_STP X4 X5 X9 (Immediate_Offset (iword (&16))) *)
  0xa9021d26;       (* arm_STP X6 X7 X9 (Immediate_Offset (iword (&32))) *)
  0xf9001928;       (* arm_STR X8 X9 (Immediate_Offset (word 48)) *)
  0x911703ff;       (* arm_ADD SP SP (rvalue (word 1472)) *)
  0x6d493fee;       (* arm_LDP D14 D15 SP (Immediate_Offset (iword (&144))) *)
  0x6d4837ec;       (* arm_LDP D12 D13 SP (Immediate_Offset (iword (&128))) *)
  0x6d472fea;       (* arm_LDP D10 D11 SP (Immediate_Offset (iword (&112))) *)
  0x6d4627e8;       (* arm_LDP D8 D9 SP (Immediate_Offset (iword (&96))) *)
  0xa9457bfd;       (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  0xa94473fb;       (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  0xa9436bf9;       (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8ca53f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&160))) *)
  0xd65f03c0;       (* arm_RET X30 *)
  0xb27fdfe2;       (* arm_MOV X2 (rvalue (word 144115188075855870)) *)
  0xb27edbe3;       (* arm_MOV X3 (rvalue (word 144115188075855868)) *)
  0xa9401404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  0xa9441c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&64))) *)
  0x8b060088;       (* arm_ADD X8 X4 X6 *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b0700a6;       (* arm_ADD X6 X5 X7 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0xa9141808;       (* arm_STP X8 X6 X0 (Immediate_Offset (iword (&320))) *)
  0xa9181404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&384))) *)
  0xa9411404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9451c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  0x8b060088;       (* arm_ADD X8 X4 X6 *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b0700a6;       (* arm_ADD X6 X5 X7 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0xa9151808;       (* arm_STP X8 X6 X0 (Immediate_Offset (iword (&336))) *)
  0xa9191404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&400))) *)
  0xa9421404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  0xa9461c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&96))) *)
  0x8b060088;       (* arm_ADD X8 X4 X6 *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0xcb060063;       (* arm_SUB X3 X3 X6 *)
  0x8b0700a4;       (* arm_ADD X4 X5 X7 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0xa9161008;       (* arm_STP X8 X4 X0 (Immediate_Offset (iword (&352))) *)
  0xa91a1403;       (* arm_STP X3 X5 X0 (Immediate_Offset (iword (&416))) *)
  0xa9431003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&48))) *)
  0xa9471805;       (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&112))) *)
  0x8b050067;       (* arm_ADD X7 X3 X5 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0xcb050063;       (* arm_SUB X3 X3 X5 *)
  0x8b060085;       (* arm_ADD X5 X4 X6 *)
  0x8b020082;       (* arm_ADD X2 X4 X2 *)
  0xcb060042;       (* arm_SUB X2 X2 X6 *)
  0xa9171407;       (* arm_STP X7 X5 X0 (Immediate_Offset (iword (&368))) *)
  0xa91b0803;       (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&432))) *)
  0xa9540c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&320))) *)
  0xa9551404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&336))) *)
  0xa9561c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&352))) *)
  0xa9572408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&368))) *)
  0x8b06004a;       (* arm_ADD X10 X2 X6 *)
  0x8b07006b;       (* arm_ADD X11 X3 X7 *)
  0x8b08008c;       (* arm_ADD X12 X4 X8 *)
  0x8b0900ad;       (* arm_ADD X13 X5 X9 *)
  0xd37ff84e;       (* arm_LSL X14 X2 1 *)
  0xd37ff86f;       (* arm_LSL X15 X3 1 *)
  0xd37ff890;       (* arm_LSL X16 X4 1 *)
  0xd37ff8a5;       (* arm_LSL X5 X5 1 *)
  0xd37ff8d1;       (* arm_LSL X17 X6 1 *)
  0xd37ff8f5;       (* arm_LSL X21 X7 1 *)
  0xd37ff916;       (* arm_LSL X22 X8 1 *)
  0xd37ff929;       (* arm_LSL X9 X9 1 *)
  0xd37ff957;       (* arm_LSL X23 X10 1 *)
  0xd37ff978;       (* arm_LSL X24 X11 1 *)
  0xd37ff999;       (* arm_LSL X25 X12 1 *)
  0xd37ff9ba;       (* arm_LSL X26 X13 1 *)
  0xa9002fea;       (* arm_STP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa90137ec;       (* arm_STP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa9043fee;       (* arm_STP X14 X15 SP (Immediate_Offset (iword (&64))) *)
  0xa90517f0;       (* arm_STP X16 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa90657f1;       (* arm_STP X17 X21 SP (Immediate_Offset (iword (&96))) *)
  0xa90727f6;       (* arm_STP X22 X9 SP (Immediate_Offset (iword (&112))) *)
  0x9b027c4d;       (* arm_MUL X13 X2 X2 *)
  0x9bc27c42;       (* arm_UMULH X2 X2 X2 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0xeb0e01a5;       (* arm_SUBS X5 X13 X14 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b047c8e;       (* arm_MUL X14 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xeb0e00a5;       (* arm_SUBS X5 X5 X14 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b1a7d64;       (* arm_MUL X4 X11 X26 *)
  0x9bda7d6b;       (* arm_UMULH X11 X11 X26 *)
  0x9b0c7d8e;       (* arm_MUL X14 X12 X12 *)
  0x9bcc7d8c;       (* arm_UMULH X12 X12 X12 *)
  0xab0e0084;       (* arm_ADDS X4 X4 X14 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0x9a0b0063;       (* arm_ADC X3 X3 X11 *)
  0xeb0d0084;       (* arm_SUBS X4 X4 X13 *)
  0xda020162;       (* arm_SBC X2 X11 X2 *)
  0x9b0a7d4b;       (* arm_MUL X11 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0xab0b0084;       (* arm_ADDS X4 X4 X11 *)
  0x9a0a0042;       (* arm_ADC X2 X2 X10 *)
  0x9b067cca;       (* arm_MUL X10 X6 X6 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b097ce6;       (* arm_MUL X6 X7 X9 *)
  0x9bc97ce7;       (* arm_UMULH X7 X7 X9 *)
  0xab060084;       (* arm_ADDS X4 X4 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b087d06;       (* arm_MUL X6 X8 X8 *)
  0x9bc87d07;       (* arm_UMULH X7 X8 X8 *)
  0xab060084;       (* arm_ADDS X4 X4 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dca6;       (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x9240dc85;       (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e042;       (* arm_EXTR X2 X2 X4 56 *)
  0xa9541c04;       (* arm_LDP X4 X7 X0 (Immediate_Offset (iword (&320))) *)
  0xa94423e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  0x9b087c87;       (* arm_MUL X7 X4 X8 *)
  0x9bc87c84;       (* arm_UMULH X4 X4 X8 *)
  0xa9552408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&336))) *)
  0xa9452be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  0x9b0a7d09;       (* arm_MUL X9 X8 X10 *)
  0x9bca7d08;       (* arm_UMULH X8 X8 X10 *)
  0xeb0900e9;       (* arm_SUBS X9 X7 X9 *)
  0xda080088;       (* arm_SBC X8 X4 X8 *)
  0xa9412fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94333eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b0129;       (* arm_ADDS X9 X9 X11 *)
  0x9a0a0108;       (* arm_ADC X8 X8 X10 *)
  0xeb070167;       (* arm_SUBS X7 X11 X7 *)
  0xda040144;       (* arm_SBC X4 X10 X4 *)
  0xa9402fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94233eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&32))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b00e7;       (* arm_ADDS X7 X7 X11 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xa9562c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&352))) *)
  0xa94633eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&96))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b0129;       (* arm_ADDS X9 X9 X11 *)
  0x9a0a0108;       (* arm_ADC X8 X8 X10 *)
  0xa9572c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&368))) *)
  0xa94733eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b00e7;       (* arm_ADDS X7 X7 X11 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e103;       (* arm_EXTR X3 X8 X3 56 *)
  0xab0200e2;       (* arm_ADDS X2 X7 X2 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa9542004;       (* arm_LDP X4 X8 X0 (Immediate_Offset (iword (&320))) *)
  0xa9452fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  0x9b0a7c8b;       (* arm_MUL X11 X4 X10 *)
  0x9bca7c84;       (* arm_UMULH X4 X4 X10 *)
  0x9b087d0a;       (* arm_MUL X10 X8 X8 *)
  0x9bc87d08;       (* arm_UMULH X8 X8 X8 *)
  0xab0a016a;       (* arm_ADDS X10 X11 X10 *)
  0x9a080084;       (* arm_ADC X4 X4 X8 *)
  0xa9552c08;       (* arm_LDP X8 X11 X0 (Immediate_Offset (iword (&336))) *)
  0x9b0b7d68;       (* arm_MUL X8 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xeb080148;       (* arm_SUBS X8 X10 X8 *)
  0xda0b008b;       (* arm_SBC X11 X4 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb0a018a;       (* arm_SUBS X10 X12 X10 *)
  0xda0401a4;       (* arm_SBC X4 X13 X4 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0e7d8f;       (* arm_MUL X15 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab0f014a;       (* arm_ADDS X10 X10 X15 *)
  0x9a0c0084;       (* arm_ADC X4 X4 X12 *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d0084;       (* arm_ADC X4 X4 X13 *)
  0xa956340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&352))) *)
  0xa9473fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&112))) *)
  0x9b0e7d8f;       (* arm_MUL X15 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab0f0108;       (* arm_ADDS X8 X8 X15 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xa957340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&368))) *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d0084;       (* arm_ADC X4 X4 X13 *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x9a1f0168;       (* arm_ADC X8 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e103;       (* arm_EXTR X3 X8 X3 56 *)
  0xab020142;       (* arm_ADDS X2 X10 X2 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa9542804;       (* arm_LDP X4 X10 X0 (Immediate_Offset (iword (&320))) *)
  0xa94537ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&80))) *)
  0x9b0d7c8e;       (* arm_MUL X14 X4 X13 *)
  0x9bcd7c84;       (* arm_UMULH X4 X4 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xa94037ea;       (* arm_LDP X10 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7d50;       (* arm_MUL X16 X10 X15 *)
  0x9bcf7d4a;       (* arm_UMULH X10 X10 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f020e;       (* arm_ADDS X14 X16 X15 *)
  0x9a0d014a;       (* arm_ADC X10 X10 X13 *)
  0xeb0c01cd;       (* arm_SUBS X13 X14 X12 *)
  0xda04014a;       (* arm_SBC X10 X10 X4 *)
  0xa9563c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&352))) *)
  0xa94747f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&112))) *)
  0x9b117dd5;       (* arm_MUL X21 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab15018c;       (* arm_ADDS X12 X12 X21 *)
  0x9a0e0084;       (* arm_ADC X4 X4 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e018c;       (* arm_ADDS X12 X12 X14 *)
  0x9a0f0084;       (* arm_ADC X4 X4 X15 *)
  0xab030183;       (* arm_ADDS X3 X12 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc6c;       (* arm_AND X12 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa91d300b;       (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&464))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0144;       (* arm_ADC X4 X10 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa91f2808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&496))) *)
  0x8b0300a3;       (* arm_ADD X3 X5 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa91c0805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&448))) *)
  0xa91e0c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&480))) *)
  0xa9580c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&384))) *)
  0xa9591404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&400))) *)
  0xa95a1c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&416))) *)
  0xa95b2408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&432))) *)
  0x8b06004a;       (* arm_ADD X10 X2 X6 *)
  0x8b07006b;       (* arm_ADD X11 X3 X7 *)
  0x8b08008c;       (* arm_ADD X12 X4 X8 *)
  0x8b0900ad;       (* arm_ADD X13 X5 X9 *)
  0xd37ff84e;       (* arm_LSL X14 X2 1 *)
  0xd37ff86f;       (* arm_LSL X15 X3 1 *)
  0xd37ff890;       (* arm_LSL X16 X4 1 *)
  0xd37ff8a5;       (* arm_LSL X5 X5 1 *)
  0xd37ff8d1;       (* arm_LSL X17 X6 1 *)
  0xd37ff8f5;       (* arm_LSL X21 X7 1 *)
  0xd37ff916;       (* arm_LSL X22 X8 1 *)
  0xd37ff929;       (* arm_LSL X9 X9 1 *)
  0xd37ff957;       (* arm_LSL X23 X10 1 *)
  0xd37ff978;       (* arm_LSL X24 X11 1 *)
  0xd37ff999;       (* arm_LSL X25 X12 1 *)
  0xd37ff9ba;       (* arm_LSL X26 X13 1 *)
  0xa9002fea;       (* arm_STP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa90137ec;       (* arm_STP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9036bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  0xa9043fee;       (* arm_STP X14 X15 SP (Immediate_Offset (iword (&64))) *)
  0xa90517f0;       (* arm_STP X16 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa90657f1;       (* arm_STP X17 X21 SP (Immediate_Offset (iword (&96))) *)
  0xa90727f6;       (* arm_STP X22 X9 SP (Immediate_Offset (iword (&112))) *)
  0x9b027c4d;       (* arm_MUL X13 X2 X2 *)
  0x9bc27c42;       (* arm_UMULH X2 X2 X2 *)
  0x9b057c6e;       (* arm_MUL X14 X3 X5 *)
  0x9bc57c63;       (* arm_UMULH X3 X3 X5 *)
  0xeb0e01a5;       (* arm_SUBS X5 X13 X14 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b047c8e;       (* arm_MUL X14 X4 X4 *)
  0x9bc47c84;       (* arm_UMULH X4 X4 X4 *)
  0xeb0e00a5;       (* arm_SUBS X5 X5 X14 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b1a7d64;       (* arm_MUL X4 X11 X26 *)
  0x9bda7d6b;       (* arm_UMULH X11 X11 X26 *)
  0x9b0c7d8e;       (* arm_MUL X14 X12 X12 *)
  0x9bcc7d8c;       (* arm_UMULH X12 X12 X12 *)
  0xab0e0084;       (* arm_ADDS X4 X4 X14 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0xab0400a5;       (* arm_ADDS X5 X5 X4 *)
  0x9a0b0063;       (* arm_ADC X3 X3 X11 *)
  0xeb0d0084;       (* arm_SUBS X4 X4 X13 *)
  0xda020162;       (* arm_SBC X2 X11 X2 *)
  0x9b0a7d4b;       (* arm_MUL X11 X10 X10 *)
  0x9bca7d4a;       (* arm_UMULH X10 X10 X10 *)
  0xab0b0084;       (* arm_ADDS X4 X4 X11 *)
  0x9a0a0042;       (* arm_ADC X2 X2 X10 *)
  0x9b067cca;       (* arm_MUL X10 X6 X6 *)
  0x9bc67cc6;       (* arm_UMULH X6 X6 X6 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b097ce6;       (* arm_MUL X6 X7 X9 *)
  0x9bc97ce7;       (* arm_UMULH X7 X7 X9 *)
  0xab060084;       (* arm_ADDS X4 X4 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b087d06;       (* arm_MUL X6 X8 X8 *)
  0x9bc87d07;       (* arm_UMULH X7 X8 X8 *)
  0xab060084;       (* arm_ADDS X4 X4 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dca6;       (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x9240dc85;       (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e042;       (* arm_EXTR X2 X2 X4 56 *)
  0xa9581c04;       (* arm_LDP X4 X7 X0 (Immediate_Offset (iword (&384))) *)
  0xa94423e7;       (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  0x9b087c87;       (* arm_MUL X7 X4 X8 *)
  0x9bc87c84;       (* arm_UMULH X4 X4 X8 *)
  0xa9592408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&400))) *)
  0xa9452be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  0x9b0a7d09;       (* arm_MUL X9 X8 X10 *)
  0x9bca7d08;       (* arm_UMULH X8 X8 X10 *)
  0xeb0900e9;       (* arm_SUBS X9 X7 X9 *)
  0xda080088;       (* arm_SBC X8 X4 X8 *)
  0xa9412fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94333eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b0129;       (* arm_ADDS X9 X9 X11 *)
  0x9a0a0108;       (* arm_ADC X8 X8 X10 *)
  0xeb070167;       (* arm_SUBS X7 X11 X7 *)
  0xda040144;       (* arm_SBC X4 X10 X4 *)
  0xa9402fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94233eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&32))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b00e7;       (* arm_ADDS X7 X7 X11 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xa95a2c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&416))) *)
  0xa94633eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&96))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b0129;       (* arm_ADDS X9 X9 X11 *)
  0x9a0a0108;       (* arm_ADC X8 X8 X10 *)
  0xa95b2c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
  0xa94733eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  0x9b0c7d4b;       (* arm_MUL X11 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0b00e7;       (* arm_ADDS X7 X7 X11 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e103;       (* arm_EXTR X3 X8 X3 56 *)
  0xab0200e2;       (* arm_ADDS X2 X7 X2 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa9582004;       (* arm_LDP X4 X8 X0 (Immediate_Offset (iword (&384))) *)
  0xa9452fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  0x9b0a7c8b;       (* arm_MUL X11 X4 X10 *)
  0x9bca7c84;       (* arm_UMULH X4 X4 X10 *)
  0x9b087d0a;       (* arm_MUL X10 X8 X8 *)
  0x9bc87d08;       (* arm_UMULH X8 X8 X8 *)
  0xab0a016a;       (* arm_ADDS X10 X11 X10 *)
  0x9a080084;       (* arm_ADC X4 X4 X8 *)
  0xa9592c08;       (* arm_LDP X8 X11 X0 (Immediate_Offset (iword (&400))) *)
  0x9b0b7d68;       (* arm_MUL X8 X11 X11 *)
  0x9bcb7d6b;       (* arm_UMULH X11 X11 X11 *)
  0xeb080148;       (* arm_SUBS X8 X10 X8 *)
  0xda0b008b;       (* arm_SBC X11 X4 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb0a018a;       (* arm_SUBS X10 X12 X10 *)
  0xda0401a4;       (* arm_SBC X4 X13 X4 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0e7d8f;       (* arm_MUL X15 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab0f014a;       (* arm_ADDS X10 X10 X15 *)
  0x9a0c0084;       (* arm_ADC X4 X4 X12 *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d0084;       (* arm_ADC X4 X4 X13 *)
  0xa95a340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&416))) *)
  0xa9473fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&112))) *)
  0x9b0e7d8f;       (* arm_MUL X15 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab0f0108;       (* arm_ADDS X8 X8 X15 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xa95b340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  0x9b0d7dac;       (* arm_MUL X12 X13 X13 *)
  0x9bcd7dad;       (* arm_UMULH X13 X13 X13 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d0084;       (* arm_ADC X4 X4 X13 *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x9a1f0168;       (* arm_ADC X8 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e103;       (* arm_EXTR X3 X8 X3 56 *)
  0xab020142;       (* arm_ADDS X2 X10 X2 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa9582804;       (* arm_LDP X4 X10 X0 (Immediate_Offset (iword (&384))) *)
  0xa94537ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&80))) *)
  0x9b0d7c8e;       (* arm_MUL X14 X4 X13 *)
  0x9bcd7c84;       (* arm_UMULH X4 X4 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0a0084;       (* arm_ADC X4 X4 X10 *)
  0xa94037ea;       (* arm_LDP X10 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7d50;       (* arm_MUL X16 X10 X15 *)
  0x9bcf7d4a;       (* arm_UMULH X10 X10 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f020e;       (* arm_ADDS X14 X16 X15 *)
  0x9a0d014a;       (* arm_ADC X10 X10 X13 *)
  0xeb0c01cd;       (* arm_SUBS X13 X14 X12 *)
  0xda04014a;       (* arm_SBC X10 X10 X4 *)
  0xa95a3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  0xa94747f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&112))) *)
  0x9b117dd5;       (* arm_MUL X21 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab15018c;       (* arm_ADDS X12 X12 X21 *)
  0x9a0e0084;       (* arm_ADC X4 X4 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e018c;       (* arm_ADDS X12 X12 X14 *)
  0x9a0f0084;       (* arm_ADC X4 X4 X15 *)
  0xab030183;       (* arm_ADDS X3 X12 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc6c;       (* arm_AND X12 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa90933eb;       (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0144;       (* arm_ADC X4 X10 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e082;       (* arm_EXTR X2 X4 X2 56 *)
  0xa90b2be8;       (* arm_STP X8 X10 SP (Immediate_Offset (iword (&176))) *)
  0x8b0300a3;       (* arm_ADD X3 X5 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa9080be5;       (* arm_STP X5 X2 SP (Immediate_Offset (iword (&128))) *)
  0xa90a0fe4;       (* arm_STP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  0xb27fdfe2;       (* arm_MOV X2 (rvalue (word 144115188075855870)) *)
  0xb27edbe3;       (* arm_MOV X3 (rvalue (word 144115188075855868)) *)
  0xa95c1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&448))) *)
  0xa9481fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0xa91c17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&448))) *)
  0xa95d1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&464))) *)
  0xa9491fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  0x8b020084;       (* arm_ADD X4 X4 X2 *)
  0xcb060084;       (* arm_SUB X4 X4 X6 *)
  0x8b0200a5;       (* arm_ADD X5 X5 X2 *)
  0xcb0700a5;       (* arm_SUB X5 X5 X7 *)
  0xa91d17e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&464))) *)
  0xa95e1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&480))) *)
  0xa94a1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0xcb060063;       (* arm_SUB X3 X3 X6 *)
  0x8b0200a4;       (* arm_ADD X4 X5 X2 *)
  0xcb070084;       (* arm_SUB X4 X4 X7 *)
  0xa91e13e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&480))) *)
  0xa95f1003;       (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&496))) *)
  0xa94b1be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0xcb050063;       (* arm_SUB X3 X3 X5 *)
  0x8b020082;       (* arm_ADD X2 X4 X2 *)
  0xcb060042;       (* arm_SUB X2 X2 X6 *)
  0xa91f0be3;       (* arm_STP X3 X2 SP (Immediate_Offset (iword (&496))) *)
  0xd2931542;       (* arm_MOV X2 (rvalue (word 39082)) *)
  0xa95c13e3;       (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&448))) *)
  0xa9481be5;       (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  0x9b027c67;       (* arm_MUL X7 X3 X2 *)
  0x9bc27c63;       (* arm_UMULH X3 X3 X2 *)
  0xab0500e5;       (* arm_ADDS X5 X7 X5 *)
  0x9a1f0063;       (* arm_ADC X3 X3 XZR *)
  0x9240dca7;       (* arm_AND X7 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e063;       (* arm_EXTR X3 X3 X5 56 *)
  0x9b027c85;       (* arm_MUL X5 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab0300a3;       (* arm_ADDS X3 X5 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc65;       (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa95d1be4;       (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&464))) *)
  0xa94927e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  0x9b027c8a;       (* arm_MUL X10 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9b027cc4;       (* arm_MUL X4 X6 X2 *)
  0x9bc27cc6;       (* arm_UMULH X6 X6 X2 *)
  0xab090084;       (* arm_ADDS X4 X4 X9 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x9a1f00c4;       (* arm_ADC X4 X6 XZR *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa9191808;       (* arm_STP X8 X6 X0 (Immediate_Offset (iword (&400))) *)
  0xa95e1be4;       (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&480))) *)
  0xa94a27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  0x9b027c8a;       (* arm_MUL X10 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab030103;       (* arm_ADDS X3 X8 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc68;       (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9b027cc4;       (* arm_MUL X4 X6 X2 *)
  0x9bc27cc6;       (* arm_UMULH X6 X6 X2 *)
  0xab090084;       (* arm_ADDS X4 X4 X9 *)
  0x9a1f00c6;       (* arm_ADC X6 X6 XZR *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x9a1f00c4;       (* arm_ADC X4 X6 XZR *)
  0x9240dc66;       (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0xa95f27e4;       (* arm_LDP X4 X9 SP (Immediate_Offset (iword (&496))) *)
  0xa94b2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  0x9b027c8c;       (* arm_MUL X12 X4 X2 *)
  0x9bc27c84;       (* arm_UMULH X4 X4 X2 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f0084;       (* arm_ADC X4 X4 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e083;       (* arm_EXTR X3 X4 X3 56 *)
  0x9b027d24;       (* arm_MUL X4 X9 X2 *)
  0x9bc27d22;       (* arm_UMULH X2 X9 X2 *)
  0xab0b0084;       (* arm_ADDS X4 X4 X11 *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0xab030083;       (* arm_ADDS X3 X4 X3 *)
  0x9a1f0042;       (* arm_ADC X2 X2 XZR *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e042;       (* arm_EXTR X2 X2 X3 56 *)
  0xa91b100a;       (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&432))) *)
  0x8b0200e3;       (* arm_ADD X3 X7 X2 *)
  0x8b020102;       (* arm_ADD X2 X8 X2 *)
  0xa9181403;       (* arm_STP X3 X5 X0 (Immediate_Offset (iword (&384))) *)
  0xa91a1802;       (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&416))) *)
  0xa95c0c02;       (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&448))) *)
  0xa95d1404;       (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&464))) *)
  0xa95e1c06;       (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&480))) *)
  0xa95f2408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&496))) *)
  0xa9482fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xa94a3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa95c1c05;       (* arm_LDP X5 X7 X0 (Immediate_Offset (iword (&448))) *)
  0xa94827e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa95d2407;       (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&464))) *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xa95e2c09;       (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&480))) *)
  0xa94a37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0xa95f2c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&496))) *)
  0xa94b37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa95c2005;       (* arm_LDP X5 X8 X0 (Immediate_Offset (iword (&448))) *)
  0xa9492fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  0xa94837ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  0xa95d3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0xa95e340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&480))) *)
  0xa94b3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  0xa94a47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&160))) *)
  0xa95f5815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&496))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa95c2805;       (* arm_LDP X5 X10 X0 (Immediate_Offset (iword (&448))) *)
  0xa94937ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  0xa95d3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  0xa94847f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&128))) *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0xa95e3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  0xa94b47f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  0xa95f5815;       (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&496))) *)
  0xa94a63f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&160))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0xa901280b;       (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&16))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9032808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&48))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa9000805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&0))) *)
  0xa9020c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&32))) *)
  0xa95c0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&448))) *)
  0xa95d17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&464))) *)
  0xa95e1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&480))) *)
  0xa95f27e8;       (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&496))) *)
  0xa9582c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&384))) *)
  0xa959340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  0xa95a3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  0xa95b4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  0x8b060055;       (* arm_ADD X21 X2 X6 *)
  0x8b070076;       (* arm_ADD X22 X3 X7 *)
  0x8b080097;       (* arm_ADD X23 X4 X8 *)
  0x8b0900b8;       (* arm_ADD X24 X5 X9 *)
  0x8b0e0159;       (* arm_ADD X25 X10 X14 *)
  0x8b0f017a;       (* arm_ADD X26 X11 X15 *)
  0x8b10019b;       (* arm_ADD X27 X12 X16 *)
  0x8b1101bc;       (* arm_ADD X28 X13 X17 *)
  0xa9005bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  0xa90163f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  0xa9026bf9;       (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  0xa90373fb;       (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  0x9b0a7c5d;       (* arm_MUL X29 X2 X10 *)
  0x9bca7c42;       (* arm_UMULH X2 X2 X10 *)
  0x9b0d7c6a;       (* arm_MUL X10 X3 X13 *)
  0x9bcd7c63;       (* arm_UMULH X3 X3 X13 *)
  0xeb0a03aa;       (* arm_SUBS X10 X29 X10 *)
  0xda030043;       (* arm_SBC X3 X2 X3 *)
  0x9b0c7c8d;       (* arm_MUL X13 X4 X12 *)
  0x9bcc7c84;       (* arm_UMULH X4 X4 X12 *)
  0xeb0d014a;       (* arm_SUBS X10 X10 X13 *)
  0xda040063;       (* arm_SBC X3 X3 X4 *)
  0x9b0b7ca4;       (* arm_MUL X4 X5 X11 *)
  0x9bcb7ca5;       (* arm_UMULH X5 X5 X11 *)
  0xeb040144;       (* arm_SUBS X4 X10 X4 *)
  0xda050063;       (* arm_SBC X3 X3 X5 *)
  0x9b1c7ec5;       (* arm_MUL X5 X22 X28 *)
  0x9bdc7eca;       (* arm_UMULH X10 X22 X28 *)
  0x9b1b7eeb;       (* arm_MUL X11 X23 X27 *)
  0x9bdb7eec;       (* arm_UMULH X12 X23 X27 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0x9b1a7f0b;       (* arm_MUL X11 X24 X26 *)
  0x9bda7f0c;       (* arm_UMULH X12 X24 X26 *)
  0xab0b00a5;       (* arm_ADDS X5 X5 X11 *)
  0x9a0c014a;       (* arm_ADC X10 X10 X12 *)
  0xab050084;       (* arm_ADDS X4 X4 X5 *)
  0x9a0a0063;       (* arm_ADC X3 X3 X10 *)
  0xeb1d00a5;       (* arm_SUBS X5 X5 X29 *)
  0xda020142;       (* arm_SBC X2 X10 X2 *)
  0x9b197eaa;       (* arm_MUL X10 X21 X25 *)
  0x9bd97eab;       (* arm_UMULH X11 X21 X25 *)
  0xab0a00a5;       (* arm_ADDS X5 X5 X10 *)
  0x9a0b0042;       (* arm_ADC X2 X2 X11 *)
  0x9b0e7cca;       (* arm_MUL X10 X6 X14 *)
  0x9bce7cc6;       (* arm_UMULH X6 X6 X14 *)
  0xab0a0084;       (* arm_ADDS X4 X4 X10 *)
  0x9a060063;       (* arm_ADC X3 X3 X6 *)
  0x9b117ce6;       (* arm_MUL X6 X7 X17 *)
  0x9bd17ce7;       (* arm_UMULH X7 X7 X17 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b107d06;       (* arm_MUL X6 X8 X16 *)
  0x9bd07d07;       (* arm_UMULH X7 X8 X16 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9b0f7d26;       (* arm_MUL X6 X9 X15 *)
  0x9bcf7d27;       (* arm_UMULH X7 X9 X15 *)
  0xab0600a5;       (* arm_ADDS X5 X5 X6 *)
  0x9a070042;       (* arm_ADC X2 X2 X7 *)
  0x9240dc86;       (* arm_AND X6 X4 (rvalue (word 72057594037927935)) *)
  0x93c4e063;       (* arm_EXTR X3 X3 X4 56 *)
  0x9240dca4;       (* arm_AND X4 X5 (rvalue (word 72057594037927935)) *)
  0x93c5e042;       (* arm_EXTR X2 X2 X5 56 *)
  0xa95c1fe5;       (* arm_LDP X5 X7 SP (Immediate_Offset (iword (&448))) *)
  0xa9582408;       (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&384))) *)
  0x9b097caa;       (* arm_MUL X10 X5 X9 *)
  0x9bc97ca5;       (* arm_UMULH X5 X5 X9 *)
  0x9b087ce9;       (* arm_MUL X9 X7 X8 *)
  0x9bc87ce7;       (* arm_UMULH X7 X7 X8 *)
  0xab090148;       (* arm_ADDS X8 X10 X9 *)
  0x9a0700a5;       (* arm_ADC X5 X5 X7 *)
  0xa95d27e7;       (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&464))) *)
  0xa9592c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&400))) *)
  0x9b0b7cec;       (* arm_MUL X12 X7 X11 *)
  0x9bcb7ce7;       (* arm_UMULH X7 X7 X11 *)
  0xeb0c010b;       (* arm_SUBS X11 X8 X12 *)
  0xda0700a7;       (* arm_SBC X7 X5 X7 *)
  0x9b0a7d2c;       (* arm_MUL X12 X9 X10 *)
  0x9bca7d29;       (* arm_UMULH X9 X9 X10 *)
  0xeb0c016a;       (* arm_SUBS X10 X11 X12 *)
  0xda0900e7;       (* arm_SBC X7 X7 X9 *)
  0xa9412fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&16))) *)
  0xa94337ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&48))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0x9b0c7d6d;       (* arm_MUL X13 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0d01cc;       (* arm_ADDS X12 X14 X13 *)
  0x9a0b0129;       (* arm_ADC X9 X9 X11 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0xeb080188;       (* arm_SUBS X8 X12 X8 *)
  0xda050125;       (* arm_SBC X5 X9 X5 *)
  0xa9402fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&0))) *)
  0xa94237ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0900a5;       (* arm_ADC X5 X5 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090108;       (* arm_ADDS X8 X8 X9 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xa95e2fe9;       (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&480))) *)
  0xa95a340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&416))) *)
  0x9b0d7d2e;       (* arm_MUL X14 X9 X13 *)
  0x9bcd7d29;       (* arm_UMULH X9 X9 X13 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0900e7;       (* arm_ADC X7 X7 X9 *)
  0x9b0c7d69;       (* arm_MUL X9 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x9a0b00e7;       (* arm_ADC X7 X7 X11 *)
  0xa95f2fea;       (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&496))) *)
  0xa95b340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  0x9b0d7d4e;       (* arm_MUL X14 X10 X13 *)
  0x9bcd7d4a;       (* arm_UMULH X10 X10 X13 *)
  0xab0e0108;       (* arm_ADDS X8 X8 X14 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b0c7d6a;       (* arm_MUL X10 X11 X12 *)
  0x9bcc7d6b;       (* arm_UMULH X11 X11 X12 *)
  0xab0a0108;       (* arm_ADDS X8 X8 X10 *)
  0x9a0b00a5;       (* arm_ADC X5 X5 X11 *)
  0xab030123;       (* arm_ADDS X3 X9 X3 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x9240dc69;       (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0e3;       (* arm_EXTR X3 X7 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc47;       (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa95c23e5;       (* arm_LDP X5 X8 SP (Immediate_Offset (iword (&448))) *)
  0xa9592c0a;       (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&400))) *)
  0xa958340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&384))) *)
  0xa95d3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&464))) *)
  0x9b0a7cb0;       (* arm_MUL X16 X5 X10 *)
  0x9bca7ca5;       (* arm_UMULH X5 X5 X10 *)
  0x9b0d7d0a;       (* arm_MUL X10 X8 X13 *)
  0x9bcd7d08;       (* arm_UMULH X8 X8 X13 *)
  0xab0a020a;       (* arm_ADDS X10 X16 X10 *)
  0x9a0800a5;       (* arm_ADC X5 X5 X8 *)
  0x9b0c7dc8;       (* arm_MUL X8 X14 X12 *)
  0x9bcc7dcc;       (* arm_UMULH X12 X14 X12 *)
  0xab080148;       (* arm_ADDS X8 X10 X8 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0x9b0b7dea;       (* arm_MUL X10 X15 X11 *)
  0x9bcb7deb;       (* arm_UMULH X11 X15 X11 *)
  0xeb0a010a;       (* arm_SUBS X10 X8 X10 *)
  0xda0b00ab;       (* arm_SBC X11 X5 X11 *)
  0xa94137ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0x9b0f7db0;       (* arm_MUL X16 X13 X15 *)
  0x9bcf7dad;       (* arm_UMULH X13 X13 X15 *)
  0xab10014a;       (* arm_ADDS X10 X10 X16 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0xeb080208;       (* arm_SUBS X8 X16 X8 *)
  0xda0501a5;       (* arm_SBC X5 X13 X5 *)
  0xa9403fed;       (* arm_LDP X13 X15 SP (Immediate_Offset (iword (&0))) *)
  0xa94247f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&32))) *)
  0x9b0e7db5;       (* arm_MUL X21 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab150108;       (* arm_ADDS X8 X8 X21 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b117ded;       (* arm_MUL X13 X15 X17 *)
  0x9bd17dee;       (* arm_UMULH X14 X15 X17 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107d8d;       (* arm_MUL X13 X12 X16 *)
  0x9bd07d8c;       (* arm_UMULH X12 X12 X16 *)
  0xab0d0108;       (* arm_ADDS X8 X8 X13 *)
  0x9a0c00a5;       (* arm_ADC X5 X5 X12 *)
  0xa95e37ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&480))) *)
  0xa95b3c0e;       (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&432))) *)
  0xa95a4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  0xa95f5bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&496))) *)
  0x9b0e7d97;       (* arm_MUL X23 X12 X14 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0xab17014a;       (* arm_ADDS X10 X10 X23 *)
  0x9a0c016b;       (* arm_ADC X11 X11 X12 *)
  0x9b117dac;       (* arm_MUL X12 X13 X17 *)
  0x9bd17dad;       (* arm_UMULH X13 X13 X17 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b107eac;       (* arm_MUL X12 X21 X16 *)
  0x9bd07ead;       (* arm_UMULH X13 X21 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d016b;       (* arm_ADC X11 X11 X13 *)
  0x9b0f7ecc;       (* arm_MUL X12 X22 X15 *)
  0x9bcf7ecd;       (* arm_UMULH X13 X22 X15 *)
  0xab0c0108;       (* arm_ADDS X8 X8 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f016a;       (* arm_ADC X10 X11 XZR *)
  0x9240dc6b;       (* arm_AND X11 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e143;       (* arm_EXTR X3 X10 X3 56 *)
  0xab020102;       (* arm_ADDS X2 X8 X2 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc48;       (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa95c2be5;       (* arm_LDP X5 X10 SP (Immediate_Offset (iword (&448))) *)
  0xa959340c;       (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  0xa95d3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&464))) *)
  0xa9584410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&384))) *)
  0x9b0d7cb5;       (* arm_MUL X21 X5 X13 *)
  0x9bcd7ca5;       (* arm_UMULH X5 X5 X13 *)
  0x9b0c7d4d;       (* arm_MUL X13 X10 X12 *)
  0x9bcc7d4a;       (* arm_UMULH X10 X10 X12 *)
  0xab0d02ac;       (* arm_ADDS X12 X21 X13 *)
  0x9a0a00a5;       (* arm_ADC X5 X5 X10 *)
  0x9b117dca;       (* arm_MUL X10 X14 X17 *)
  0x9bd17dcd;       (* arm_UMULH X13 X14 X17 *)
  0xab0a018a;       (* arm_ADDS X10 X12 X10 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0x9b107dec;       (* arm_MUL X12 X15 X16 *)
  0x9bd07ded;       (* arm_UMULH X13 X15 X16 *)
  0xab0c014a;       (* arm_ADDS X10 X10 X12 *)
  0x9a0d00a5;       (* arm_ADC X5 X5 X13 *)
  0xa94037ec;       (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&0))) *)
  0xa9433fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  0xa94147f0;       (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&16))) *)
  0xa9425bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  0x9b0f7d97;       (* arm_MUL X23 X12 X15 *)
  0x9bcf7d8c;       (* arm_UMULH X12 X12 X15 *)
  0x9b0e7daf;       (* arm_MUL X15 X13 X14 *)
  0x9bce7dad;       (* arm_UMULH X13 X13 X14 *)
  0xab0f02ee;       (* arm_ADDS X14 X23 X15 *)
  0x9a0d018c;       (* arm_ADC X12 X12 X13 *)
  0x9b167e0d;       (* arm_MUL X13 X16 X22 *)
  0x9bd67e0f;       (* arm_UMULH X15 X16 X22 *)
  0xab0d01cd;       (* arm_ADDS X13 X14 X13 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0x9b157e2e;       (* arm_MUL X14 X17 X21 *)
  0x9bd57e2f;       (* arm_UMULH X15 X17 X21 *)
  0xab0e01ad;       (* arm_ADDS X13 X13 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xeb0a01ad;       (* arm_SUBS X13 X13 X10 *)
  0xda05018c;       (* arm_SBC X12 X12 X5 *)
  0xa95e3fee;       (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&480))) *)
  0xa95b4410;       (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  0xa95f5bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&496))) *)
  0xa95a6017;       (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&416))) *)
  0x9b117dd9;       (* arm_MUL X25 X14 X17 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0xab19014a;       (* arm_ADDS X10 X10 X25 *)
  0x9a0e00a5;       (* arm_ADC X5 X5 X14 *)
  0x9b107dee;       (* arm_MUL X14 X15 X16 *)
  0x9bd07def;       (* arm_UMULH X15 X15 X16 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b187eae;       (* arm_MUL X14 X21 X24 *)
  0x9bd87eaf;       (* arm_UMULH X15 X21 X24 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0x9b177ece;       (* arm_MUL X14 X22 X23 *)
  0x9bd77ecf;       (* arm_UMULH X15 X22 X23 *)
  0xab0e014a;       (* arm_ADDS X10 X10 X14 *)
  0x9a0f00a5;       (* arm_ADC X5 X5 X15 *)
  0xab030143;       (* arm_ADDS X3 X10 X3 *)
  0x9a1f00a5;       (* arm_ADC X5 X5 XZR *)
  0x9240dc6a;       (* arm_AND X10 X3 (rvalue (word 72057594037927935)) *)
  0x93c3e0a3;       (* arm_EXTR X3 X5 X3 56 *)
  0xa905280b;       (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&80))) *)
  0xab0201a2;       (* arm_ADDS X2 X13 X2 *)
  0x9a1f0185;       (* arm_ADC X5 X12 XZR *)
  0x9240dc4a;       (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  0x93c2e0a2;       (* arm_EXTR X2 X5 X2 56 *)
  0xa9072808;       (* arm_STP X8 X10 X0 (Immediate_Offset (iword (&112))) *)
  0x8b030083;       (* arm_ADD X3 X4 X3 *)
  0x8b020063;       (* arm_ADD X3 X3 X2 *)
  0x8b0200c2;       (* arm_ADD X2 X6 X2 *)
  0x9240dc64;       (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  0xd378fc63;       (* arm_LSR X3 X3 56 *)
  0x8b0300e3;       (* arm_ADD X3 X7 X3 *)
  0x9240dc45;       (* arm_AND X5 X2 (rvalue (word 72057594037927935)) *)
  0xd378fc42;       (* arm_LSR X2 X2 56 *)
  0x8b020122;       (* arm_ADD X2 X9 X2 *)
  0xa9040805;       (* arm_STP X5 X2 X0 (Immediate_Offset (iword (&64))) *)
  0xa9060c04;       (* arm_STP X4 X3 X0 (Immediate_Offset (iword (&96))) *)
  0xd65f03c0;       (* arm_RET X30 *)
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

let CURVE448_X448_ALT_EXEC = ARM_MK_EXEC_RULE curve448_x448_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* Layout. The code is the function itself (0x0..0x2c08), the doubling       *)
(* subroutine called from it (0x2c0c..0x3e08) and a copy of                  *)
(* bignum_inv_p448 (0x3e0c..0x4cdc). After the prologue (saving              *)
(* X19..X30 and D8..D15, then reserving 1472 bytes) SP = stackpointer + 304  *)
(* in the statements below, and the main frame, relative to that SP, has     *)
(*                                                                           *)
(*   0     scratch (512 bytes)                                               *)
(*   512   the ladder state XN, ZN, XM, ZM and X1 (8 words each)             *)
(*   832   more scratch (512 bytes)                                          *)
(*   1344  a copy of the scalar (7 words)                                    *)
(*   1400  the result pointer                                                *)
(*   1408  Z in 7 words for the inverse, and its inverse                     *)
(*                                                                           *)
(* with the 304 bytes below SP reserved for the inverse, which uses the 160  *)
(* bytes just below SP. The pieces proved separately are the doubling        *)
(* subroutine (0x2c0c), the ladder step (0x114..0x249c), the conversion of   *)
(* ZN to 7 words (0x2554..0x2604), the multiplication by the inverse         *)
(* (0x2610..0x2aec) and the final full reduction and store (0x2aec..0x2bdc). *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The proof hints emitted by the code generator for the doubling, the       *)
(* ladder step and the multiplication by the inverse.                        *)
(* ------------------------------------------------------------------------- *)

let local_double_hints = [
  ("LEND", 42, [], [0; 320], "S");
  ("LEND", 42, [], [0; 384], "D");
  ("MBEG", 43, [], [1; 0; 320; 0; 320; 0; 448], "AA=S^2");
  ("MCOL", 108, ["X6"; "X3"], [0], "");
  ("MCOL", 110, ["X5"; "X2"], [4], "");
  ("MCOL", 150, ["X9"; "X3"], [1], "");
  ("MCOL", 154, ["X7"; "X2"], [5], "");
  ("MCOL", 203, ["X11"; "X3"], [2], "");
  ("MCOL", 207, ["X8"; "X2"], [6], "");
  ("MCOL", 239, ["X12"; "X3"], [3], "");
  ("MCOL", 244, ["X10"; "X2"], [7], "");
  ("MFIN", 254, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 256, [], [0; 448], "AA");
  ("MBEG", 257, [], [1; 0; 384; 0; 384; 1; 128], "BB=D^2");
  ("MCOL", 322, ["X6"; "X3"], [0], "");
  ("MCOL", 324, ["X5"; "X2"], [4], "");
  ("MCOL", 364, ["X9"; "X3"], [1], "");
  ("MCOL", 368, ["X7"; "X2"], [5], "");
  ("MCOL", 417, ["X11"; "X3"], [2], "");
  ("MCOL", 421, ["X8"; "X2"], [6], "");
  ("MCOL", 453, ["X12"; "X3"], [3], "");
  ("MCOL", 458, ["X10"; "X2"], [7], "");
  ("MFIN", 468, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 470, [], [1; 128], "BB");
  ("LEND", 500, [], [1; 448], "S2");
  ("CBEG", 501, [], [39082; 1; 448; 1; 128; 0; 384], "D=39082*S2+BB");
  ("CCOL", 509, ["X7"; "X3"], [0], "");
  ("CCOL", 517, ["X5"; "X3"], [1], "");
  ("CCOL", 527, ["X8"; "X3"], [2], "");
  ("CCOL", 535, ["X6"; "X3"], [3], "");
  ("CCOL", 546, ["X8"; "X3"], [4], "");
  ("CCOL", 554, ["X6"; "X3"], [5], "");
  ("CCOL", 564, ["X10"; "X3"], [6], "");
  ("CCOL", 572, ["X4"; "X2"], [7], "");
  ("CFIN", 575, ["X3"; "X2"], [], "");
  ("CEND", 577, [], [0; 384], "D");
  ("MBEG", 578, [], [0; 0; 448; 1; 128; 0; 0], "XN=AA*BB");
  ("MCOL", 647, ["X6"; "X3"], [0], "");
  ("MCOL", 649, ["X4"; "X2"], [4], "");
  ("MCOL", 713, ["X9"; "X3"], [1], "");
  ("MCOL", 717, ["X7"; "X2"], [5], "");
  ("MCOL", 781, ["X11"; "X3"], [2], "");
  ("MCOL", 785, ["X8"; "X2"], [6], "");
  ("MCOL", 847, ["X10"; "X3"], [3], "");
  ("MCOL", 852, ["X10"; "X2"], [7], "");
  ("MFIN", 862, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 864, [], [0; 0], "XN");
  ("MBEG", 865, [], [0; 1; 448; 0; 384; 0; 64], "ZN=S2*D");
  ("MCOL", 934, ["X6"; "X3"], [0], "");
  ("MCOL", 936, ["X4"; "X2"], [4], "");
  ("MCOL", 1000, ["X9"; "X3"], [1], "");
  ("MCOL", 1004, ["X7"; "X2"], [5], "");
  ("MCOL", 1068, ["X11"; "X3"], [2], "");
  ("MCOL", 1072, ["X8"; "X2"], [6], "");
  ("MCOL", 1134, ["X10"; "X3"], [3], "");
  ("MCOL", 1139, ["X10"; "X2"], [7], "");
  ("MFIN", 1149, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1151, [], [0; 64], "ZN")
];;

let local_body_hints = [
  ("LC", 24, ["X14"; "X4"], [], "");
  ("LC", 26, ["X15"; "X6"], [], "");
  ("LC", 37, ["X5"; "X4"], [], "");
  ("LC", 40, ["X7"; "X6"], [], "");
  ("NM", 43, ["SP"], [192], "");
  ("NM", 45, ["SP"], [256], "");
  ("NH", 50, ["Q3"], [1; 0], "LOAD");
  ("NH", 54, ["Q1"], [1; 1], "LOAD");
  ("LC", 69, ["X8"; "X4"], [], "");
  ("LC", 72, ["X10"; "X6"], [], "");
  ("LC", 83, ["X9"; "X4"], [], "");
  ("LC", 86, ["X11"; "X6"], [], "");
  ("NM", 89, ["SP"], [208], "");
  ("NM", 91, ["SP"], [272], "");
  ("NH", 96, ["Q5"], [1; 2], "LOAD");
  ("NH", 100, ["Q2"], [1; 3], "LOAD");
  ("LC", 117, ["X8"; "X4"], [], "");
  ("LC", 120, ["X6"; "X3"], [], "");
  ("LC", 131, ["X9"; "X4"], [], "");
  ("LC", 134, ["X11"; "X3"], [], "");
  ("NM", 137, ["SP"], [224], "");
  ("NM", 139, ["SP"], [288], "");
  ("NH", 144, ["Q7"], [1; 4], "LOAD");
  ("NH", 148, ["Q4"], [1; 5], "LOAD");
  ("LC", 163, ["X10"; "X4"], [], "");
  ("LC", 166, ["X13"; "X3"], [], "");
  ("LC", 177, ["X12"; "X4"], [], "");
  ("LC", 180, ["X3"; "X2"], [], "");
  ("NM", 183, ["SP"], [240], "");
  ("NM", 185, ["SP"], [304], "");
  ("NH", 190, ["Q9"], [1; 6], "LOAD");
  ("NH", 194, ["Q6"], [1; 7], "LOAD");
  ("NLD", 194, [], [1; 1; 192; 1; 256], "T,E");
  ("LEND", 196, [], [0; 320], "S");
  ("LEND", 196, [], [0; 384], "D");
  ("LEND", 196, [], [1; 192], "SN");
  ("LEND", 196, [], [1; 256], "SM");
  ("NM", 202, ["SP"], [384], "");
  ("NM", 203, ["SP"], [320], "");
  ("NH", 208, ["Q11"], [2; 0], "LOAD");
  ("NH", 212, ["Q8"], [2; 1], "LOAD");
  ("NM", 212, ["SP"], [400], "");
  ("NM", 213, ["SP"], [336], "");
  ("NH", 218, ["Q13"], [2; 2], "LOAD");
  ("NH", 222, ["Q10"], [2; 3], "LOAD");
  ("LEND", 224, [], [1; 320], "DN");
  ("LEND", 224, [], [1; 384], "DM");
  ("NM", 224, ["SP"], [416], "");
  ("NM", 225, ["SP"], [352], "");
  ("NH", 230, ["Q15"], [2; 4], "LOAD");
  ("NH", 234, ["Q12"], [2; 5], "LOAD");
  ("NM", 234, ["SP"], [432], "");
  ("NM", 235, ["SP"], [368], "");
  ("NH", 240, ["Q17"], [2; 6], "LOAD");
  ("NH", 244, ["Q0"], [2; 7], "LOAD");
  ("NLD", 244, [], [2; 1; 384; 1; 320], "G2,P");
  ("NS", 254, ["X2"], [-112; -96], "");
  ("NS", 255, ["X2"], [-80; -64], "");
  ("NS", 256, ["X2"], [-48; -32], "");
  ("NS", 257, ["X2"], [-16; 0], "");
  ("NS", 258, ["X2"], [32; 48], "");
  ("MBEG", 259, [], [1; 0; 320; 0; 320; 0; 448], "AA=S^2");
  ("NS", 261, ["X2"], [64; 80], "");
  ("NS", 263, ["X2"], [112; 128], "");
  ("NS", 266, ["X2"], [144; 160], "");
  ("NBEG", 268, [], [1; 2; 0], "");
  ("NM", 268, ["X2"], [-112], "");
  ("NM", 289, ["X2"], [-48], "");
  ("NM", 314, ["X2"], [0], "");
  ("NM", 338, ["X2"], [80], "");
  ("NM", 360, ["X2"], [-16], "");
  ("MCOL", 362, ["X7"; "X4"], [0], "");
  ("MCOL", 365, ["X6"; "X3"], [4], "");
  ("NM", 384, ["X2"], [64], "");
  ("NM", 400, ["X2"], [-32], "");
  ("NM", 424, ["X2"], [48], "");
  ("MCOL", 429, ["X10"; "X4"], [1], "");
  ("MCOL", 435, ["X8"; "X3"], [5], "");
  ("NM", 435, ["X2"], [32], "");
  ("NM", 441, ["X2"], [-96], "");
  ("NM", 457, ["X2"], [-80], "");
  ("NM", 467, ["X2"], [-64], "");
  ("NCOL", 474, ["Q0"], [0], "");
  ("NCOL", 477, ["Q13"], [2], "");
  ("NCOL", 479, ["Q14"], [4], "");
  ("NCOL", 482, ["Q15"], [6], "");
  ("NM", 484, ["X2"], [32], "");
  ("MCOL", 513, ["X12"; "X4"], [2], "");
  ("NM", 516, ["X2"], [160], "");
  ("MCOL", 519, ["X9"; "X3"], [6], "");
  ("NM", 538, ["X2"], [144], "");
  ("NM", 554, ["X2"], [128], "");
  ("NM", 565, ["X2"], [112], "");
  ("MCOL", 570, ["X13"; "X4"], [3], "");
  ("NM", 570, ["X2"], [48], "");
  ("MCOL", 578, ["X11"; "X3"], [7], "");
  ("NM", 586, ["X2"], [64], "");
  ("MFIN", 594, ["X6"; "X3"; "X5"; "X4"], [], "");
  ("MEND", 597, [], [0; 448], "AA");
  ("NM", 597, ["X2"], [80], "");
  ("MBEG", 599, [], [1; 0; 384; 0; 384; 1; 128], "BB=D^2");
  ("NCOL", 603, ["Q8"], [8], "");
  ("NCOL", 606, ["Q10"], [10], "");
  ("NCOL", 609, ["Q11"], [12], "");
  ("NCOL", 611, ["Q12"], [14], "");
  ("NM", 613, ["X2"], [-104], "");
  ("NM", 635, ["X2"], [-40], "");
  ("NM", 659, ["X2"], [-120], "");
  ("NM", 672, ["X2"], [-56], "");
  ("NM", 689, ["X2"], [8], "");
  ("MCOL", 702, ["X7"; "X4"], [0], "");
  ("NM", 702, ["X2"], [88], "");
  ("MCOL", 705, ["X6"; "X3"], [4], "");
  ("NM", 713, ["X2"], [-8], "");
  ("NM", 737, ["X2"], [72], "");
  ("NM", 753, ["X2"], [-24], "");
  ("MCOL", 769, ["X10"; "X4"], [1], "");
  ("MCOL", 775, ["X8"; "X3"], [5], "");
  ("NM", 778, ["X2"], [56], "");
  ("NM", 788, ["X2"], [40], "");
  ("NM", 794, ["X2"], [-88], "");
  ("NM", 810, ["X2"], [-72], "");
  ("NCOL", 822, ["Q1"], [1], "");
  ("NCOL", 825, ["Q2"], [3], "");
  ("NCOL", 827, ["Q3"], [5], "");
  ("NCOL", 830, ["Q4"], [7], "");
  ("NM", 832, ["X2"], [40], "");
  ("MCOL", 853, ["X12"; "X4"], [2], "");
  ("NM", 853, ["X2"], [24], "");
  ("MCOL", 859, ["X9"; "X3"], [6], "");
  ("NM", 867, ["X2"], [168], "");
  ("NM", 877, ["X2"], [152], "");
  ("NM", 894, ["X2"], [136], "");
  ("NM", 904, ["X2"], [120], "");
  ("MCOL", 910, ["X13"; "X4"], [3], "");
  ("NM", 910, ["X2"], [56], "");
  ("MCOL", 918, ["X11"; "X3"], [7], "");
  ("NM", 926, ["X2"], [72], "");
  ("MFIN", 934, ["X6"; "X3"; "X5"; "X4"], [], "");
  ("MEND", 937, [], [1; 128], "BB");
  ("NM", 937, ["X2"], [88], "");
  ("NCOL", 943, ["Q5"], [9], "");
  ("NCOL", 946, ["Q6"], [11], "");
  ("NCOL", 949, ["Q7"], [13], "");
  ("NCOL", 951, ["Q9"], [15], "");
  ("NCR", 962, ["Q0"], [0], "");
  ("NCR", 967, ["Q8"], [8], "");
  ("NCR", 973, ["Q1"], [1], "");
  ("NCR", 978, ["Q5"], [9], "");
  ("NCR", 984, ["Q13"], [2], "");
  ("LEND", 985, [], [1; 448], "S2");
  ("CBEG", 987, [], [39082; 1; 448; 1; 128; 0; 384], "D=39082*S2+BB");
  ("NCR", 989, ["Q10"], [10], "");
  ("NCR", 994, ["Q2"], [3], "");
  ("CCOL", 999, ["X7"; "X3"], [0], "");
  ("NCR", 1000, ["Q6"], [11], "");
  ("NCR", 1005, ["Q14"], [4], "");
  ("NCR", 1011, ["Q11"], [12], "");
  ("CCOL", 1012, ["X5"; "X3"], [1], "");
  ("NCR", 1016, ["Q3"], [5], "");
  ("NCR", 1021, ["Q7"], [13], "");
  ("NCR", 1027, ["Q15"], [6], "");
  ("CCOL", 1028, ["X8"; "X3"], [2], "");
  ("NCR", 1032, ["Q12"], [14], "");
  ("CCOL", 1041, ["X6"; "X3"], [3], "");
  ("NCR", 1043, ["Q4"], [7], "");
  ("NCR", 1046, ["Q9"], [15], "");
  ("NCR", 1051, ["Q0"], [0], "");
  ("NCR", 1056, ["Q8"], [8], "");
  ("NEND", 1056, ["Q0"; "Q1"; "Q13"; "Q2"; "Q14"; "Q3"; "Q15"; "Q4"; "Q8";
                  "Q5"; "Q10"; "Q6"; "Q11"; "Q7"; "Q12"; "Q9"], [3], "");
  ("CCOL", 1058, ["X8"; "X3"], [4], "");
  ("CCOL", 1071, ["X6"; "X3"], [5], "");
  ("CCOL", 1087, ["X10"; "X3"], [6], "");
  ("CCOL", 1099, ["X4"; "X2"], [7], "");
  ("CFIN", 1104, ["X3"; "X2"], [], "");
  ("CEND", 1107, [], [0; 384], "D");
  ("MBEG", 1109, [], [0; 0; 448; 1; 128; 0; 0], "XN=AA*BB");
  ("MCOL", 1219, ["X6"; "X3"], [0], "");
  ("MCOL", 1222, ["X4"; "X2"], [4], "");
  ("NH", 1297, ["Q0"], [4; 0], "LIN");
  ("NH", 1297, ["Q1"], [4; 1], "LIN");
  ("NH", 1297, ["Q2"], [4; 2], "LIN");
  ("NH", 1297, ["Q3"], [4; 3], "LIN");
  ("NH", 1297, ["Q4"], [4; 4], "LIN");
  ("NH", 1297, ["Q5"], [4; 5], "LIN");
  ("NH", 1297, ["Q6"], [4; 6], "LIN");
  ("NH", 1297, ["Q7"], [4; 7], "LIN");
  ("NLIN", 1297, [], [4; 3], "1,-1;1,1");
  ("NBEG", 1298, [], [4; 4; 1], "");
  ("MCOL", 1323, ["X9"; "X3"], [1], "");
  ("MCOL", 1330, ["X7"; "X2"], [5], "");
  ("MCOL", 1432, ["X11"; "X3"], [2], "");
  ("MCOL", 1438, ["X8"; "X2"], [6], "");
  ("MCOL", 1536, ["X10"; "X3"], [3], "");
  ("MCOL", 1544, ["X10"; "X2"], [7], "");
  ("NCOL", 1545, ["Q12"], [0], "");
  ("NCOL", 1545, ["Q13"], [8], "");
  ("NCOL", 1545, ["Q14"], [2], "");
  ("NCOL", 1545, ["Q15"], [10], "");
  ("NCOL", 1545, ["Q16"], [4], "");
  ("NCOL", 1545, ["Q17"], [12], "");
  ("NCOL", 1545, ["Q19"], [6], "");
  ("NCOL", 1545, ["Q18"], [14], "");
  ("MFIN", 1560, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1563, [], [0; 0], "XN");
  ("MBEG", 1565, [], [0; 1; 448; 0; 384; 0; 64], "ZN=S2*D");
  ("MCOL", 1675, ["X6"; "X3"], [0], "");
  ("MCOL", 1678, ["X4"; "X2"], [4], "");
  ("NCOL", 1771, ["Q0"], [1], "");
  ("NCOL", 1771, ["Q1"], [9], "");
  ("NCOL", 1771, ["Q2"], [3], "");
  ("NCOL", 1771, ["Q3"], [11], "");
  ("NCOL", 1771, ["Q4"], [5], "");
  ("NCOL", 1771, ["Q5"], [13], "");
  ("NCOL", 1771, ["Q7"], [7], "");
  ("NCOL", 1771, ["Q6"], [15], "");
  ("MCOL", 1780, ["X9"; "X3"], [1], "");
  ("NCR", 1782, ["Q9"], [0], "");
  ("MCOL", 1786, ["X7"; "X2"], [5], "");
  ("NCR", 1787, ["Q10"], [8], "");
  ("NCR", 1793, ["Q0"], [1], "");
  ("NCR", 1798, ["Q1"], [9], "");
  ("NCR", 1804, ["Q11"], [2], "");
  ("NCR", 1809, ["Q12"], [10], "");
  ("NCR", 1814, ["Q2"], [3], "");
  ("NCR", 1820, ["Q3"], [11], "");
  ("NCR", 1825, ["Q13"], [4], "");
  ("NCR", 1831, ["Q14"], [12], "");
  ("NCR", 1836, ["Q4"], [5], "");
  ("NCR", 1841, ["Q5"], [13], "");
  ("NCR", 1847, ["Q15"], [6], "");
  ("NCR", 1852, ["Q16"], [14], "");
  ("NCR", 1863, ["Q7"], [7], "");
  ("NCR", 1866, ["Q6"], [15], "");
  ("NCR", 1871, ["Q9"], [0], "");
  ("NCR", 1876, ["Q8"], [8], "");
  ("NEND", 1876, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8";
                  "Q1"; "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [5], "");
  ("MCOL", 1888, ["X11"; "X3"], [2], "");
  ("MCOL", 1894, ["X8"; "X2"], [6], "");
  ("NS", 1912, ["SP"], [192; 208], "");
  ("NS", 1914, ["SP"], [224; 240], "");
  ("NOUT", 1914, [], [5; 0; 1; 192], "T");
  ("NS", 1928, ["X0"], [128; 144], "");
  ("NS", 1930, ["X0"], [160; 176], "");
  ("NOUT", 1930, [], [5; 1; 0; 128], "XM");
  ("MCOL", 1970, ["X10"; "X3"], [3], "");
  ("MCOL", 1975, ["X10"; "X2"], [7], "");
  ("MFIN", 1985, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1987, [], [0; 64], "ZN");
  ("MBEG", 1988, [], [0; 0; 256; 1; 192; 0; 192], "ZM=X1*T");
  ("MCOL", 2057, ["X6"; "X3"], [0], "");
  ("MCOL", 2059, ["X4"; "X2"], [4], "");
  ("MCOL", 2123, ["X9"; "X3"], [1], "");
  ("MCOL", 2127, ["X7"; "X2"], [5], "");
  ("MCOL", 2191, ["X11"; "X3"], [2], "");
  ("MCOL", 2195, ["X8"; "X2"], [6], "");
  ("MCOL", 2257, ["X10"; "X3"], [3], "");
  ("MCOL", 2262, ["X10"; "X2"], [7], "");
  ("MFIN", 2272, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 2274, [], [0; 192], "ZM")
];;

let local_fin1_hints = [
  ("MBEG", 24, [], [0; 0; 0; 1; 128; 1; 192], "XZ=XN*I56");
  ("MCOL", 93, ["X6"; "X3"], [0], "");
  ("MCOL", 95, ["X4"; "X2"], [4], "");
  ("MCOL", 159, ["X9"; "X3"], [1], "");
  ("MCOL", 163, ["X7"; "X2"], [5], "");
  ("MCOL", 227, ["X11"; "X3"], [2], "");
  ("MCOL", 231, ["X8"; "X2"], [6], "");
  ("MCOL", 293, ["X10"; "X3"], [3], "");
  ("MCOL", 298, ["X10"; "X2"], [7], "");
  ("MFIN", 308, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 310, [], [1; 192], "XZ")
];;

(* ------------------------------------------------------------------------- *)
(* The doubling subroutine (pc + 0x2c0c, called by bl).                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_DOUBLE_CORRECT = time prove
 (`!st stackpointer xn zn pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,512) /\
     nonoverlapping (word pc,0x4ce0) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2c0c) /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = xn /\
               bignum_from_memory (word_add st (word 64),8) s = zn /\
               r56_bounded 72058693549555711 xn /\
               r56_bounded 72058693549555711 zn)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                (&(r56_value xn) pow 2 - &(r56_value zn) pow 2) pow 2)
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&4 * (&(r56_value xn) * &(r56_value zn))) *
                (&(r56_value xn) pow 2 +
                 (&156326 * (&(r56_value xn) * &(r56_value zn)) +
                  &(r56_value zn) pow 2))) (mod &p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                      X14; X15; X16; X17; X21; X22; X23; X24; X25; X26; X27;
                      X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,128);
                      memory :> bytes(word_add st (word 320),192)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `xn:num`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `zn:num`)) THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe :=
   [("XN", map (fun i -> mk_var("x_" ^ string_of_int i, `:int64`)) (0--7));
                       ("ZN", map (fun i ->
                                   mk_var("z_" ^ string_of_int i, `:int64`))
                                     (0--7))];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
              n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC CURVE448_X448_ALT_EXEC 0 local_double_hints THEN
  N28_STEPS_TAC CURVE448_X448_ALT_EXEC [1152] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main loop body (pc + 0x114 ... pc + 0x249c): one ladder step for      *)
(* bit i, with b the previous bit, in the "flipped" form.                    *)
(* ------------------------------------------------------------------------- *)

let BITVAL_WORD_EQ = MESON[VAL_WORD_BITVAL; VAL_EQ; EQ_BITVAL]
  `word(bitval b) = (word(bitval c):int64) <=> (b <=> c)`;;

let r56_atoms s = map (fun i -> mk_var(s ^ string_of_int i, `:int64`)) (0--7);;

let LOCAL_BODY_SCALAR_TAC =
  SUBGOAL_THEN
   `read(memory :> bytes64(word_add stackpointer
      (word(1344 + 8 * val(word_ushr (word i:int64) 6))))) s0 =
    word(n DIV 2 EXP (64 * i DIV 64) MOD 2 EXP (64 * 1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `n:num`)) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_DIV; BIGNUM_FROM_MEMORY_MOD] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 448 ==> MIN (7 - i DIV 64) 1 = 1`] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_SING; WORD_VAL] THEN
    VAL_INT64_TAC `i:num` THEN ASM_REWRITE_TAC[VAL_WORD_USHR] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];
    ALL_TAC];;

let LOCAL_BODY_DIGITIZE_TAC =
  BIGNUM_LDIGITIZE_TAC "xn_"
   `bignum_from_memory (word_add stackpointer (word 512),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "zn_"
   `bignum_from_memory (word_add stackpointer (word 576),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "xm_"
   `bignum_from_memory (word_add stackpointer (word 640),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "zm_"
   `bignum_from_memory (word_add stackpointer (word 704),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "x1_"
   `bignum_from_memory (word_add stackpointer (word 768),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`xn:num`; `zn:num`; `xm:num`; `zm:num`; `x1:num`] THEN
  R56_EXPAND_BOUNDS_TAC;;

let LOCAL_BODY_BIT_TAC =
  SUBGOAL_THEN
   `word_and (word_jushr (word ((n DIV 2 EXP (64 * i DIV 64)) MOD 2 EXP 64))
                         (word i)) (word 1):int64 =
    word(bitval(ODD(n DIV 2 EXP i)))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[word_jushr; DIMINDEX_64; WORD_AND_1_BITVAL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[BIT_LSB; VAL_WORD_USHR] THEN
    VAL_INT64_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
    REWRITE_TAC[DIV_MOD; DIV_DIV; GSYM EXP_ADD] THEN
    REWRITE_TAC[ARITH_RULE `64 * i DIV 64 + i MOD 64 = i`] THEN
    REWRITE_TAC[ARITH_RULE `64 * i DIV 64 + 64 = i + (64 - i MOD 64)`] THEN
    REWRITE_TAC[EXP_ADD; GSYM DIV_MOD; ODD_MOD_POW2] THEN
    MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN ARITH_TAC;
    ALL_TAC];;

let LOCAL_BODY_CORRECT = time prove
 (`!stackpointer n i b xn zn xm zm x1 pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,1400) /\
     i < 448
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word (pc + 0x114) /\
               read SP s = stackpointer /\
               read X0 s = word_add stackpointer (word 512) /\
               read X1 s = word_add stackpointer (word 1344) /\
               read X19 s = word i /\
               read X20 s = word(bitval b) /\
               bignum_from_memory (word_add stackpointer (word 1344),7) s = n
                 /\
               bignum_from_memory (word_add stackpointer (word 512),8) s = xn
                 /\
               bignum_from_memory (word_add stackpointer (word 576),8) s = zn
                 /\
               bignum_from_memory (word_add stackpointer (word 640),8) s = xm
                 /\
               bignum_from_memory (word_add stackpointer (word 704),8) s = zm
                 /\
               bignum_from_memory (word_add stackpointer (word 768),8) s = x1
                 /\
               r56_bounded 72058693549555711 xn /\
               r56_bounded 72058693549555711 zn /\
               r56_bounded 72058693549555711 xm /\
               r56_bounded 72058693549555711 zm /\
               r56_bounded 72058693549555711 x1)
          (\s. read PC s = word (pc + 0x249c) /\
               read X20 s = word(bitval(ODD(n DIV 2 EXP i))) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add stackpointer (word 512),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add stackpointer (word 576),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add stackpointer (word 640),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add stackpointer (word 704),8) s) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 512),8) s)):int ==
                (if ODD(n DIV 2 EXP i) <=> b
                 then (&(r56_value xn) pow 2 - &(r56_value zn) pow 2) pow 2
                 else (&(r56_value xm) pow 2 - &(r56_value zm) pow 2) pow 2))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 576),8) s)):int ==
                (if ODD(n DIV 2 EXP i) <=> b
                 then (&4 * (&(r56_value xn) * &(r56_value zn))) *
                      (&(r56_value xn) pow 2 +
                       (&156326 * (&(r56_value xn) * &(r56_value zn)) +
                        &(r56_value zn) pow 2))
                 else (&4 * (&(r56_value xm) * &(r56_value zm))) *
                      (&(r56_value xm) pow 2 +
                       (&156326 * (&(r56_value xm) * &(r56_value zm)) +
                        &(r56_value zm) pow 2))))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 640),8) s)):int ==
                &4 * (&(r56_value xm) * &(r56_value xn) -
                      &(r56_value zm) * &(r56_value zn)) pow 2)
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 704),8) s)):int ==
                &(r56_value x1) *
                (&4 * (&(r56_value xm) * &(r56_value zn) -
                       &(r56_value zm) * &(r56_value xn)) pow 2))
               (mod &p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                      X14; X15; X16; X17; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29; X30] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(stackpointer,512);
             memory :> bytes(word_add stackpointer (word 512),256);
             memory :> bytes(word_add stackpointer (word 832),192);
             memory :> bytes(word_add stackpointer (word 1024),320)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN LOCAL_BODY_SCALAR_TAC THEN
  LOCAL_BODY_DIGITIZE_TAC THEN
  (fun g -> r56_fe := [("XN", r56_atoms "xn_"); ("ZN", r56_atoms "zn_");
                       ("XM", r56_atoms "xm_"); ("ZM", r56_atoms "zm_");
                       ("X1", r56_atoms "x1_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
              n28_reset();
            ALL_TAC g) THEN
  N28_STEPS_TAC CURVE448_X448_ALT_EXEC (1--6) THEN LOCAL_BODY_BIT_TAC THEN
  N28_STEPS_TAC CURVE448_X448_ALT_EXEC [7] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0; BITVAL_WORD_EQ;
                              VAL_WORD_BITVAL]) THEN
  R56N_HINTS_TAC CURVE448_X448_ALT_EXEC 7
    (filter (fun (_,p,_,_,_) -> 7 < p) local_body_hints) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The code after the ladder: the conversion of zn to 7 words (weakly        *)
(* reduced, for the inverse), the multiplication by 1 / zn (from7 of the     *)
(* inverse, then a radix-2^56 multiplication) and the final full             *)
(* reduction to res.                                                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TOZINV_CORRECT = time prove
 (`!stackpointer zn pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (word_add stackpointer (word 1408),56)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2554) /\
               read SP s = stackpointer /\
               read X0 s = word_add stackpointer (word 512) /\
               bignum_from_memory (word_add stackpointer (word 576),8) s = zn)
          (\s. read PC s = word(pc + 0x2604) /\
               (bignum_from_memory (word_add stackpointer (word 1408),7) s ==
                r56_value zn) (mod p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 1408),56)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  TO7_WEAK_TAC CURVE448_X448_ALT_EXEC
    `bignum_from_memory (word_add stackpointer (word 576),8) s0` `zn:num` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (40--44) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `r56_value zn`)) THEN
  REWRITE_TAC[CONG] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MOD_MULT_ADD]);;

(* the final multiplication: from7 of the 7-word 1 / zn at sp + 1408 into
   the I56 slot sp + 128 (abbreviated as atoms i_0..i_7), then XZ = XN * I56
   at sp + 192 by the hints (production step = kernel step + 1) *)
let local_fin1_hints_p =
  map (fun (k,p,r,i,t) -> (k,p+1,r,i,t)) local_fin1_hints;;

let LOCAL_FIN1_CORRECT = time prove
 (`!stackpointer xn zi pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,256)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2610) /\
               read SP s = stackpointer /\
               bignum_from_memory (word_add stackpointer (word 512),8) s = xn
                 /\
               r56_bounded 72058693549555711 xn /\
               bignum_from_memory (word_add stackpointer (word 1408),7) s = zi)
          (\s. read PC s = word(pc + 0x2aec) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 192),8) s)):int ==
                &(r56_value xn) * &zi) (mod &p_448))
          (MAYCHANGE [PC; X0; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256)])`,
  let ws = map (fun i -> mk_var("w_" ^ string_of_int i, `:int64`)) (0--6) in
  let ls = map (subst (zip ws r56_f7_vars)) r56_f7_limbs in
  let is = r56_atoms "i_" in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "xn_"
   `bignum_from_memory (word_add stackpointer (word 512),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1408),7) s0` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = v))) [`xn:num`;
          `zi:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("XN", r56_atoms "xn_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
              n28_reset();
            ALL_TAC g) THEN
  N28_STEPS_TAC CURVE448_X448_ALT_EXEC (1--24) THEN
  MP_TAC(SPECL ws R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l))) (zip is ls) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `val(x:int64) < 2 EXP 56`) (concl th)
    then MATCH_MP (ARITH_RULE `x < 2 EXP 56 ==> x <= 72057594037927935`) th
    else th) THEN
  (fun g -> r56_fe := [("XN", r56_atoms "xn_"); ("I56", is)]; ALL_TAC g) THEN
  R56N_HINTS_TAC CURVE448_X448_ALT_EXEC 24
    (filter (fun (_,p,_,_,_) -> 24 < p) local_fin1_hints_p) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN R56_FINISH_TAC);;

(* the final full reduction of XZ to 7 words < p_448, stored to res *)
let LOCAL_TO7FULL_CORRECT = time prove
 (`!stackpointer xz res pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (res,56)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2aec) /\
               read SP s = stackpointer /\
               read (memory :> bytes64(word_add stackpointer (word 1400))) s =
                 res /\
               bignum_from_memory (word_add stackpointer (word 192),8) s = xz)
          (\s. read PC s = word(pc + 0x2bdc) /\
               bignum_from_memory (res,7) s = r56_value xz MOD p_448)
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                      X14; X15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,56)])`,
  let w = `bignum_of_wordlist [sum_s36; sum_s37; sum_s38; sum_s39; sum_s32;
                               sum_s33; sum_s34]`
  and u = `bignum_of_wordlist [sum_s42; sum_s43; sum_s44; sum_s45; sum_s46;
                               sum_s47; sum_s48]` in
  let idt = vsubst [w, `w:num`; u, `u:num`]
    `&u:real = &2 pow 448 * &(bitval carry_s48) + &w - &p_448` in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  TO7_WEAK_TAC CURVE448_X448_ALT_EXEC
    `bignum_from_memory (word_add stackpointer (word 192),8) s0` `xz:num` THEN
  ARM_ACCSTEPS_TAC CURVE448_X448_ALT_EXEC (42--48) (40--48) THEN
  SUBGOAL_THEN idt ASSUME_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    (vsubst [w, `w:num`] `carry_s48 <=> w < p_448`) SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = idt)) THEN
    REWRITE_TAC[REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    ACCEPT_TAC(BOUND_WORDLIST_RULE
               `[sum_s42; sum_s43; sum_s44; sum_s45; sum_s46; sum_s47;
                 sum_s48]:int64 list`);
    ALL_TAC] THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (49--60) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `r56_value xz`)) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [w; `p_448`] MOD_CASES) THEN ANTS_TAC THENL
   [MP_TAC(BOUND_WORDLIST_RULE
           `[sum_s36; sum_s37; sum_s38; sum_s39; sum_s32; sum_s33;
             sum_s34]:int64 list`) THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC (vsubst [w, `w:num`] `w < p_448`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = mk_comb(`(&):num->real`, u))) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof: the code between the prologue and the      *)
(* epilogue, composed from the local lemmas and the ladder mathematics.      *)
(* ------------------------------------------------------------------------- *)

(* the loop invariant: the ladder state at bit i of the mangled scalar nn *)
let x448_inv = `\i s.
   read SP s = word_add stackpointer (word 304) /\
   read X0 s = word_add stackpointer (word 816) /\
   read X1 s = word_add stackpointer (word 1648) /\
   read X19 s = word_sub (word i) (word 1) /\
   read X20 s = word(bitval(ODD(nn DIV 2 EXP i))) /\
   read (memory :> bytes64(word_add stackpointer (word 1704))) s = res /\
   bignum_from_memory (word_add stackpointer (word 1648),7) s = n /\
   r56_value(bignum_from_memory (word_add stackpointer (word 1072),8) s) = X /\
   r56_bounded 72058693549555711
     (bignum_from_memory (word_add stackpointer (word 1072),8) s) /\
   r56_bounded 72058693549555711
     (bignum_from_memory (word_add stackpointer (word 816),8) s) /\
   r56_bounded 72058693549555711
     (bignum_from_memory (word_add stackpointer (word 880),8) s) /\
   r56_bounded 72058693549555711
     (bignum_from_memory (word_add stackpointer (word 944),8) s) /\
   r56_bounded 72058693549555711
     (bignum_from_memory (word_add stackpointer (word 1008),8) s) /\
   (&(r56_value(bignum_from_memory (word_add stackpointer (word 816),8) s)) ==
    ladder448_x2 X nn i) (mod &p_448) /\
   (&(r56_value(bignum_from_memory (word_add stackpointer (word 880),8) s)) ==
    ladder448_z2 X nn i) (mod &p_448) /\
   (&(r56_value(bignum_from_memory (word_add stackpointer (word 944),8) s)) ==
    ladder448_x3 X nn i) (mod &p_448) /\
   (&(r56_value(bignum_from_memory (word_add stackpointer (word 1008),8) s)) ==
    ladder448_z3 X nn i) (mod &p_448)`;;

let X448_CONG_MOD = prove
 (`!a b c p. (&a:int == &b * &c) (mod &p) ==> a MOD p = (b * c) MOD p`,
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; CONG]);;

(* the decoded input point: words x_0..x_6 -> limbs d_0..d_7 *)
let x448_xs = map (fun i -> mk_var("x_" ^ string_of_int i, `:int64`)) (0--6);;
let x448_ds = map (fun i -> mk_var("d_" ^ string_of_int i, `:int64`)) (0--7);;
let x448_dwl = mk_comb(`bignum_of_wordlist`, mk_list(x448_ds, `:int64`));;
let x448_one = `bignum_of_wordlist
  [word 1:int64; word 0; word 0; word 0; word 0; word 0; word 0; word 0]`;;

(* replace the abbreviation v (= a conditional) by its definition *)
let X448_UNABBREV_COND_TAC v =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    let c = concl th in is_eq c && rhs c = v && is_cond (lhs c)));;

let X448_GHOST_STATE_TAC =
  GHOST_INTRO_TAC `xn:num`
   `bignum_from_memory (word_add stackpointer (word 816),8)` THEN
  GHOST_INTRO_TAC `zn:num`
   `bignum_from_memory (word_add stackpointer (word 880),8)` THEN
  GHOST_INTRO_TAC `xm:num`
   `bignum_from_memory (word_add stackpointer (word 944),8)` THEN
  GHOST_INTRO_TAC `zm:num`
   `bignum_from_memory (word_add stackpointer (word 1008),8)` THEN
  GHOST_INTRO_TAC `x1:num`
   `bignum_from_memory (word_add stackpointer (word 1072),8)`;;

let X448_DOUBLE_TAC n xin zin =
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0,curve448_x448_alt_mc,
    LOCAL_DOUBLE_CORRECT)
   [`read X0 s`; `read SP s`; xin; zin; `pc:num`; `read X30 s`] n;;

let X448_NN_TAC =
  SUBGOAL_THEN `nn DIV 2 EXP 447 = 1 /\ nn < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN CONJ_TAC THENL
     [SIMP_TAC[DIV_ADD; DIVIDES_REFL] THEN
      SIMP_TAC[DIV_LT; ARITH_RULE `x:num < n ==> x - k < n`;
               MOD_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV;
      MP_TAC(SPECL [`n:num`; `2 EXP 447`] MOD_LT_EQ) THEN
      REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Pre-loop: copy the scalar, decode the point, XM = X, ZM = 1, and the      *)
(* first doubling (the top bit of nn is set).                                *)
(* ------------------------------------------------------------------------- *)

let X448_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `bignum_from_memory (scalar,7) s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (point,7) s0` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (1--55) THEN
  MP_TAC(SPECL x448_xs R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l)))
   (zip x448_ds (map (subst (zip x448_xs r56_f7_vars)) r56_f7_limbs)) THEN
  SUBGOAL_THEN (vsubst [x448_dwl, `d:num`] `r56_value d = X`) ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `X:num`)) THEN
    FIRST_X_ASSUM(ACCEPT_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = mk_comb(`r56_value`, x448_dwl)));
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [x448_dwl, `d:num`]
                 `r56_bounded 72058693549555711 d`) ASSUME_TAC THENL
   [REWRITE_TAC[r56_bounded] THEN
    CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 56 ==> x <= 72058693549555711`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [x448_one, `d:num`]
     `r56_bounded 72058693549555711 d
      /\ r56_value d = 1`) STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[r56_bounded; r56_value] THEN
    CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
    REWRITE_TAC[VAL_WORD_0; VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj
   [vsubst [x448_dwl, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 816),8) s55 = d`;
    vsubst [x448_dwl, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 944),8) s55 = d`;
    vsubst [x448_dwl, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 1072),8) s55 = d`;
    vsubst [x448_one, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 880),8) s55 = d`;
    vsubst [x448_one, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 1008),8) s55 = d`;
    `bignum_from_memory (word_add stackpointer (word 1648),7) s55 = n`])
  STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X448_DOUBLE_TAC 56 x448_dwl x448_one THENL
   [REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xn2 = read (memory :> bytes
    (word_add stackpointer (word 816),8 * 8)) s56` THEN
  ABBREV_TAC `zn2 = read (memory :> bytes
    (word_add stackpointer (word 880),8 * 8)) s56` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (57--59) THEN
  ENSURES_FINAL_STATE_TAC THEN
  X448_NN_TAC THEN
  SUBGOAL_THEN
   `bignum_from_memory (word_add stackpointer (word 816),8) s59 = xn2 /\
    bignum_from_memory (word_add stackpointer (word 880),8) s59 = zn2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_conj
   [vsubst [x448_dwl, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 944),8) s59 = d`;
    vsubst [x448_dwl, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 1072),8) s59 = d`;
    vsubst [x448_one, `d:num`]
     `bignum_from_memory (word_add stackpointer (word 1008),8) s59 = d`;
    `bignum_from_memory (word_add stackpointer (word 1648),7) s59 = n`])
  STRIP_ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_ODD; BITVAL_CLAUSES] THEN
  MP_TAC(SPECL [`X:num`; `nn:num`; `X:num`; `1`; `r56_value xn2`;
                `r56_value zn2`] LADDER448_INIT) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

(* ------------------------------------------------------------------------- *)
(* One ladder step: the body lemma, then the loop counter decrement.         *)
(* ------------------------------------------------------------------------- *)

let X448_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X448_GHOST_STATE_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `i < 448` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0,curve448_x448_alt_mc,
    LOCAL_BODY_CORRECT)
   [`word_add stackpointer (word 304):int64`; `n:num`; `i:num`;
    `ODD(nn DIV 2 EXP (i + 1))`;
    `xn:num`; `zn:num`; `xm:num`; `zm:num`; `x1:num`; `pc:num`] 1 THEN
  SUBGOAL_THEN `ODD(n DIV 2 EXP i) <=> ODD(nn DIV 2 EXP i)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "nn" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NN_BIT448 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xn' = read (memory :> bytes
    (word_add stackpointer (word 816),8 * 8)) s1` THEN
  ABBREV_TAC `zn' = read (memory :> bytes
    (word_add stackpointer (word 880),8 * 8)) s1` THEN
  ABBREV_TAC `xm' = read (memory :> bytes
    (word_add stackpointer (word 944),8 * 8)) s1` THEN
  ABBREV_TAC `zm' = read (memory :> bytes
    (word_add stackpointer (word 1008),8 * 8)) s1` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X:num`; `nn:num`; `i:num`; `r56_value xn`; `r56_value zn`;
                `r56_value xm`; `r56_value zm`; `X:num`;
                `r56_value xn'`; `r56_value zn'`; `r56_value xm'`;
                `r56_value zm'`] LADDER448_BODY_STEP) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);;

(* ------------------------------------------------------------------------- *)
(* The back edge: the loop branch is taken for i > 2.                        *)
(* ------------------------------------------------------------------------- *)

let X448_BACKEDGE_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X448_GHOST_STATE_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (1--2) THEN
  SUBGOAL_THEN `2 <= val (word_sub (word i) (word 1):int64)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [VAL_INT64_TAC `i:num` THEN
    ASM_REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1; DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Post-loop: the final mux (bit 2), two doublings (bits 1 and 0 are 0),     *)
(* conversion of Z to 7 words, modular inverse, X * Z^-1, full reduction.    *)
(* ------------------------------------------------------------------------- *)

let X448_FINAL_TAC =
  X448_GHOST_STATE_TAC THEN
  REWRITE_TAC[WORD_RULE `word_sub (word 2) (word 1):int64 = word 1`] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "xn_"
   `bignum_from_memory (word_add stackpointer (word 816),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "zn_"
   `bignum_from_memory (word_add stackpointer (word 880),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "xm_"
   `bignum_from_memory (word_add stackpointer (word 944),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "zm_"
   `bignum_from_memory (word_add stackpointer (word 1008),8) s0` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; VAL_WORD_BITVAL; BITVAL_EQ_0]) THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (4--43) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 816),8 * 8)) s43 =
    (if ODD(nn DIV 4) then xm else xn) /\
    read (memory :> bytes (word_add stackpointer (word 880),8 * 8)) s43 =
    (if ODD(nn DIV 4) then zm else zn) /\
    r56_bounded 72058693549555711 (if ODD(nn DIV 4) then xm else xn) /\
    r56_bounded 72058693549555711 (if ODD(nn DIV 4) then zm else zn)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `xs = if ODD(nn DIV 4) then xm else xn:num` THEN
  ABBREV_TAC `zs = if ODD(nn DIV 4) then zm else zn:num` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC [44] THEN
  X448_DOUBLE_TAC 45 `xs:num` `zs:num` THEN
  ABBREV_TAC `xn1 = read (memory :> bytes
    (word_add stackpointer (word 816),8 * 8)) s45` THEN
  ABBREV_TAC `zn1 = read (memory :> bytes
    (word_add stackpointer (word 880),8 * 8)) s45` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC [46] THEN
  X448_DOUBLE_TAC 47 `xn1:num` `zn1:num` THEN
  ABBREV_TAC `xn0 = read (memory :> bytes
    (word_add stackpointer (word 816),8 * 8)) s47` THEN
  ABBREV_TAC `zn0 = read (memory :> bytes
    (word_add stackpointer (word 880),8 * 8)) s47` THEN
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0,curve448_x448_alt_mc,
    LOCAL_TOZINV_CORRECT)
   [`word_add stackpointer (word 304):int64`; `zn0:num`; `pc:num`] 48 THEN
  ABBREV_TAC `zw = read (memory :> bytes
    (word_add stackpointer (word 1712),8 * 7)) s48` THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (49--51) THEN
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0x3e0c,bignum_inv_p448_mc,
    BIGNUM_INV_P448_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `zw:num`; `pc + 0x3e0c`; `read SP s`;
    `read X30 s`] 52 THEN
  ABBREV_TAC `zi = if p_448 divides zw then 0 else inverse_mod p_448 zw` THEN
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0,curve448_x448_alt_mc,
    LOCAL_FIN1_CORRECT)
   [`word_add stackpointer (word 304):int64`; `xn0:num`; `zi:num`;
    `pc:num`] 53 THEN
  ABBREV_TAC `xz = read (memory :> bytes
    (word_add stackpointer (word 496),8 * 8)) s53` THEN
  ARM_SUBROUTINE_SIM_TAC
   (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,0,curve448_x448_alt_mc,
    LOCAL_TO7FULL_CORRECT)
   [`word_add stackpointer (word 304):int64`; `xz:num`; `res:int64`;
    `pc:num`] 54 THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(&(r56_value xs):int) =
    (if ODD(nn DIV 2 EXP 2) then &(r56_value xm) else &(r56_value xn)) /\
    (&(r56_value zs):int) =
    (if ODD(nn DIV 2 EXP 2) then &(r56_value zm) else &(r56_value zn))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [X448_UNABBREV_COND_TAC `xs:num` THEN X448_UNABBREV_COND_TAC `zs:num` THEN
    CONV_TAC NUM_REDUCE_CONV THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X448_NN_TAC THEN
  SUBGOAL_THEN `4 divides nn` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[DIVIDES_MOD] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 447 = 4 * 2 EXP 445`; MOD_MULT_MOD] THEN
    REWRITE_TAC[ADD_SUB; GSYM LEFT_ADD_DISTRIB; MOD_MULT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`X:num`; `nn:num`; `r56_value xn`; `r56_value zn`;
                `r56_value xm`; `r56_value zm`;
                `r56_value xn1`; `r56_value zn1`] LADDER448_FINAL1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X:num`; `nn:num`; `r56_value xn1`; `r56_value zn1`;
                `r56_value xn0`; `r56_value zn0`] LADDER448_FINAL0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&zw:int == ladder448_z2 X nn 0) (mod &p_448)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `&(r56_value zn0):int` THEN
    ASM_REWRITE_TAC[GSYM num_congruent];
    ALL_TAC] THEN
  SUBGOAL_THEN `EVEN nn` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_2] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC `4` THEN ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP X448_CONG_MOD o check (can (term_match []
    `(&(r56_value xz):int == x) (mod &p_448)`) o concl)) THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS `deproject448(r56_value xn0, zw)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DEPROJECT448_LADDER_EVEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[deproject448] THEN ASM_REWRITE_TAC[]];;

let CURVE448_X448_ALT_CORRECT = time prove
 (`!res scalar n point X pc stackpointer.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (stackpointer,1776))
        [(word pc,0x4ce0); (res,56); (scalar,56); (point,56)] /\
    nonoverlapping (res,56) (word pc,0x4ce0)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
              read PC s = word(pc + 0x2c) /\
              read SP s = word_add stackpointer (word 304) /\
              C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read PC s = word (pc + 0x2bdc) /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23;
                     X24; X25; X26; X27; X28; X29; X30] ,,
          MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                     Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                     Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,56);
                     memory :> bytes(stackpointer,1776)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `point:int64`; `X:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  BIGNUM_TERMRANGE_TAC `7` `X:num` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(RAND_CONV NUM_MULT_CONV))) THEN
  ABBREV_TAC `nn = 2 EXP 447 + n MOD 2 EXP 447 - n MOD 4` THEN
  REWRITE_TAC[rfcx448] THEN ASM_SIMP_TAC[MOD_LT] THEN
  ENSURES_WHILE_ADOWN_TAC `447` `2` `pc + 0x114` `pc + 0x24a0` x448_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; X448_INIT_TAC; X448_BODY_TAC; X448_BACKEDGE_TAC;
    X448_FINAL_TAC]);;

let CURVE448_X448_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n point X pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (word_sub stackpointer (word 1936),1936))
        [(word pc,0x4ce0); (res,56); (scalar,56); (point,56)] /\
    nonoverlapping (res,56) (word pc,0x4ce0)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [res; scalar; point] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_from_memory (point,7) s = X)
         (\s. read PC s = returnaddress /\
              bignum_from_memory (res,7) s = rfcx448(n,X))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
            [memory :> bytes(res,56);
             memory :> bytes(word_sub stackpointer (word 1936),1936)])`,
  ARM_ADD_RETURN_STACK_TAC CURVE448_X448_ALT_EXEC
    CURVE448_X448_ALT_CORRECT
    `[D8; D9; D10; D11; D12; D13; D14; D15;
      X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1936);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Safety of the local pieces that are simulated as units: the doubling      *)
(* subroutine (called by bl), the inline ladder step and the inline final    *)
(* multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_DOUBLE_SAFE = time prove
 (`exists f_events.
     forall e st stackpointer pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,512) /\
     nonoverlapping (word pc,0x4ce0) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2c0c) /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st pc stackpointer returnaddress /\
                  memaccess_inbounds e2 [st,512; stackpointer,512]
                                        [st,512; stackpointer,512]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                      X14; X15; X16; X17; X21; X22; X23; X24; X25; X26; X27;
                      X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,128);
                      memory :> bytes(word_add st (word 320),192)])`,
  PROVE_SAFETY_SPEC_TAC CURVE448_X448_ALT_EXEC);;

(* the scalar word load address involves val(word_ushr (word i) 6): expose  *)
(* it to the arithmetic of the in-bounds checks while proving this lemma    *)
let X448_SCALAR_ADDR_TAC =
  TRY(SUBGOAL_THEN
      `val (word_ushr (word i:int64) 6) = i DIV 64 /\ i DIV 64 <= 6`
        (fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
         ASSUME_TAC (CONJUNCT2 th)) THENL
       [REWRITE_TAC[VAL_WORD_USHR] THEN VAL_INT64_TAC `i:num` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

memaccess_inbounds_normalize_tac := X448_SCALAR_ADDR_TAC;;

let LOCAL_BODY_SAFE = time prove
 (`exists f_events.
     forall e i stackpointer pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,1400) /\
     i < 448
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word (pc + 0x114) /\
               read SP s = stackpointer /\
               read X0 s = word_add stackpointer (word 512) /\
               read X1 s = word_add stackpointer (word 1344) /\
               read X19 s = word i /\
               read events s = e)
          (\s. read PC s = word (pc + 0x249c) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events i pc stackpointer /\
                  memaccess_inbounds e2 [stackpointer,1400]
                                        [stackpointer,1400]))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                      X14; X15; X16; X17; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29; X30] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(stackpointer,768);
             memory :> bytes(word_add stackpointer (word 832),192);
             memory :> bytes(word_add stackpointer (word 1024),320)])`,
  PROVE_SAFETY_SPEC_TAC CURVE448_X448_ALT_EXEC);;

memaccess_inbounds_normalize_tac := ALL_TAC;;

let LOCAL_FIN1_SAFE = time prove
 (`exists f_events.
     forall e stackpointer pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,0x4ce0) (stackpointer,1464)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
               read PC s = word(pc + 0x2610) /\
               read SP s = stackpointer /\
               read events s = e)
          (\s. read PC s = word(pc + 0x2aec) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events pc stackpointer /\
                  memaccess_inbounds e2 [stackpointer,1464]
                                        [stackpointer,1464]))
          (MAYCHANGE [PC; X0; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256)])`,
  PROVE_SAFETY_SPEC_TAC CURVE448_X448_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The main safety proof: the callee safety theorems, assumed with           *)
(* ASSUME_CALLEE_SAFETY_TAILED_TAC, and the events of the ladder loop.       *)
(* ------------------------------------------------------------------------- *)

(* simulate a call of the subroutine submc at offset off with the safety    *)
(* theorem assumed under the given name; insts are the instantiations of    *)
(* its universally quantified variables after the event list                *)
let X448_SAFETY_TAC off submc insts (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (curve448_x448_alt_mc,CURVE448_X448_ALT_EXEC,off,submc,safety_th)
        (`e:(uarch_event)list` :: insts) n THENL
     [EXISTS_E2_TAC(ref
        [`scalar:int64`;`point:int64`;`res:int64`;`pc:num`;
         `stackpointer:int64`;
         `i:num`;
         `f_ev_loop:int64->int64->int64->num->int64->num->(uarch_event)list`;
         `f_ev_prol:int64->int64->int64->num->int64->(uarch_event)list`]);
      LABEL_TAC assump_name safety_th]);;

let LOCAL_DOUBLE_SAFETY_TAC = X448_SAFETY_TAC 0 curve448_x448_alt_mc
  [`read X0 s`; `read SP s`; `pc:num`; `read X30 s`] "H_DOUBLE";;
let LOCAL_BODY_SAFETY_TAC = X448_SAFETY_TAC 0 curve448_x448_alt_mc
  [`446 - i`; `word_add stackpointer (word 304):int64`; `pc:num`] "H_BODY";;
let LOCAL_FIN1_SAFETY_TAC = X448_SAFETY_TAC 0 curve448_x448_alt_mc
  [`word_add stackpointer (word 304):int64`; `pc:num`] "H_FIN1";;
let LOCAL_INV_SAFETY_TAC = X448_SAFETY_TAC 0x3e0c bignum_inv_p448_mc
  [`read X0 s`; `read X1 s`; `pc + 0x3e0c`; `read SP s`; `read X30 s`]
  "H_INV";;

let X448_SAFE_SETUP_TAC =
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_DOUBLE_SAFE "H_DOUBLE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_BODY_SAFE "H_BODY" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_FIN1_SAFE "H_FIN1" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC BIGNUM_INV_P448_SUBROUTINE_SAFE "H_INV" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (point:int64) (res:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_epil scalar point res pc stackpointer)
        (APPEND
          (ENUMERATEL 445 (f_ev_loop scalar point res pc stackpointer))
            (f_ev_prol scalar point res pc stackpointer))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `445` `pc + 0x114` `pc + 0x24a8`
   `\i s.
      read SP s = word_add stackpointer (word 304) /\
      read X0 s = word_add stackpointer (word 816) /\
      read X1 s = word_add stackpointer (word 1648) /\
      read X19 s = word (446 - i) /\
      read (memory :> bytes64(word_add stackpointer (word 1704))) s = res` THEN
  REPEAT CONJ_TAC;;

let X448_SAFE_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (1--55) THEN
  LOCAL_DOUBLE_SAFETY_TAC 56 THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (57--59) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[SUB_0]; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let X448_WSUB1 =
  WORD_RULE `!j. word_sub (word (j + 1)) (word 1):int64 = word j`;;

let X448_SAFE_BODY_TAC =
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  SUBGOAL_THEN `446 - i < 448` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  LOCAL_BODY_SAFETY_TAC 1 THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (2--4) THEN
  SUBGOAL_THEN `word_sub (word (446 - i)) (word 1):int64 = word(445 - i)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SUBGOAL_THEN `446 - i = (445 - i) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[X448_WSUB1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(445 - i):int64) = 445 - i`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 <= 445 - i <=> i + 1 < 445`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `446 - (i + 1) = 445 - i`]; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let X448_SAFE_FINAL_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (1--42) THEN
  LOCAL_DOUBLE_SAFETY_TAC 43 THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC [44] THEN
  LOCAL_DOUBLE_SAFETY_TAC 45 THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (46--92) THEN
  LOCAL_INV_SAFETY_TAC 93 THEN
  LOCAL_FIN1_SAFETY_TAC 94 THEN
  ARM_STEPS_TAC CURVE448_X448_ALT_EXEC (95--154) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "curve448_x448_alt" subroutine_signatures)
    CURVE448_X448_ALT_CORRECT
    CURVE448_X448_ALT_EXEC;;

let CURVE448_X448_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar point pc stackpointer.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (stackpointer,1776))
              [(word pc,0x4ce0); (res,56); (scalar,56); (point,56)] /\
          nonoverlapping (res,56) (word pc,0x4ce0)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
                    read PC s = word(pc + 0x2c) /\
                    read SP s = word_add stackpointer (word 304) /\
                    C_ARGUMENTS [res; scalar; point] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 0x2bdc) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar point res pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,56; point,56; res,56; stackpointer,1776]
                         [res,56; stackpointer,1776]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26; X27; X28; X29;
                           X30] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10;
                           Q11; Q12; Q13; Q14; Q15; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28;
                           Q29; Q30; Q31] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(res,56);
                           memory :> bytes(stackpointer,1776)])`,
  ASSERT_CONCL_TAC full_spec THEN
  X448_SAFE_SETUP_TAC THENL
   [ARITH_TAC; X448_SAFE_INIT_TAC; X448_SAFE_BODY_TAC; X448_SAFE_FINAL_TAC]);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "curve448_x448_alt" subroutine_signatures)
    CURVE448_X448_ALT_SUBROUTINE_CORRECT
    CURVE448_X448_ALT_EXEC;;

let CURVE448_X448_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar point pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 1936),1936))
              [(word pc,0x4ce0); (res,56); (scalar,56); (point,56)] /\
          nonoverlapping (res,56) (word pc,0x4ce0)
          ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) curve448_x448_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar; point] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar point res pc
                              (word_sub stackpointer (word 1936))
                              returnaddress /\
                         memaccess_inbounds e2
                         [scalar,56; point,56; res,56;
                          word_sub stackpointer (word 1936),1936]
                         [res,56; word_sub stackpointer (word 1936),1936]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(res,56);
                  memory :> bytes(word_sub stackpointer (word 1936),1936)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC CURVE448_X448_ALT_EXEC CURVE448_X448_ALT_SAFE
    `[D8; D9; D10; D11; D12; D13; D14; D15;
      X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1936 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
