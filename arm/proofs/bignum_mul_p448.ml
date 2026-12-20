(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_448, using one level of Karatsuba with a 4+3 word *)
(* split, ADK for the middle product, NEON for most of the schoolbook        *)
(* products, and the same kind of reduction as bignum_mul_p448_alt.          *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/neon_helper.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_mul_p448.o";;
 ****)

let bignum_mul_p448_mc = define_assert_from_elf "bignum_mul_p448_mc" "arm/curve448/bignum_mul_p448.o"
[
  0xa9b853f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &128))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0x3dc00820;       (* arm_LDR Q0 X1 (Immediate_Offset (word 32)) *)
  0xa9411825;       (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  0x3dc00841;       (* arm_LDR Q1 X2 (Immediate_Offset (word 32)) *)
  0xa9422027;       (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&32))) *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xf9401829;       (* arm_LDR X9 X1 (Immediate_Offset (word 48)) *)
  0x4e805843;       (* arm_UZP2 Q3 Q2 Q0 32 *)
  0xa9402c4a;       (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&0))) *)
  0x0ea12804;       (* arm_XTN Q4 Q0 32 *)
  0xa941344c;       (* arm_LDP X12 X13 X2 (Immediate_Offset (iword (&16))) *)
  0x0ea12842;       (* arm_XTN Q2 Q2 32 *)
  0xa9423c4e;       (* arm_LDP X14 X15 X2 (Immediate_Offset (iword (&32))) *)
  0x2ea2c085;       (* arm_UMULL_VEC Q5 Q4 Q2 32 *)
  0xf9401850;       (* arm_LDR X16 X2 (Immediate_Offset (word 48)) *)
  0x2ea3c084;       (* arm_UMULL_VEC Q4 Q4 Q3 32 *)
  0xeb0300e3;       (* arm_SUBS X3 X7 X3 *)
  0x4e805806;       (* arm_UZP2 Q6 Q0 Q0 32 *)
  0xfa040104;       (* arm_SBCS X4 X8 X4 *)
  0x6f00e5e7;       (* arm_MOVI Q7 (word 4294967295) *)
  0xfa050125;       (* arm_SBCS X5 X9 X5 *)
  0x6f6014a4;       (* arm_USRA_VEC Q4 Q5 32 64 128 *)
  0xfa0603e6;       (* arm_NGCS X6 X6 *)
  0x2ea3c0c3;       (* arm_UMULL_VEC Q3 Q6 Q3 32 *)
  0xda9f23e7;       (* arm_CSETM X7 Condition_CC *)
  0x4e271c90;       (* arm_AND_VEC Q16 Q4 Q7 128 *)
  0xca070063;       (* arm_EOR X3 X3 X7 *)
  0x2ea280d0;       (* arm_UMLAL_VEC Q16 Q6 Q2 32 *)
  0xca070084;       (* arm_EOR X4 X4 X7 *)
  0x6f601483;       (* arm_USRA_VEC Q3 Q4 32 64 128 *)
  0xca0700a5;       (* arm_EOR X5 X5 X7 *)
  0x6f605605;       (* arm_SLI_VEC Q5 Q16 32 128 64 *)
  0xca0700c6;       (* arm_EOR X6 X6 X7 *)
  0x6f601603;       (* arm_USRA_VEC Q3 Q16 32 64 128 *)
  0xeb070063;       (* arm_SUBS X3 X3 X7 *)
  0x3cc28022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 40)) *)
  0xfa070084;       (* arm_SBCS X4 X4 X7 *)
  0x3cc28044;       (* arm_LDR Q4 X2 (Immediate_Offset (word 40)) *)
  0xfa0700a5;       (* arm_SBCS X5 X5 X7 *)
  0x6e044084;       (* arm_EXT Q4 Q4 Q4 64 *)
  0xda0700c6;       (* arm_SBC X6 X6 X7 *)
  0x4e825886;       (* arm_UZP2 Q6 Q4 Q2 32 *)
  0xeb0e0148;       (* arm_SUBS X8 X10 X14 *)
  0x0ea12850;       (* arm_XTN Q16 Q2 32 *)
  0xfa0f0169;       (* arm_SBCS X9 X11 X15 *)
  0x0ea12884;       (* arm_XTN Q4 Q4 32 *)
  0xfa10018a;       (* arm_SBCS X10 X12 X16 *)
  0x2ea4c211;       (* arm_UMULL_VEC Q17 Q16 Q4 32 *)
  0xfa1f01ab;       (* arm_SBCS X11 X13 XZR *)
  0x2ea6c210;       (* arm_UMULL_VEC Q16 Q16 Q6 32 *)
  0xda9f23ec;       (* arm_CSETM X12 Condition_CC *)
  0x4e825842;       (* arm_UZP2 Q2 Q2 Q2 32 *)
  0xca0c0108;       (* arm_EOR X8 X8 X12 *)
  0x6f601630;       (* arm_USRA_VEC Q16 Q17 32 64 128 *)
  0xca0c0129;       (* arm_EOR X9 X9 X12 *)
  0x2ea6c046;       (* arm_UMULL_VEC Q6 Q2 Q6 32 *)
  0xca0c014a;       (* arm_EOR X10 X10 X12 *)
  0x4e271e12;       (* arm_AND_VEC Q18 Q16 Q7 128 *)
  0xca0c016b;       (* arm_EOR X11 X11 X12 *)
  0x2ea48052;       (* arm_UMLAL_VEC Q18 Q2 Q4 32 *)
  0xeb0c0108;       (* arm_SUBS X8 X8 X12 *)
  0x6f601606;       (* arm_USRA_VEC Q6 Q16 32 64 128 *)
  0xfa0c0129;       (* arm_SBCS X9 X9 X12 *)
  0x6f605651;       (* arm_SLI_VEC Q17 Q18 32 128 64 *)
  0xfa0c014a;       (* arm_SBCS X10 X10 X12 *)
  0x6f601646;       (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  0xda0c016b;       (* arm_SBC X11 X11 X12 *)
  0x4e805822;       (* arm_UZP2 Q2 Q1 Q0 32 *)
  0xca0c00e7;       (* arm_EOR X7 X7 X12 *)
  0x0ea12804;       (* arm_XTN Q4 Q0 32 *)
  0xa90313e3;       (* arm_STP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  0x0ea12821;       (* arm_XTN Q1 Q1 32 *)
  0xa9041be5;       (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  0x2ea1c090;       (* arm_UMULL_VEC Q16 Q4 Q1 32 *)
  0xa90527e8;       (* arm_STP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  0x2ea2c084;       (* arm_UMULL_VEC Q4 Q4 Q2 32 *)
  0xa9062fea;       (* arm_STP X10 X11 SP (Immediate_Offset (iword (&96))) *)
  0x4e805800;       (* arm_UZP2 Q0 Q0 Q0 32 *)
  0xf9003be7;       (* arm_STR X7 SP (Immediate_Offset (word 112)) *)
  0x6f601604;       (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  0xf9401023;       (* arm_LDR X3 X1 (Immediate_Offset (word 32)) *)
  0x2ea2c002;       (* arm_UMULL_VEC Q2 Q0 Q2 32 *)
  0xf9401844;       (* arm_LDR X4 X2 (Immediate_Offset (word 48)) *)
  0x4e271c92;       (* arm_AND_VEC Q18 Q4 Q7 128 *)
  0x9b047c65;       (* arm_MUL X5 X3 X4 *)
  0x2ea18012;       (* arm_UMLAL_VEC Q18 Q0 Q1 32 *)
  0x9bc47c63;       (* arm_UMULH X3 X3 X4 *)
  0x6f601482;       (* arm_USRA_VEC Q2 Q4 32 64 128 *)
  0xf9401824;       (* arm_LDR X4 X1 (Immediate_Offset (word 48)) *)
  0x6f605650;       (* arm_SLI_VEC Q16 Q18 32 128 64 *)
  0xf9401046;       (* arm_LDR X6 X2 (Immediate_Offset (word 32)) *)
  0x6f601642;       (* arm_USRA_VEC Q2 Q18 32 64 128 *)
  0x9b067c87;       (* arm_MUL X7 X4 X6 *)
  0x3dc00020;       (* arm_LDR Q0 X1 (Immediate_Offset (word 0)) *)
  0x9bc67c84;       (* arm_UMULH X4 X4 X6 *)
  0x3dc00441;       (* arm_LDR Q1 X2 (Immediate_Offset (word 16)) *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x6e014024;       (* arm_EXT Q4 Q1 Q1 64 *)
  0xba040063;       (* arm_ADCS X3 X3 X4 *)
  0x4e805892;       (* arm_UZP2 Q18 Q4 Q0 32 *)
  0x9a1f03e4;       (* arm_ADC X4 XZR XZR *)
  0x0ea12813;       (* arm_XTN Q19 Q0 32 *)
  0x4e083ca6;       (* arm_UMOV X6 Q5 0 8 *)
  0x0ea12894;       (* arm_XTN Q20 Q4 32 *)
  0x4e083c67;       (* arm_UMOV X7 Q3 0 8 *)
  0x2eb4c275;       (* arm_UMULL_VEC Q21 Q19 Q20 32 *)
  0xab0700a5;       (* arm_ADDS X5 X5 X7 *)
  0x2eb2c273;       (* arm_UMULL_VEC Q19 Q19 Q18 32 *)
  0x4e083e27;       (* arm_UMOV X7 Q17 0 8 *)
  0x4e805816;       (* arm_UZP2 Q22 Q0 Q0 32 *)
  0x4e083cc8;       (* arm_UMOV X8 Q6 0 8 *)
  0x6f6016b3;       (* arm_USRA_VEC Q19 Q21 32 64 128 *)
  0xba070063;       (* arm_ADCS X3 X3 X7 *)
  0x2eb2c2d2;       (* arm_UMULL_VEC Q18 Q22 Q18 32 *)
  0xba080084;       (* arm_ADCS X4 X4 X8 *)
  0x4e271e77;       (* arm_AND_VEC Q23 Q19 Q7 128 *)
  0x9a1f03e7;       (* arm_ADC X7 XZR XZR *)
  0x2eb482d7;       (* arm_UMLAL_VEC Q23 Q22 Q20 32 *)
  0x4e183ca8;       (* arm_UMOV X8 Q5 1 8 *)
  0x6f601672;       (* arm_USRA_VEC Q18 Q19 32 64 128 *)
  0x4e183c69;       (* arm_UMOV X9 Q3 1 8 *)
  0x6f6056f5;       (* arm_SLI_VEC Q21 Q23 32 128 64 *)
  0xab0800c6;       (* arm_ADDS X6 X6 X8 *)
  0x6f6016f2;       (* arm_USRA_VEC Q18 Q23 32 64 128 *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0x3dc00423;       (* arm_LDR Q3 X1 (Immediate_Offset (word 16)) *)
  0x4e183e28;       (* arm_UMOV X8 Q17 1 8 *)
  0x3dc00045;       (* arm_LDR Q5 X2 (Immediate_Offset (word 0)) *)
  0x4e183cc9;       (* arm_UMOV X9 Q6 1 8 *)
  0x6e0540a6;       (* arm_EXT Q6 Q5 Q5 64 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x4e8358d1;       (* arm_UZP2 Q17 Q6 Q3 32 *)
  0xba090084;       (* arm_ADCS X4 X4 X9 *)
  0x0ea12873;       (* arm_XTN Q19 Q3 32 *)
  0x9a1f00e7;       (* arm_ADC X7 X7 XZR *)
  0x0ea128d4;       (* arm_XTN Q20 Q6 32 *)
  0x4e083e08;       (* arm_UMOV X8 Q16 0 8 *)
  0x2eb4c276;       (* arm_UMULL_VEC Q22 Q19 Q20 32 *)
  0x4e083c49;       (* arm_UMOV X9 Q2 0 8 *)
  0x2eb1c273;       (* arm_UMULL_VEC Q19 Q19 Q17 32 *)
  0xab0900c6;       (* arm_ADDS X6 X6 X9 *)
  0x4e835877;       (* arm_UZP2 Q23 Q3 Q3 32 *)
  0x4e183e09;       (* arm_UMOV X9 Q16 1 8 *)
  0x6f6016d3;       (* arm_USRA_VEC Q19 Q22 32 64 128 *)
  0x4e183c4a;       (* arm_UMOV X10 Q2 1 8 *)
  0x2eb1c2e2;       (* arm_UMULL_VEC Q2 Q23 Q17 32 *)
  0xba0900a5;       (* arm_ADCS X5 X5 X9 *)
  0x4e271e70;       (* arm_AND_VEC Q16 Q19 Q7 128 *)
  0xba0a0063;       (* arm_ADCS X3 X3 X10 *)
  0x2eb482f0;       (* arm_UMLAL_VEC Q16 Q23 Q20 32 *)
  0xf9401821;       (* arm_LDR X1 X1 (Immediate_Offset (word 48)) *)
  0x6f601662;       (* arm_USRA_VEC Q2 Q19 32 64 128 *)
  0xf9401842;       (* arm_LDR X2 X2 (Immediate_Offset (word 48)) *)
  0x6f605616;       (* arm_SLI_VEC Q22 Q16 32 128 64 *)
  0x9b027c29;       (* arm_MUL X9 X1 X2 *)
  0x6f601602;       (* arm_USRA_VEC Q2 Q16 32 64 128 *)
  0x9bc27c21;       (* arm_UMULH X1 X1 X2 *)
  0x4e805830;       (* arm_UZP2 Q16 Q1 Q0 32 *)
  0xba090082;       (* arm_ADCS X2 X4 X9 *)
  0x0ea12811;       (* arm_XTN Q17 Q0 32 *)
  0x9a0100e1;       (* arm_ADC X1 X7 X1 *)
  0x0ea12833;       (* arm_XTN Q19 Q1 32 *)
  0xab080044;       (* arm_ADDS X4 X2 X8 *)
  0x2eb3c234;       (* arm_UMULL_VEC Q20 Q17 Q19 32 *)
  0xba060027;       (* arm_ADCS X7 X1 X6 *)
  0x2eb0c231;       (* arm_UMULL_VEC Q17 Q17 Q16 32 *)
  0xba0503e9;       (* arm_ADCS X9 XZR X5 *)
  0x4e805817;       (* arm_UZP2 Q23 Q0 Q0 32 *)
  0xba0303ea;       (* arm_ADCS X10 XZR X3 *)
  0x6f601691;       (* arm_USRA_VEC Q17 Q20 32 64 128 *)
  0xba0203e2;       (* arm_ADCS X2 XZR X2 *)
  0x2eb0c2f0;       (* arm_UMULL_VEC Q16 Q23 Q16 32 *)
  0x9a0103e1;       (* arm_ADC X1 XZR X1 *)
  0x4e271e38;       (* arm_AND_VEC Q24 Q17 Q7 128 *)
  0xa94333eb;       (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  0x2eb382f8;       (* arm_UMLAL_VEC Q24 Q23 Q19 32 *)
  0xa9453bed;       (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&80))) *)
  0x6f601630;       (* arm_USRA_VEC Q16 Q17 32 64 128 *)
  0x9b0d7d6f;       (* arm_MUL X15 X11 X13 *)
  0x6f605714;       (* arm_SLI_VEC Q20 Q24 32 128 64 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x6f601710;       (* arm_USRA_VEC Q16 Q24 32 64 128 *)
  0x9b0e7d8d;       (* arm_MUL X13 X12 X14 *)
  0x4e8358b1;       (* arm_UZP2 Q17 Q5 Q3 32 *)
  0x9bce7d8c;       (* arm_UMULH X12 X12 X14 *)
  0x0ea12873;       (* arm_XTN Q19 Q3 32 *)
  0xa94443ee;       (* arm_LDP X14 X16 SP (Immediate_Offset (iword (&64))) *)
  0x0ea128b7;       (* arm_XTN Q23 Q5 32 *)
  0xa9464ff1;       (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&96))) *)
  0x2eb7c278;       (* arm_UMULL_VEC Q24 Q19 Q23 32 *)
  0x9b117dd4;       (* arm_MUL X20 X14 X17 *)
  0x2eb1c273;       (* arm_UMULL_VEC Q19 Q19 Q17 32 *)
  0x9bd17dce;       (* arm_UMULH X14 X14 X17 *)
  0x4e835879;       (* arm_UZP2 Q25 Q3 Q3 32 *)
  0x9b137e11;       (* arm_MUL X17 X16 X19 *)
  0x6f601713;       (* arm_USRA_VEC Q19 Q24 32 64 128 *)
  0x9bd37e10;       (* arm_UMULH X16 X16 X19 *)
  0x2eb1c331;       (* arm_UMULL_VEC Q17 Q25 Q17 32 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0x4e271e7a;       (* arm_AND_VEC Q26 Q19 Q7 128 *)
  0xba14018c;       (* arm_ADCS X12 X12 X20 *)
  0x2eb7833a;       (* arm_UMLAL_VEC Q26 Q25 Q23 32 *)
  0xba1101cd;       (* arm_ADCS X13 X14 X17 *)
  0x6f601671;       (* arm_USRA_VEC Q17 Q19 32 64 128 *)
  0x9a1f020e;       (* arm_ADC X14 X16 XZR *)
  0x6f605758;       (* arm_SLI_VEC Q24 Q26 32 128 64 *)
  0xab0f0170;       (* arm_ADDS X16 X11 X15 *)
  0x6f601751;       (* arm_USRA_VEC Q17 Q26 32 64 128 *)
  0xba0b018b;       (* arm_ADCS X11 X12 X11 *)
  0x4e8058d3;       (* arm_UZP2 Q19 Q6 Q0 32 *)
  0xba0c01ac;       (* arm_ADCS X12 X13 X12 *)
  0x0ea12817;       (* arm_XTN Q23 Q0 32 *)
  0xba0d01cd;       (* arm_ADCS X13 X14 X13 *)
  0x0ea128c6;       (* arm_XTN Q6 Q6 32 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x2ea6c2f9;       (* arm_UMULL_VEC Q25 Q23 Q6 32 *)
  0xab0f0171;       (* arm_ADDS X17 X11 X15 *)
  0x2eb3c2f7;       (* arm_UMULL_VEC Q23 Q23 Q19 32 *)
  0xba100193;       (* arm_ADCS X19 X12 X16 *)
  0x4e80581a;       (* arm_UZP2 Q26 Q0 Q0 32 *)
  0xba0b01ab;       (* arm_ADCS X11 X13 X11 *)
  0x6f601737;       (* arm_USRA_VEC Q23 Q25 32 64 128 *)
  0xba0c01cc;       (* arm_ADCS X12 X14 X12 *)
  0x2eb3c353;       (* arm_UMULL_VEC Q19 Q26 Q19 32 *)
  0xba1f01ad;       (* arm_ADCS X13 X13 XZR *)
  0x4e271efb;       (* arm_AND_VEC Q27 Q23 Q7 128 *)
  0x9a1f01ce;       (* arm_ADC X14 X14 XZR *)
  0x2ea6835b;       (* arm_UMLAL_VEC Q27 Q26 Q6 32 *)
  0xa94357f4;       (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&48))) *)
  0x6f6016f3;       (* arm_USRA_VEC Q19 Q23 32 64 128 *)
  0xa9455ff6;       (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&80))) *)
  0x6f605779;       (* arm_SLI_VEC Q25 Q27 32 128 64 *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0x6f601773;       (* arm_USRA_VEC Q19 Q27 32 64 128 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x4e835886;       (* arm_UZP2 Q6 Q4 Q3 32 *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0x0ea12877;       (* arm_XTN Q23 Q3 32 *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0x0ea12884;       (* arm_XTN Q4 Q4 32 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x2ea4c2fa;       (* arm_UMULL_VEC Q26 Q23 Q4 32 *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x2ea6c2f7;       (* arm_UMULL_VEC Q23 Q23 Q6 32 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0x4e83587b;       (* arm_UZP2 Q27 Q3 Q3 32 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0x6f601757;       (* arm_USRA_VEC Q23 Q26 32 64 128 *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0x2ea6c366;       (* arm_UMULL_VEC Q6 Q27 Q6 32 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0x4e271efc;       (* arm_AND_VEC Q28 Q23 Q7 128 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0x2ea4837c;       (* arm_UMLAL_VEC Q28 Q27 Q4 32 *)
  0xba160210;       (* arm_ADCS X16 X16 X22 *)
  0x6f6016e6;       (* arm_USRA_VEC Q6 Q23 32 64 128 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x6f60579a;       (* arm_SLI_VEC Q26 Q28 32 128 64 *)
  0xba150273;       (* arm_ADCS X19 X19 X21 *)
  0x6f601786;       (* arm_USRA_VEC Q6 Q28 32 64 128 *)
  0xba15016b;       (* arm_ADCS X11 X11 X21 *)
  0x4e8058a4;       (* arm_UZP2 Q4 Q5 Q0 32 *)
  0xba15018c;       (* arm_ADCS X12 X12 X21 *)
  0x0ea12817;       (* arm_XTN Q23 Q0 32 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x0ea128a5;       (* arm_XTN Q5 Q5 32 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0x2ea5c2fb;       (* arm_UMULL_VEC Q27 Q23 Q5 32 *)
  0xf9401bf4;       (* arm_LDR X20 SP (Immediate_Offset (word 48)) *)
  0x2ea4c2f7;       (* arm_UMULL_VEC Q23 Q23 Q4 32 *)
  0xf94023f5;       (* arm_LDR X21 SP (Immediate_Offset (word 64)) *)
  0x4e805800;       (* arm_UZP2 Q0 Q0 Q0 32 *)
  0xf9402bf6;       (* arm_LDR X22 SP (Immediate_Offset (word 80)) *)
  0x6f601777;       (* arm_USRA_VEC Q23 Q27 32 64 128 *)
  0xf94033f7;       (* arm_LDR X23 SP (Immediate_Offset (word 96)) *)
  0x2ea4c004;       (* arm_UMULL_VEC Q4 Q0 Q4 32 *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0x4e271efc;       (* arm_AND_VEC Q28 Q23 Q7 128 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0x2ea5801c;       (* arm_UMLAL_VEC Q28 Q0 Q5 32 *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0x6f6016e4;       (* arm_USRA_VEC Q4 Q23 32 64 128 *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0x6f60579b;       (* arm_SLI_VEC Q27 Q28 32 128 64 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x6f601784;       (* arm_USRA_VEC Q4 Q28 32 64 128 *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x4e835820;       (* arm_UZP2 Q0 Q1 Q3 32 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0x0ea12865;       (* arm_XTN Q5 Q3 32 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0x0ea12821;       (* arm_XTN Q1 Q1 32 *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0x2ea1c0b7;       (* arm_UMULL_VEC Q23 Q5 Q1 32 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0x2ea0c0a5;       (* arm_UMULL_VEC Q5 Q5 Q0 32 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0x4e835863;       (* arm_UZP2 Q3 Q3 Q3 32 *)
  0xba160231;       (* arm_ADCS X17 X17 X22 *)
  0x6f6016e5;       (* arm_USRA_VEC Q5 Q23 32 64 128 *)
  0xba140273;       (* arm_ADCS X19 X19 X20 *)
  0x2ea0c060;       (* arm_UMULL_VEC Q0 Q3 Q0 32 *)
  0xba15016b;       (* arm_ADCS X11 X11 X21 *)
  0x4e271ca7;       (* arm_AND_VEC Q7 Q5 Q7 128 *)
  0xba15018c;       (* arm_ADCS X12 X12 X21 *)
  0x2ea18067;       (* arm_UMLAL_VEC Q7 Q3 Q1 32 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x6f6014a0;       (* arm_USRA_VEC Q0 Q5 32 64 128 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0x6f6054f7;       (* arm_SLI_VEC Q23 Q7 32 128 64 *)
  0xf9401bf4;       (* arm_LDR X20 SP (Immediate_Offset (word 48)) *)
  0x6f6014e0;       (* arm_USRA_VEC Q0 Q7 32 64 128 *)
  0xf94027f5;       (* arm_LDR X21 SP (Immediate_Offset (word 72)) *)
  0xf9402bf6;       (* arm_LDR X22 SP (Immediate_Offset (word 80)) *)
  0xf94037f7;       (* arm_LDR X23 SP (Immediate_Offset (word 104)) *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0xba14016b;       (* arm_ADCS X11 X11 X20 *)
  0xba15018c;       (* arm_ADCS X12 X12 X21 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0xf9401ff4;       (* arm_LDR X20 SP (Immediate_Offset (word 56)) *)
  0xf94023f5;       (* arm_LDR X21 SP (Immediate_Offset (word 64)) *)
  0xf9402ff6;       (* arm_LDR X22 SP (Immediate_Offset (word 88)) *)
  0xf94033f7;       (* arm_LDR X23 SP (Immediate_Offset (word 96)) *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0xba160273;       (* arm_ADCS X19 X19 X22 *)
  0xba14016b;       (* arm_ADCS X11 X11 X20 *)
  0xba15018c;       (* arm_ADCS X12 X12 X21 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0xf9401ff4;       (* arm_LDR X20 SP (Immediate_Offset (word 56)) *)
  0xf94027f5;       (* arm_LDR X21 SP (Immediate_Offset (word 72)) *)
  0xf9402ff6;       (* arm_LDR X22 SP (Immediate_Offset (word 88)) *)
  0xf94037f7;       (* arm_LDR X23 SP (Immediate_Offset (word 104)) *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0xba16016b;       (* arm_ADCS X11 X11 X22 *)
  0xba14018c;       (* arm_ADCS X12 X12 X20 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0xa94457f4;       (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&64))) *)
  0xa9465ff6;       (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&96))) *)
  0xeb150294;       (* arm_SUBS X20 X20 X21 *)
  0xda942694;       (* arm_CNEG X20 X20 Condition_CC *)
  0xda9f23f5;       (* arm_CSETM X21 Condition_CC *)
  0xeb1602f6;       (* arm_SUBS X22 X23 X22 *)
  0xda9626d6;       (* arm_CNEG X22 X22 Condition_CC *)
  0x9b167e97;       (* arm_MUL X23 X20 X22 *)
  0x9bd67e94;       (* arm_UMULH X20 X20 X22 *)
  0xda9522b5;       (* arm_CINV X21 X21 Condition_CC *)
  0xca150294;       (* arm_EOR X20 X20 X21 *)
  0xca1502f6;       (* arm_EOR X22 X23 X21 *)
  0xb10006bf;       (* arm_CMN X21 (rvalue (word 1)) *)
  0xba16018c;       (* arm_ADCS X12 X12 X22 *)
  0xba1401ad;       (* arm_ADCS X13 X13 X20 *)
  0x9a1501ce;       (* arm_ADC X14 X14 X21 *)
  0xf9403bf4;       (* arm_LDR X20 SP (Immediate_Offset (word 112)) *)
  0xb100069f;       (* arm_CMN X20 (rvalue (word 1)) *)
  0xca1401ef;       (* arm_EOR X15 X15 X20 *)
  0xba0f0108;       (* arm_ADCS X8 X8 X15 *)
  0xca14020f;       (* arm_EOR X15 X16 X20 *)
  0xba0f00c6;       (* arm_ADCS X6 X6 X15 *)
  0xca14022f;       (* arm_EOR X15 X17 X20 *)
  0xba0f00a5;       (* arm_ADCS X5 X5 X15 *)
  0xca14026f;       (* arm_EOR X15 X19 X20 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0xca14016b;       (* arm_EOR X11 X11 X20 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0xca14018b;       (* arm_EOR X11 X12 X20 *)
  0xba0b00e7;       (* arm_ADCS X7 X7 X11 *)
  0xca1401ab;       (* arm_EOR X11 X13 X20 *)
  0xba0b0129;       (* arm_ADCS X9 X9 X11 *)
  0xca1401cb;       (* arm_EOR X11 X14 X20 *)
  0xba0b014a;       (* arm_ADCS X10 X10 X11 *)
  0xba140042;       (* arm_ADCS X2 X2 X20 *)
  0x9a140021;       (* arm_ADC X1 X1 X20 *)
  0x4e083eab;       (* arm_UMOV X11 Q21 0 8 *)
  0x4e083e4c;       (* arm_UMOV X12 Q18 0 8 *)
  0x4e183ecd;       (* arm_UMOV X13 Q22 1 8 *)
  0x4e183c4e;       (* arm_UMOV X14 Q2 1 8 *)
  0xab0d016b;       (* arm_ADDS X11 X11 X13 *)
  0xba0e018c;       (* arm_ADCS X12 X12 X14 *)
  0x9a1f03ed;       (* arm_ADC X13 XZR XZR *)
  0x4e083e8e;       (* arm_UMOV X14 Q20 0 8 *)
  0x4e083e0f;       (* arm_UMOV X15 Q16 0 8 *)
  0xab0f016b;       (* arm_ADDS X11 X11 X15 *)
  0x4e183e8f;       (* arm_UMOV X15 Q20 1 8 *)
  0x4e183e10;       (* arm_UMOV X16 Q16 1 8 *)
  0xba0f018c;       (* arm_ADCS X12 X12 X15 *)
  0xba1001ad;       (* arm_ADCS X13 X13 X16 *)
  0x9a1f03ef;       (* arm_ADC X15 XZR XZR *)
  0x4e083f10;       (* arm_UMOV X16 Q24 0 8 *)
  0x4e083e31;       (* arm_UMOV X17 Q17 0 8 *)
  0xab1001ce;       (* arm_ADDS X14 X14 X16 *)
  0xba11016b;       (* arm_ADCS X11 X11 X17 *)
  0x4e183f10;       (* arm_UMOV X16 Q24 1 8 *)
  0x4e183e31;       (* arm_UMOV X17 Q17 1 8 *)
  0xba10018c;       (* arm_ADCS X12 X12 X16 *)
  0xba1101ad;       (* arm_ADCS X13 X13 X17 *)
  0xba1f01ef;       (* arm_ADCS X15 X15 XZR *)
  0x9a1f03f0;       (* arm_ADC X16 XZR XZR *)
  0x4e083f31;       (* arm_UMOV X17 Q25 0 8 *)
  0x4e083e73;       (* arm_UMOV X19 Q19 0 8 *)
  0xab1301ce;       (* arm_ADDS X14 X14 X19 *)
  0x4e183eb3;       (* arm_UMOV X19 Q21 1 8 *)
  0x4e183e54;       (* arm_UMOV X20 Q18 1 8 *)
  0xba13016b;       (* arm_ADCS X11 X11 X19 *)
  0xba14018c;       (* arm_ADCS X12 X12 X20 *)
  0x4e083f53;       (* arm_UMOV X19 Q26 0 8 *)
  0x4e083cd4;       (* arm_UMOV X20 Q6 0 8 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f0210;       (* arm_ADC X16 X16 XZR *)
  0x4e183f33;       (* arm_UMOV X19 Q25 1 8 *)
  0x4e183e74;       (* arm_UMOV X20 Q19 1 8 *)
  0xab130231;       (* arm_ADDS X17 X17 X19 *)
  0xba1401ce;       (* arm_ADCS X14 X14 X20 *)
  0x4e083ed3;       (* arm_UMOV X19 Q22 0 8 *)
  0x4e083c54;       (* arm_UMOV X20 Q2 0 8 *)
  0xba13016b;       (* arm_ADCS X11 X11 X19 *)
  0xba14018c;       (* arm_ADCS X12 X12 X20 *)
  0x4e183f53;       (* arm_UMOV X19 Q26 1 8 *)
  0x4e183cd4;       (* arm_UMOV X20 Q6 1 8 *)
  0xba1301ad;       (* arm_ADCS X13 X13 X19 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a1f0210;       (* arm_ADC X16 X16 XZR *)
  0x4e083f73;       (* arm_UMOV X19 Q27 0 8 *)
  0x4e083c94;       (* arm_UMOV X20 Q4 0 8 *)
  0xab140231;       (* arm_ADDS X17 X17 X20 *)
  0x4e183f74;       (* arm_UMOV X20 Q27 1 8 *)
  0x4e183c95;       (* arm_UMOV X21 Q4 1 8 *)
  0xba1401ce;       (* arm_ADCS X14 X14 X20 *)
  0xba15016b;       (* arm_ADCS X11 X11 X21 *)
  0x4e083ef4;       (* arm_UMOV X20 Q23 0 8 *)
  0x4e083c15;       (* arm_UMOV X21 Q0 0 8 *)
  0xba14018c;       (* arm_ADCS X12 X12 X20 *)
  0xba1501ad;       (* arm_ADCS X13 X13 X21 *)
  0x4e183ef4;       (* arm_UMOV X20 Q23 1 8 *)
  0x4e183c15;       (* arm_UMOV X21 Q0 1 8 *)
  0xba1401ef;       (* arm_ADCS X15 X15 X20 *)
  0x9a150210;       (* arm_ADC X16 X16 X21 *)
  0xab130194;       (* arm_ADDS X20 X12 X19 *)
  0xba1101b5;       (* arm_ADCS X21 X13 X17 *)
  0xba0e01f6;       (* arm_ADCS X22 X15 X14 *)
  0xba0b0217;       (* arm_ADCS X23 X16 X11 *)
  0xba0c03ec;       (* arm_ADCS X12 XZR X12 *)
  0xba0d03ed;       (* arm_ADCS X13 XZR X13 *)
  0xba0f03ef;       (* arm_ADCS X15 XZR X15 *)
  0xba1003f0;       (* arm_ADCS X16 XZR X16 *)
  0x9a1f03f8;       (* arm_ADC X24 XZR XZR *)
  0xab140108;       (* arm_ADDS X8 X8 X20 *)
  0xba1500c6;       (* arm_ADCS X6 X6 X21 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0xba170063;       (* arm_ADCS X3 X3 X23 *)
  0xba0c0084;       (* arm_ADCS X4 X4 X12 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0xba0f0129;       (* arm_ADCS X9 X9 X15 *)
  0xba10014a;       (* arm_ADCS X10 X10 X16 *)
  0xba180042;       (* arm_ADCS X2 X2 X24 *)
  0x9a1f0021;       (* arm_ADC X1 X1 XZR *)
  0xd360fd2c;       (* arm_LSR X12 X9 32 *)
  0xaa0a818c;       (* arm_ORR X12 X12 (Shiftedreg X10 LSL 32) *)
  0xd360fd4d;       (* arm_LSR X13 X10 32 *)
  0xaa0281ad;       (* arm_ORR X13 X13 (Shiftedreg X2 LSL 32) *)
  0xd360fc4f;       (* arm_LSR X15 X2 32 *)
  0xaa0181ef;       (* arm_ORR X15 X15 (Shiftedreg X1 LSL 32) *)
  0xd360fc30;       (* arm_LSR X16 X1 32 *)
  0xaa038210;       (* arm_ORR X16 X16 (Shiftedreg X3 LSL 32) *)
  0xd360fc74;       (* arm_LSR X20 X3 32 *)
  0xaa048294;       (* arm_ORR X20 X20 (Shiftedreg X4 LSL 32) *)
  0xd360fc95;       (* arm_LSR X21 X4 32 *)
  0xaa0782b5;       (* arm_ORR X21 X21 (Shiftedreg X7 LSL 32) *)
  0xd360fcf6;       (* arm_LSR X22 X7 32 *)
  0xaa0982d6;       (* arm_ORR X22 X22 (Shiftedreg X9 LSL 32) *)
  0x92607d37;       (* arm_AND X23 X9 (rvalue (word 18446744069414584320)) *)
  0xab030263;       (* arm_ADDS X3 X19 X3 *)
  0xba040224;       (* arm_ADCS X4 X17 X4 *)
  0xba0701c7;       (* arm_ADCS X7 X14 X7 *)
  0xba090169;       (* arm_ADCS X9 X11 X9 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0xba0200c6;       (* arm_ADCS X6 X6 X2 *)
  0xba0100a5;       (* arm_ADCS X5 X5 X1 *)
  0x9a1f03eb;       (* arm_ADC X11 XZR XZR *)
  0xab0c0063;       (* arm_ADDS X3 X3 X12 *)
  0xba0d0084;       (* arm_ADCS X4 X4 X13 *)
  0xba0f00e7;       (* arm_ADCS X7 X7 X15 *)
  0xba100129;       (* arm_ADCS X9 X9 X16 *)
  0xba140108;       (* arm_ADCS X8 X8 X20 *)
  0xba1500c6;       (* arm_ADCS X6 X6 X21 *)
  0xba1600a5;       (* arm_ADCS X5 X5 X22 *)
  0x9a1f016b;       (* arm_ADC X11 X11 XZR *)
  0xab170129;       (* arm_ADDS X9 X9 X23 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0xba0200c2;       (* arm_ADCS X2 X6 X2 *)
  0xba0100a1;       (* arm_ADCS X1 X5 X1 *)
  0x9a1f0165;       (* arm_ADC X5 X11 XZR *)
  0x910004a6;       (* arm_ADD X6 X5 (rvalue (word 1)) *)
  0xd3607caa;       (* arm_LSL X10 X5 32 *)
  0xd3607ccb;       (* arm_LSL X11 X6 32 *)
  0xab050065;       (* arm_ADDS X5 X3 X5 *)
  0xba1f008c;       (* arm_ADCS X12 X4 XZR *)
  0xba1f00ed;       (* arm_ADCS X13 X7 XZR *)
  0xba0a012a;       (* arm_ADCS X10 X9 X10 *)
  0xba1f010e;       (* arm_ADCS X14 X8 XZR *)
  0xba1f004f;       (* arm_ADCS X15 X2 XZR *)
  0x9a1f0030;       (* arm_ADC X16 X1 XZR *)
  0xab060063;       (* arm_ADDS X3 X3 X6 *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0xba1f00e6;       (* arm_ADCS X6 X7 XZR *)
  0xba0b0127;       (* arm_ADCS X7 X9 X11 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0x9a852063;       (* arm_CSEL X3 X3 X5 Condition_CS *)
  0x9a8c2084;       (* arm_CSEL X4 X4 X12 Condition_CS *)
  0x9a8d20c5;       (* arm_CSEL X5 X6 X13 Condition_CS *)
  0x9a8a20e6;       (* arm_CSEL X6 X7 X10 Condition_CS *)
  0x9a8e2107;       (* arm_CSEL X7 X8 X14 Condition_CS *)
  0x9a8f2042;       (* arm_CSEL X2 X2 X15 Condition_CS *)
  0x9a902021;       (* arm_CSEL X1 X1 X16 Condition_CS *)
  0xa9001003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  0xa9020807;       (* arm_STP X7 X2 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001801;       (* arm_STR X1 X0 (Immediate_Offset (word 48)) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c853f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&128))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MUL_P448_EXEC = ARM_MK_EXEC_RULE bignum_mul_p448_mc;;


(* ------------------------------------------------------------------------- *)
(* Lemmas for the NEON products. Each pair of 64x64->128 bit products is     *)
(* computed from 32-bit pieces as in bignum_emontredc_8n, except that the    *)
(* low half is formed with sli instead of a shifted addition, giving a form  *)
(* for which WORD_MUL64_LO_SLI plays the role of WORD_MUL64_LO; the high     *)
(* half is as before. A d-register load gives a 128-bit value with a zero    *)
(* upper half.                                                               *)
(* ------------------------------------------------------------------------- *)

let p448_shl32_lemma = prove
 (`!x. 2 EXP 32 * x MOD 2 EXP 32 = (2 EXP 32 * x) MOD 2 EXP 64`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  REWRITE_TAC[MOD_MULT2]);;

let VAL_WORD_AND_LOMASK_32 = prove
 (`(!x:int64. val(word_and x (word 4294967295)) = val x MOD 2 EXP 32) /\
   (!x:int64. val(word_and (word 4294967295) x) = val x MOD 2 EXP 32)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4294967295 = 2 EXP 32 - 1`;
                VAL_WORD_AND_MASK_WORD];
    MESON_TAC[WORD_AND_SYM]]);;

let WORD_MUL64_LO_SLI_LEMMA = prove
 (`!p00 p01 p10:int64.
     word_or
      (word_shl
        (word_add p10
          (word_and (word 4294967295) (word_add p01 (word_ushr p00 32))))
        32)
      (word_and p00 (word 4294967295)) =
     word_add p00 (word_shl (word_add p01 p10) 32)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_OR_ADD_DISJ] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_USHR;
              VAL_WORD_AND_LOMASK_32; DIMINDEX_64] THEN
  REWRITE_TAC[p448_shl32_lemma] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; p448_shl32_lemma] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`val(p00:int64)`; `2 EXP 32`] (CONJUNCT1 DIVISION_SIMP)) THEN
  ARITH_TAC);;

let WORD_MUL64_LO_SLI = prove
 (`!(x:int64) (y:int64).
    word_or
     (word_shl
       (word_add
         (word_mul (word_zx (word_subword x (32,32):int32):int64)
                   (word_zx (word_subword y (0,32):int32)))
         (word_and (word 4294967295)
           (word_add
             (word_mul (word_zx (word_subword x (0,32):int32):int64)
                       (word_zx (word_subword y (32,32):int32)))
             (word_ushr
               (word_mul (word_zx (word_subword x (0,32):int32):int64)
                         (word_zx (word_subword y (0,32):int32)))
               32))))
       32)
     (word_and
       (word_mul (word_zx (word_subword x (0,32):int32):int64)
                 (word_zx (word_subword y (0,32):int32)))
       (word 4294967295)) =
    word (0 + val x * val y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_MUL64_LO_SLI_LEMMA] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD_MUL;
     VAL_WORD_ZX_GEN; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_64; DIMINDEX_32;
     ARITH_RULE `2 EXP 0 = 1`; DIV_1; MOD_MOD_EXP_MIN; ADD_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN CONV_TAC MOD_DOWN_CONV THEN
  SUBGOAL_THEN
   `!z:int64. (val z DIV 2 EXP 32) MOD 2 EXP 32 = val z DIV 2 EXP 32`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC MOD_LT THEN
    SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    MP_TAC(SPEC `z:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [t; `2 EXP 32`] (CONJUNCT1 DIVISION_SIMP)))
   [`val(x:int64)`; `val(y:int64)`] THEN
  MAP_EVERY ABBREV_TAC
   [`xh = val(x:int64) DIV 2 EXP 32`; `xl = val(x:int64) MOD 2 EXP 32`;
    `yh = val(y:int64) DIV 2 EXP 32`; `yl = val(y:int64) MOD 2 EXP 32`] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[ARITH_RULE
   `(xh * 2 EXP 32 + xl) * (yh * 2 EXP 32 + yl) =
    (xh * yh) * 2 EXP 64 + xl * yl + 2 EXP 32 * (xl * yh + xh * yl)`] THEN
  REWRITE_TAC[MOD_MULT_ADD]);;

let WORD_SUBWORD_ZX_128_64 = prove
 (`!w:int64. word_subword (word_zx w:int128) (0,64):int64 = w /\
             word_subword (word_zx w:int128) (64,64):int64 = word 0`,
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the reduction, as in bignum_mul_p448_alt, except that the      *)
(* rotation of h is formed with lsr and orr, turned into the extr form by    *)
(* the first lemma, and that the final correction forms both candidates.     *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let p448_orr_lemma = prove
 (`!h0 h1:int64.
        word_or (word_ushr h0 32) (word_shl h1 32) =
        word_subword ((word_join:int64->int64->int128) h1 h0) (32,64)`,
  CONV_TAC WORD_BLAST);;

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
           (2 EXP 32 * c) MOD 2 EXP 64 = 2 EXP 32 * c /\
           (2 EXP 32 * (c + 1)) MOD 2 EXP 64 = 2 EXP 32 * (c + 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the ADK 4x4 product, as in bignum_mul_p384, which halve the    *)
(* number of case splits: the first gives the cinv-adjusted csetm mask of    *)
(* each cross term, the second the signed product of the cneg magnitudes.    *)
(* ------------------------------------------------------------------------- *)

let p448_adk_lemma1 = prove
 (`!(x0:num) x1 (y0:num) y1.
       (if y0 <= y1
        then if x1 <= x0 then word 0 else word 18446744073709551615
        else word_not
         (if x1 <= x0 then word 0 else word 18446744073709551615)):int64 =
   word_neg(word(bitval(y0 <= y1 <=> x0 < x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let p448_adk_lemma2 = prove
 (`!(x0:int64) (x1:int64) (y0:int64) (y1:int64).
        &(val(if val x1 <= val x0 then word_sub x0 x1
              else word_neg (word_sub x0 x1))) *
        &(val(if val y0 <= val y1 then word_sub y1 y0
              else word_neg (word_sub y1 y0))):real =
        --(&1) pow bitval(val y0 <= val y1 <=> val x0 < val x1) *
        (&(val x0) - &(val x1)) * (&(val y1) - &(val y0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE; WORD_NEG_SUB] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE
   `~(m:num <= n) ==> n <= m /\ ~(m <= n)`))) THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; GSYM REAL_OF_NUM_SUB] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics shared by the partial products.                                   *)
(*                                                                           *)
(* P448_JOIN128_TAC lo hi uses the digitized assumptions read(bytes64 a) s = *)
(* lo and read(bytes64 (a + 8)) s = hi to add read(bytes128 a) s =           *)
(* word_join hi lo, for the NEON loads of the inputs, taking the address a   *)
(* from the first assumption so as to be independent of its form.            *)
(*                                                                           *)
(* P448_BLOCK_TAC n proves &x = &y for an accumulated partial product x and  *)
(* the corresponding polynomial y in the input words, both in [0,2^n), by    *)
(* showing that x - y is an integer multiple of 2^n, as ADK_48_TAC does in   *)
(* bignum_kmul_16_32. For the schoolbook blocks there are no case splits.    *)
(*                                                                           *)
(* P448_STASH_TAC conjoins the current accumulated facts into a single       *)
(* assumption, hiding them from later uses of ACCUMULATOR_POP_ASSUM_LIST,    *)
(* and P448_UNSTASH_TAC splits all such stashed conjunctions again.          *)
(* ------------------------------------------------------------------------- *)

let P448_JOIN128_TAC lo hi =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if not(is_eq c) || rand c <> lo then failwith "P448_JOIN128_TAC" else
    let r = lhand c in
    let comp = rand(rator r) and s = rand r in
    let b64 = rand comp in
    if fst(dest_const(rator b64)) <> "bytes64"
    then failwith "P448_JOIN128_TAC" else
    let a = rand b64 in
    BYTES128_EQ_JOIN64_TAC
     (vsubst [a,`a:int64`; s,`s:armstate`]
             `read (memory :> bytes128 a) s`) hi lo);;

let P448_BLOCK_TAC n =
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [n; `&0:real`] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[p448_adk_lemma1; p448_adk_lemma2] THEN
  REWRITE_TAC[WORD_XOR_MASK] THEN
  REPEAT(COND_CASES_TAC THEN
         ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
              DECARRY_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P448_STASH_TAC =
  ACCUMULATOR_POP_ASSUM_LIST(fun ths -> ASSUME_TAC(end_itlist CONJ ths));;

let P448_UNSTASH_TAC =
  let p1 = can (term_match [] `&2 pow 64 * c + h:real = x`)
  and p2 = can (term_match [] `--(&2 pow 64) * c + h:real = x`) in
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_conj c && (p1(lhand c) || p2(lhand c))
    then STRIP_ASSUME_TAC th else failwith "P448_UNSTASH_TAC"));;

(* ------------------------------------------------------------------------- *)
(* The common reduction part of bignum_[mul,sqr]_p448. It starts with the    *)
(* high half of the product in h0,...,h6 and its low half in l0,...,l6       *)
(* after k steps, and the goal of reaching the end with z =                  *)
(* (2^448 * bignum_of_wordlist[h0;...;h6] + bignum_of_wordlist[l0;...;l6])   *)
(* MOD p_448. The code sequence is the same in both functions, only the      *)
(* registers differ: the rotation by lsr and orr and the mask (k+1..k+15),   *)
(* the three chains adding l, h, rot(h) and theta * d (k+16..k+36), the      *)
(* summands of c * (theta + 1) and (c + 1) * (theta + 1) (k+37..k+39), the   *)
(* two additions of them (k+40..k+46 and k+47..k+53), the selection by the   *)
(* carry out of the second (k+54..k+60) and the stores (k+61..k+64).         *)
(* ------------------------------------------------------------------------- *)

let P448_REDUCE_TAC execth k =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i) in
  let slow = "bignum_of_wordlist[" ^
             String.concat ";"
              (map (fun i -> "(" ^ sn i ^ ":int64)")
                   [24;25;26;32;33;34;35]) ^
             "]"
  and c = "(" ^ sn 36 ^ ":int64)"
  and cf = cn 53 in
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
  and wtm = tm("&(val(word_add " ^ c ^ " (word 1):int64)):real =\n\
                &(val(" ^ c ^ ")) + &1 /\\\n\
                &(val(word_shl " ^ c ^ " 32:int64)):real =\n\
                &2 pow 32 * &(val(" ^ c ^ ")) /\\\n\
                &(val(word_shl (word_add " ^ c ^ " (word 1)) 32:int64)):\n\
                real = &2 pow 32 * (&(val(" ^ c ^ ")) + &1)")
  and cftm = tm(cf ^ " <=> 2 EXP 448 <= " ^ slow ^ " +\n\
                 (val(" ^ c ^ ") + 1) * (2 EXP 224 + 1)")
  and fintm = tm("&(2 EXP 448 * val(" ^ c ^ ") + " ^ slow ^ ") -\n\
                  (&(val(" ^ c ^ ")) + &(bitval " ^ cf ^ ")) * &p_448:real")
  and cfvar = tm(cf ^ ":bool") in

  (*** The fold, giving 2^448 * c + t. The "adc x, xzr, xzr" at the end ***)
  (*** of the first chain is not accumulated but simply rewritten.       ***)

  ARM_STEPS_TAC execth ((k+1)--(k+15)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p448_orr_lemma]) THEN
  ARM_ACCSTEPS_TAC execth (((k+16)--(k+22)) @ ((k+24)--(k+36)))
   ((k+16)--(k+36)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN eqtm MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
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

  (*** The two correction chains side by side, then the selection ***)

  ARM_STEPS_TAC execth ((k+37)--(k+39)) THEN
  ARM_ACCSTEPS_TAC execth ((k+40)--(k+53)) ((k+40)--(k+53)) THEN
  ARM_STEPS_TAC execth ((k+54)--(k+64)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int (k+64)) THEN

  (*** The values of the summands in the two correction chains ***)

  SUBGOAL_THEN wtm
   (CONJUNCTS_THEN (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP P448_SMALL_LEMMA o
                check (fun th -> concl th = bndtm)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The carry out of the second chain decides the correction ***)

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
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    BOOL_CASES_TAC cfvar THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_448] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    MATCH_MP_TAC P448_FINAL_LEMMA THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    BOUNDER_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* Correctness proof.                                                        *)
(* ------------------------------------------------------------------------- *)

let BIGNUM_MUL_P448_CORRECT = time prove
 (`!z x y a b pc stackpointer.
        aligned 16 stackpointer /\
        nonoverlapping (word pc,0x8c4) (z,8 * 7) /\
        ALL (nonoverlapping (word_add stackpointer (word 48),72))
            [(word pc,0x8c4); (x,8 * 7); (y,8 * 7)]
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_mul_p448_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = a /\
                  bignum_from_memory (y,7) s = b)
             (\s. read PC s = word (pc + 0x8b4) /\
                  bignum_from_memory (z,7) s = (a * b) MOD p_448)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18;
                         Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(word_add stackpointer (word 48),
                                         72)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize the inputs, also as the 128-bit words of the NEON loads ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P448_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P448_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P448_JOIN128_TAC `x_4:int64` `x_5:int64` THEN
  P448_JOIN128_TAC `x_5:int64` `x_6:int64` THEN
  P448_JOIN128_TAC `y_0:int64` `y_1:int64` THEN
  P448_JOIN128_TAC `y_2:int64` `y_3:int64` THEN
  P448_JOIN128_TAC `y_4:int64` `y_5:int64` THEN
  P448_JOIN128_TAC `y_5:int64` `y_6:int64` THEN

  (*** The magnitudes xd = |xh - xl| and yd = |yl - yh| and the sign, ***)
  (*** all spilled to the stack, and their relation to the inputs     ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 BIGNUM_MUL_P448_EXEC [] []
   [17;19;21;23;35;37;39;41;43;45;47;49;61;63;65;67] (1--79) [] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`sgn <=> ~(carry_s23 <=> carry_s49)`;
    `xd = bignum_of_wordlist[sum_s35;sum_s37;sum_s39;sum_s41]`;
    `yd = bignum_of_wordlist[sum_s61;sum_s63;sum_s65;sum_s67]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_4;x_5;x_6]) -
     &(bignum_of_wordlist[x_0;x_1;x_2;x_3])) *
    (&(bignum_of_wordlist[y_0;y_1;y_2;y_3]) -
     &(bignum_of_wordlist[y_4;y_5;y_6])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s23 * &xd) *
      (--(&1) pow bitval carry_s49 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s23 <=>
       bignum_of_wordlist[x_4;x_5;x_6] <
       bignum_of_wordlist[x_0;x_1;x_2;x_3]) /\
      (carry_s49 <=>
       bignum_of_wordlist[y_0;y_1;y_2;y_3] <
       bignum_of_wordlist[y_4;y_5;y_6])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[bitval] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_ARITH `x - y:real = --(&1) pow 1 * z <=> y - x = z`] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC(REAL_ARITH
        `y:real <= x /\ (&0 <= x /\ x < e) /\ (&0 <= y /\ y < e)
         ==> &0 <= x - y /\ x - y < e`) THEN
       ASM_SIMP_TAC[REAL_OF_NUM_CLAUSES; LT_IMP_LE;
                    ARITH_RULE `~(a:num < b) ==> b <= a`] THEN
       REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
       CONJ_TAC THEN BOUNDER_TAC[];
       ALL_TAC] THEN
     MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
     REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
     CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]]) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    ASM_REWRITE_TAC[WORD_XOR_MASK] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The block H = xh * yh, with 6 of the 9 products from NEON ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 BIGNUM_MUL_P448_EXEC
   [103;105;109;111;119;121;127;129;137;139;143;145]
   [WORD_MUL64_LO_SLI; WORD_MUL64_HI; WORD_SUBWORD_ZX_128_64]
   [85;87;93;95;155;157;97;99;107;113;115;123;125;131;133;135;
    141;147;149;159;161;105;111;121;129;139;145]
   (80--161) [] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s139; sum_s141; sum_s147; sum_s149; sum_s159; sum_s161] =
    bignum_of_wordlist [x_4;x_5;x_6] * bignum_of_wordlist [y_4;y_5;y_6]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P448_BLOCK_TAC `384`;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** H + 2^256 * H as 10 words, kept aside for later ***)

  ARM_ACCSTEPS_TAC BIGNUM_MUL_P448_EXEC [163;165;167;169;171;173]
   (162--173) THEN
  P448_STASH_TAC THEN

  (*** The ADK block M = xd * yd, all scalar ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 BIGNUM_MUL_P448_EXEC [] []
   [179;183;191;195; 199;201;203;205; 207;209;211;213;215;
    217;219;221;223;225;227; 243;255;257;259;261;263;265;267;
    287;299;301;303;305;307;309; 321;327;328;329;330;331;
    341;347;348;349;350;351; 361;367;368;369;370; 378;384;385;386]
   (174--386) [] THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist
       [mullo_s179; sum_s255; sum_s299; sum_s347;
        sum_s367; sum_s384; sum_s385; sum_s386])`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P448_BLOCK_TAC `512`;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** The reload of the sign and the signed addition of M ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WORD_XOR_MASKS] o
    check (can (term_match []
      `read (memory :> bytes64 (word_add stackpointer (word 112))) s = x`) o
      concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_ACCSTEPS_TAC BIGNUM_MUL_P448_EXEC
   [390;392;394;396;398;400;402;404;405;406] (387--406) THEN
  P448_STASH_TAC THEN

  (*** The block L = xl * yl, all 16 products from NEON ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 BIGNUM_MUL_P448_EXEC
   [407;408;409;410;414;415;417;418;422;423;426;427;432;433;435;436;
    439;440;444;445;448;449;452;453;457;458;460;461;464;465;468;469]
   [WORD_MUL64_LO_SLI; WORD_MUL64_HI; WORD_SUBWORD_ZX_128_64]
   [408;410;415;418;423;427;433;436;440;445;449;453;458;461;465;469;
    411;412;416;419;420;424;425;428;429;430;434;437;438;441;442;443;
    446;447;450;451;454;455;456;459;462;463;466;467;470;471]
   (407--471) [] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s458; sum_s459; sum_s462; sum_s463;
      sum_s466; sum_s467; sum_s470; sum_s471] =
    bignum_of_wordlist [x_0;x_1;x_2;x_3] *
    bignum_of_wordlist [y_0;y_1;y_2;y_3]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    P448_BLOCK_TAC `512`;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** L + L_hi, its addition to the rest giving U, and the product ***)

  ARM_ACCSTEPS_TAC BIGNUM_MUL_P448_EXEC (472--479) (472--480) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  ARM_ACCSTEPS_TAC BIGNUM_MUL_P448_EXEC (481--490) (481--490) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  P448_UNSTASH_TAC THEN
  SUBGOAL_THEN
   `&a * &b:real =
    &(bignum_of_wordlist
       [mullo_s458; sum_s459; sum_s462; sum_s463;
        sum_s466; sum_s467; sum_s470; sum_s471]) +
    &2 pow 256 *
    (&(bignum_of_wordlist
        [mullo_s458; sum_s459; sum_s462; sum_s463;
         sum_s466; sum_s467; sum_s470; sum_s471]) +
     &(bignum_of_wordlist
        [mullo_s139; sum_s141; sum_s147; sum_s149; sum_s159; sum_s161]) +
     --(&1) pow bitval sgn *
     &(bignum_of_wordlist
        [mullo_s179; sum_s255; sum_s299; sum_s347;
         sum_s367; sum_s384; sum_s385; sum_s386])) +
    &2 pow 512 *
    &(bignum_of_wordlist
       [mullo_s139; sum_s141; sum_s147; sum_s149; sum_s159; sum_s161])`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [`xd:num`; `yd:num`] `&xd * &yd:real = x`) o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [] `(&a - &b) * (&c - &d):real = x`) o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * b =
    bignum_of_wordlist
     [mullo_s458; sum_s459; sum_s462; sum_s463; sum_s481; sum_s482;
      sum_s483; sum_s484; sum_s485; sum_s486; sum_s487; sum_s488;
      sum_s489; sum_s490]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`896`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS];
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (can (term_match [`a:num`; `b:num`] `&a * &b:real = x`) o concl)) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL; WORD_XOR_MASK] THEN
    BOOL_CASES_TAC `sgn:bool` THEN
    REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    DISCARD_MATCHING_ASSUMPTIONS
     [`bignum_of_wordlist a = b`; `&(bignum_of_wordlist a):real = b`;
      `&a * &b:real = x`; `(&a - &b) * (&c - &d):real = x`;
      `a = n:num`]] THEN

  (*** Systematic names for the high and low halves of the product ***)

  ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s458; sum_s459; sum_s462; sum_s463; sum_s481; sum_s482;
      sum_s483; sum_s484; sum_s485; sum_s486; sum_s487; sum_s488;
      sum_s489; sum_s490] =
    2 EXP 448 *
    bignum_of_wordlist
     [sum_s484; sum_s485; sum_s486; sum_s487; sum_s488; sum_s489; sum_s490] +
    bignum_of_wordlist
     [mullo_s458; sum_s459; sum_s462; sum_s463; sum_s481; sum_s482;
      sum_s483]`
  SUBST1_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
  REABBREV_TAC `h0 = read X3 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read X4 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read X7 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read X9 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read X10 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read X2 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read X1 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read X19 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l1 = read X17 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l2 = read X14 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l3 = read X11 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l4 = read X8 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l5 = read X6 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l6 = read X5 s490` THEN POP_ASSUM SUBST_ALL_TAC THEN

  (*** The reduction and final correction ***)

  P448_REDUCE_TAC BIGNUM_MUL_P448_EXEC 490);;

let BIGNUM_MUL_P448_SUBROUTINE_CORRECT = time prove
 (`!z x y a b pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x8c4) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 128),128))
          [(word pc,0x8c4); (x,8 * 7); (y,8 * 7); (z,8 * 7)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mul_p448_mc /\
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
                       memory :> bytes(word_sub stackpointer (word 128),
                                       128)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(3,3)
   BIGNUM_MUL_P448_EXEC BIGNUM_MUL_P448_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 128);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mul_p448" subroutine_signatures)
    BIGNUM_MUL_P448_CORRECT
    BIGNUM_MUL_P448_EXEC;;

let BIGNUM_MUL_P448_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,2244) (z,8 * 7) /\
           ALL (nonoverlapping (word_add stackpointer (word 48),72))
           [word pc,2244; x,8 * 7; y,8 * 7]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p448_mc /\
                    read PC s = word (pc + 12) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 2228) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer /\
                         memaccess_inbounds e2
                         [x,56; y,56; z,56;
                          word_add stackpointer (word 48),72]
                         [z,56; word_add stackpointer (word 48),72]))
               (MAYCHANGE
                [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE
                [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                 Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28] ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_add stackpointer (word 48),72)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  (* ASSERT_CONCL_TAC full_spec THEN <- f_events takes stackpointer, not *)
  (* the address word_add stackpointer (word 48) of the spilled words.  *)
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MUL_P448_EXEC);;

let BIGNUM_MUL_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,2244) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 128),128))
           [word pc,2244; x,8 * 7; y,8 * 7; z,8 * 7]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mul_p448_mc /\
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
                         f_events x y z pc (word_sub stackpointer (word 128))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; y,56; z,56;
                          word_sub stackpointer (word 128),128]
                         [z,56; word_sub stackpointer (word 128),128]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 128),128)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(3,3)
   BIGNUM_MUL_P448_EXEC BIGNUM_MUL_P448_SAFE
   `[X19;X20;X21;X22;X23;X24]` 128 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
