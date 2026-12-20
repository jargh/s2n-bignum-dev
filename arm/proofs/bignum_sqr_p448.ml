(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Squaring modulo p_448, with NEON for the seven squares and for the cross  *)
(* products next to the diagonal, scalar code for the other cross products,  *)
(* and the same kind of reduction as bignum_sqr_p448_alt.                    *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/neon_helper.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_sqr_p448.o";;
 ****)

let bignum_sqr_p448_mc = define_assert_from_elf "bignum_sqr_p448_mc" "arm/curve448/bignum_sqr_p448.o"
[
  0xa9bd53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &48))) *)
  0xa9015bf5;       (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa90263f7;       (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xf9400023;       (* arm_LDR X3 X1 (Immediate_Offset (word 0)) *)
  0xf9401824;       (* arm_LDR X4 X1 (Immediate_Offset (word 48)) *)
  0x6f00e5e0;       (* arm_MOVI Q0 (word 4294967295) *)
  0x9b047c65;       (* arm_MUL X5 X3 X4 *)
  0x3dc00021;       (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
  0x9bc47c63;       (* arm_UMULH X3 X3 X4 *)
  0x3cc08022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 8)) *)
  0xf9400024;       (* arm_LDR X4 X1 (Immediate_Offset (word 0)) *)
  0x4e815843;       (* arm_UZP2 Q3 Q2 Q1 32 *)
  0xf9401426;       (* arm_LDR X6 X1 (Immediate_Offset (word 40)) *)
  0x0ea12824;       (* arm_XTN Q4 Q1 32 *)
  0x9b067c87;       (* arm_MUL X7 X4 X6 *)
  0x0ea12842;       (* arm_XTN Q2 Q2 32 *)
  0x9bc67c84;       (* arm_UMULH X4 X4 X6 *)
  0x2ea2c085;       (* arm_UMULL_VEC Q5 Q4 Q2 32 *)
  0xab0400a4;       (* arm_ADDS X4 X5 X4 *)
  0x2ea3c084;       (* arm_UMULL_VEC Q4 Q4 Q3 32 *)
  0xf9400425;       (* arm_LDR X5 X1 (Immediate_Offset (word 8)) *)
  0x4e815821;       (* arm_UZP2 Q1 Q1 Q1 32 *)
  0xf9401826;       (* arm_LDR X6 X1 (Immediate_Offset (word 48)) *)
  0x6f6014a4;       (* arm_USRA_VEC Q4 Q5 32 64 128 *)
  0x9b067ca8;       (* arm_MUL X8 X5 X6 *)
  0x2ea3c023;       (* arm_UMULL_VEC Q3 Q1 Q3 32 *)
  0x9bc67ca5;       (* arm_UMULH X5 X5 X6 *)
  0x4e201c86;       (* arm_AND_VEC Q6 Q4 Q0 128 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x2ea28026;       (* arm_UMLAL_VEC Q6 Q1 Q2 32 *)
  0xba0503e5;       (* arm_ADCS X5 XZR X5 *)
  0x6f601483;       (* arm_USRA_VEC Q3 Q4 32 64 128 *)
  0x9a1f03e6;       (* arm_ADC X6 XZR XZR *)
  0x6f6054c5;       (* arm_SLI_VEC Q5 Q6 32 128 64 *)
  0xf9400028;       (* arm_LDR X8 X1 (Immediate_Offset (word 0)) *)
  0x6f6014c3;       (* arm_USRA_VEC Q3 Q6 32 64 128 *)
  0xf9401029;       (* arm_LDR X9 X1 (Immediate_Offset (word 32)) *)
  0x3dc00421;       (* arm_LDR Q1 X1 (Immediate_Offset (word 16)) *)
  0x9b097d0a;       (* arm_MUL X10 X8 X9 *)
  0x3cc18022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 24)) *)
  0x9bc97d08;       (* arm_UMULH X8 X8 X9 *)
  0x4e815844;       (* arm_UZP2 Q4 Q2 Q1 32 *)
  0xab0800e7;       (* arm_ADDS X7 X7 X8 *)
  0x0ea12826;       (* arm_XTN Q6 Q1 32 *)
  0xf9400428;       (* arm_LDR X8 X1 (Immediate_Offset (word 8)) *)
  0x0ea12842;       (* arm_XTN Q2 Q2 32 *)
  0xf9401429;       (* arm_LDR X9 X1 (Immediate_Offset (word 40)) *)
  0x2ea2c0c7;       (* arm_UMULL_VEC Q7 Q6 Q2 32 *)
  0x9b097d0b;       (* arm_MUL X11 X8 X9 *)
  0x2ea4c0c6;       (* arm_UMULL_VEC Q6 Q6 Q4 32 *)
  0x9bc97d08;       (* arm_UMULH X8 X8 X9 *)
  0x4e815821;       (* arm_UZP2 Q1 Q1 Q1 32 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0x6f6014e6;       (* arm_USRA_VEC Q6 Q7 32 64 128 *)
  0xba080063;       (* arm_ADCS X3 X3 X8 *)
  0x2ea4c024;       (* arm_UMULL_VEC Q4 Q1 Q4 32 *)
  0xf9400828;       (* arm_LDR X8 X1 (Immediate_Offset (word 16)) *)
  0x4e201cd0;       (* arm_AND_VEC Q16 Q6 Q0 128 *)
  0xf9401829;       (* arm_LDR X9 X1 (Immediate_Offset (word 48)) *)
  0x2ea28030;       (* arm_UMLAL_VEC Q16 Q1 Q2 32 *)
  0x9b097d0b;       (* arm_MUL X11 X8 X9 *)
  0x6f6014c4;       (* arm_USRA_VEC Q4 Q6 32 64 128 *)
  0x9bc97d08;       (* arm_UMULH X8 X8 X9 *)
  0x6f605607;       (* arm_SLI_VEC Q7 Q16 32 128 64 *)
  0xba0b00a5;       (* arm_ADCS X5 X5 X11 *)
  0x6f601604;       (* arm_USRA_VEC Q4 Q16 32 64 128 *)
  0xba0800c6;       (* arm_ADCS X6 X6 X8 *)
  0x3dc00821;       (* arm_LDR Q1 X1 (Immediate_Offset (word 32)) *)
  0x9a1f03e8;       (* arm_ADC X8 XZR XZR *)
  0x3cc28022;       (* arm_LDR Q2 X1 (Immediate_Offset (word 40)) *)
  0xf9400029;       (* arm_LDR X9 X1 (Immediate_Offset (word 0)) *)
  0x4e815846;       (* arm_UZP2 Q6 Q2 Q1 32 *)
  0xf9400c2b;       (* arm_LDR X11 X1 (Immediate_Offset (word 24)) *)
  0x0ea12830;       (* arm_XTN Q16 Q1 32 *)
  0x9b0b7d2c;       (* arm_MUL X12 X9 X11 *)
  0x0ea12842;       (* arm_XTN Q2 Q2 32 *)
  0x9bcb7d29;       (* arm_UMULH X9 X9 X11 *)
  0x2ea2c211;       (* arm_UMULL_VEC Q17 Q16 Q2 32 *)
  0xab090149;       (* arm_ADDS X9 X10 X9 *)
  0x2ea6c210;       (* arm_UMULL_VEC Q16 Q16 Q6 32 *)
  0xf940042a;       (* arm_LDR X10 X1 (Immediate_Offset (word 8)) *)
  0x4e815821;       (* arm_UZP2 Q1 Q1 Q1 32 *)
  0xf940102b;       (* arm_LDR X11 X1 (Immediate_Offset (word 32)) *)
  0x6f601630;       (* arm_USRA_VEC Q16 Q17 32 64 128 *)
  0x9b0b7d4d;       (* arm_MUL X13 X10 X11 *)
  0x2ea6c026;       (* arm_UMULL_VEC Q6 Q1 Q6 32 *)
  0x9bcb7d4a;       (* arm_UMULH X10 X10 X11 *)
  0x4e201e12;       (* arm_AND_VEC Q18 Q16 Q0 128 *)
  0xba0d00e7;       (* arm_ADCS X7 X7 X13 *)
  0x2ea28032;       (* arm_UMLAL_VEC Q18 Q1 Q2 32 *)
  0xba0a0084;       (* arm_ADCS X4 X4 X10 *)
  0x6f601606;       (* arm_USRA_VEC Q6 Q16 32 64 128 *)
  0xf940082a;       (* arm_LDR X10 X1 (Immediate_Offset (word 16)) *)
  0x6f605651;       (* arm_SLI_VEC Q17 Q18 32 128 64 *)
  0xf940142b;       (* arm_LDR X11 X1 (Immediate_Offset (word 40)) *)
  0x6f601646;       (* arm_USRA_VEC Q6 Q18 32 64 128 *)
  0x9b0b7d4d;       (* arm_MUL X13 X10 X11 *)
  0x3dc00021;       (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
  0x9bcb7d4a;       (* arm_UMULH X10 X10 X11 *)
  0x6e014022;       (* arm_EXT Q2 Q1 Q1 64 *)
  0xba0d0063;       (* arm_ADCS X3 X3 X13 *)
  0x0f208430;       (* arm_SHRN Q16 Q1 32 32 *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0x0e823821;       (* arm_ZIP1 Q1 Q1 Q2 32 64 *)
  0xf9400c2a;       (* arm_LDR X10 X1 (Immediate_Offset (word 24)) *)
  0x2eb0c202;       (* arm_UMULL_VEC Q2 Q16 Q16 32 *)
  0xf940182b;       (* arm_LDR X11 X1 (Immediate_Offset (word 48)) *)
  0x2ea1c210;       (* arm_UMULL_VEC Q16 Q16 Q1 32 *)
  0x9b0b7d4d;       (* arm_MUL X13 X10 X11 *)
  0x2ea1c021;       (* arm_UMULL_VEC Q1 Q1 Q1 32 *)
  0x9bcb7d4a;       (* arm_UMULH X10 X10 X11 *)
  0x4eb01e12;       (* arm_MOV_VEC Q18 Q16 128 *)
  0xba0d00c6;       (* arm_ADCS X6 X6 X13 *)
  0x6f601432;       (* arm_USRA_VEC Q18 Q1 32 64 128 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0x4e201e53;       (* arm_AND_VEC Q19 Q18 Q0 128 *)
  0x9a1f03ea;       (* arm_ADC X10 XZR XZR *)
  0x4ef08670;       (* arm_ADD_VEC Q16 Q19 Q16 64 128 *)
  0xf940002b;       (* arm_LDR X11 X1 (Immediate_Offset (word 0)) *)
  0x6f601602;       (* arm_USRA_VEC Q2 Q16 32 64 128 *)
  0xf940082d;       (* arm_LDR X13 X1 (Immediate_Offset (word 16)) *)
  0x6f605601;       (* arm_SLI_VEC Q1 Q16 32 128 64 *)
  0x9b0d7d6e;       (* arm_MUL X14 X11 X13 *)
  0x6f601642;       (* arm_USRA_VEC Q2 Q18 32 64 128 *)
  0x9bcd7d6b;       (* arm_UMULH X11 X11 X13 *)
  0x3dc00430;       (* arm_LDR Q16 X1 (Immediate_Offset (word 16)) *)
  0xab0b018b;       (* arm_ADDS X11 X12 X11 *)
  0x6e104212;       (* arm_EXT Q18 Q16 Q16 64 *)
  0xf940042c;       (* arm_LDR X12 X1 (Immediate_Offset (word 8)) *)
  0x0f208613;       (* arm_SHRN Q19 Q16 32 32 *)
  0xf9400c2d;       (* arm_LDR X13 X1 (Immediate_Offset (word 24)) *)
  0x0e923a10;       (* arm_ZIP1 Q16 Q16 Q18 32 64 *)
  0x9b0d7d8f;       (* arm_MUL X15 X12 X13 *)
  0x2eb3c272;       (* arm_UMULL_VEC Q18 Q19 Q19 32 *)
  0x9bcd7d8c;       (* arm_UMULH X12 X12 X13 *)
  0x2eb0c273;       (* arm_UMULL_VEC Q19 Q19 Q16 32 *)
  0xba0f0129;       (* arm_ADCS X9 X9 X15 *)
  0x2eb0c210;       (* arm_UMULL_VEC Q16 Q16 Q16 32 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0x4eb31e74;       (* arm_MOV_VEC Q20 Q19 128 *)
  0xf940082c;       (* arm_LDR X12 X1 (Immediate_Offset (word 16)) *)
  0x6f601614;       (* arm_USRA_VEC Q20 Q16 32 64 128 *)
  0xf940102d;       (* arm_LDR X13 X1 (Immediate_Offset (word 32)) *)
  0x4e201e95;       (* arm_AND_VEC Q21 Q20 Q0 128 *)
  0x9b0d7d8f;       (* arm_MUL X15 X12 X13 *)
  0x4ef386b3;       (* arm_ADD_VEC Q19 Q21 Q19 64 128 *)
  0x9bcd7d8c;       (* arm_UMULH X12 X12 X13 *)
  0x6f601672;       (* arm_USRA_VEC Q18 Q19 32 64 128 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0x6f605670;       (* arm_SLI_VEC Q16 Q19 32 128 64 *)
  0xba0c0063;       (* arm_ADCS X3 X3 X12 *)
  0x6f601692;       (* arm_USRA_VEC Q18 Q20 32 64 128 *)
  0xf9400c2c;       (* arm_LDR X12 X1 (Immediate_Offset (word 24)) *)
  0x3dc00833;       (* arm_LDR Q19 X1 (Immediate_Offset (word 32)) *)
  0xf940142d;       (* arm_LDR X13 X1 (Immediate_Offset (word 40)) *)
  0x6e134274;       (* arm_EXT Q20 Q19 Q19 64 *)
  0x9b0d7d8f;       (* arm_MUL X15 X12 X13 *)
  0x0f208675;       (* arm_SHRN Q21 Q19 32 32 *)
  0x9bcd7d8c;       (* arm_UMULH X12 X12 X13 *)
  0x0e943a73;       (* arm_ZIP1 Q19 Q19 Q20 32 64 *)
  0xba0f00a5;       (* arm_ADCS X5 X5 X15 *)
  0x2eb5c2b4;       (* arm_UMULL_VEC Q20 Q21 Q21 32 *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0x2eb3c2b5;       (* arm_UMULL_VEC Q21 Q21 Q19 32 *)
  0xf940102c;       (* arm_LDR X12 X1 (Immediate_Offset (word 32)) *)
  0x2eb3c273;       (* arm_UMULL_VEC Q19 Q19 Q19 32 *)
  0xf940182d;       (* arm_LDR X13 X1 (Immediate_Offset (word 48)) *)
  0x4eb51eb6;       (* arm_MOV_VEC Q22 Q21 128 *)
  0x9b0d7d8f;       (* arm_MUL X15 X12 X13 *)
  0x6f601676;       (* arm_USRA_VEC Q22 Q19 32 64 128 *)
  0x9bcd7d8c;       (* arm_UMULH X12 X12 X13 *)
  0x4e201ed7;       (* arm_AND_VEC Q23 Q22 Q0 128 *)
  0xba0f0108;       (* arm_ADCS X8 X8 X15 *)
  0x4ef586f5;       (* arm_ADD_VEC Q21 Q23 Q21 64 128 *)
  0xba0c014a;       (* arm_ADCS X10 X10 X12 *)
  0x6f6016b4;       (* arm_USRA_VEC Q20 Q21 32 64 128 *)
  0x9a1f03ec;       (* arm_ADC X12 XZR XZR *)
  0x6f6056b3;       (* arm_SLI_VEC Q19 Q21 32 128 64 *)
  0x4e083cad;       (* arm_UMOV X13 Q5 0 8 *)
  0x6f6016d4;       (* arm_USRA_VEC Q20 Q22 32 64 128 *)
  0x4e083c6f;       (* arm_UMOV X15 Q3 0 8 *)
  0xfd401835;       (* arm_LDR D21 X1 (Immediate_Offset (word 48)) *)
  0xab0f01c1;       (* arm_ADDS X1 X14 X15 *)
  0x6e1542b6;       (* arm_EXT Q22 Q21 Q21 64 *)
  0x4e183cae;       (* arm_UMOV X14 Q5 1 8 *)
  0x0f2086a5;       (* arm_SHRN Q5 Q21 32 32 *)
  0x4e183c6f;       (* arm_UMOV X15 Q3 1 8 *)
  0x0e963aa3;       (* arm_ZIP1 Q3 Q21 Q22 32 64 *)
  0xba0e016b;       (* arm_ADCS X11 X11 X14 *)
  0x2ea5c0b5;       (* arm_UMULL_VEC Q21 Q5 Q5 32 *)
  0xba0f0129;       (* arm_ADCS X9 X9 X15 *)
  0x2ea3c0a5;       (* arm_UMULL_VEC Q5 Q5 Q3 32 *)
  0x4e083cee;       (* arm_UMOV X14 Q7 0 8 *)
  0x2ea3c063;       (* arm_UMULL_VEC Q3 Q3 Q3 32 *)
  0x4e083c8f;       (* arm_UMOV X15 Q4 0 8 *)
  0x4ea51cb6;       (* arm_MOV_VEC Q22 Q5 128 *)
  0xba0e00e7;       (* arm_ADCS X7 X7 X14 *)
  0x6f601476;       (* arm_USRA_VEC Q22 Q3 32 64 128 *)
  0xba0f0084;       (* arm_ADCS X4 X4 X15 *)
  0x4e201ec0;       (* arm_AND_VEC Q0 Q22 Q0 128 *)
  0x4e183cee;       (* arm_UMOV X14 Q7 1 8 *)
  0x4ee58400;       (* arm_ADD_VEC Q0 Q0 Q5 64 128 *)
  0x4e183c8f;       (* arm_UMOV X15 Q4 1 8 *)
  0x6f601415;       (* arm_USRA_VEC Q21 Q0 32 64 128 *)
  0xba0e0063;       (* arm_ADCS X3 X3 X14 *)
  0x6f605403;       (* arm_SLI_VEC Q3 Q0 32 128 64 *)
  0xba0f00a5;       (* arm_ADCS X5 X5 X15 *)
  0x6f6016d5;       (* arm_USRA_VEC Q21 Q22 32 64 128 *)
  0x4e083e2e;       (* arm_UMOV X14 Q17 0 8 *)
  0x4e083ccf;       (* arm_UMOV X15 Q6 0 8 *)
  0xba0e00c6;       (* arm_ADCS X6 X6 X14 *)
  0xba0f0108;       (* arm_ADCS X8 X8 X15 *)
  0x4e183e2e;       (* arm_UMOV X14 Q17 1 8 *)
  0x4e183ccf;       (* arm_UMOV X15 Q6 1 8 *)
  0xba0e014a;       (* arm_ADCS X10 X10 X14 *)
  0x9a0f018c;       (* arm_ADC X12 X12 X15 *)
  0xab0d01ad;       (* arm_ADDS X13 X13 X13 *)
  0xba010021;       (* arm_ADCS X1 X1 X1 *)
  0xba0b016b;       (* arm_ADCS X11 X11 X11 *)
  0xba090129;       (* arm_ADCS X9 X9 X9 *)
  0xba0700e7;       (* arm_ADCS X7 X7 X7 *)
  0xba040084;       (* arm_ADCS X4 X4 X4 *)
  0xba030063;       (* arm_ADCS X3 X3 X3 *)
  0xba0500a5;       (* arm_ADCS X5 X5 X5 *)
  0xba0600c6;       (* arm_ADCS X6 X6 X6 *)
  0xba080108;       (* arm_ADCS X8 X8 X8 *)
  0xba0a014a;       (* arm_ADCS X10 X10 X10 *)
  0xba0c018c;       (* arm_ADCS X12 X12 X12 *)
  0x9a1f03ee;       (* arm_ADC X14 XZR XZR *)
  0x4e083c2f;       (* arm_UMOV X15 Q1 0 8 *)
  0x4e083c50;       (* arm_UMOV X16 Q2 0 8 *)
  0xab0d020d;       (* arm_ADDS X13 X16 X13 *)
  0x4e183c30;       (* arm_UMOV X16 Q1 1 8 *)
  0xba010201;       (* arm_ADCS X1 X16 X1 *)
  0x4e183c50;       (* arm_UMOV X16 Q2 1 8 *)
  0xba0b020b;       (* arm_ADCS X11 X16 X11 *)
  0x4e083e10;       (* arm_UMOV X16 Q16 0 8 *)
  0xba090209;       (* arm_ADCS X9 X16 X9 *)
  0x4e083e50;       (* arm_UMOV X16 Q18 0 8 *)
  0xba070207;       (* arm_ADCS X7 X16 X7 *)
  0x4e183e10;       (* arm_UMOV X16 Q16 1 8 *)
  0xba040204;       (* arm_ADCS X4 X16 X4 *)
  0x4e183e50;       (* arm_UMOV X16 Q18 1 8 *)
  0xba030203;       (* arm_ADCS X3 X16 X3 *)
  0x4e083e70;       (* arm_UMOV X16 Q19 0 8 *)
  0xba050205;       (* arm_ADCS X5 X16 X5 *)
  0x4e083e90;       (* arm_UMOV X16 Q20 0 8 *)
  0xba060206;       (* arm_ADCS X6 X16 X6 *)
  0x4e183e70;       (* arm_UMOV X16 Q19 1 8 *)
  0xba080208;       (* arm_ADCS X8 X16 X8 *)
  0x4e183e90;       (* arm_UMOV X16 Q20 1 8 *)
  0xba0a020a;       (* arm_ADCS X10 X16 X10 *)
  0x4e083c70;       (* arm_UMOV X16 Q3 0 8 *)
  0xba0c020c;       (* arm_ADCS X12 X16 X12 *)
  0x4e083eb0;       (* arm_UMOV X16 Q21 0 8 *)
  0x9a0e020e;       (* arm_ADC X14 X16 X14 *)
  0xd360fd10;       (* arm_LSR X16 X8 32 *)
  0xaa0a8210;       (* arm_ORR X16 X16 (Shiftedreg X10 LSL 32) *)
  0xd360fd51;       (* arm_LSR X17 X10 32 *)
  0xaa0c8231;       (* arm_ORR X17 X17 (Shiftedreg X12 LSL 32) *)
  0xd360fd93;       (* arm_LSR X19 X12 32 *)
  0xaa0e8273;       (* arm_ORR X19 X19 (Shiftedreg X14 LSL 32) *)
  0xd360fdd4;       (* arm_LSR X20 X14 32 *)
  0xaa038294;       (* arm_ORR X20 X20 (Shiftedreg X3 LSL 32) *)
  0xd360fc75;       (* arm_LSR X21 X3 32 *)
  0xaa0582b5;       (* arm_ORR X21 X21 (Shiftedreg X5 LSL 32) *)
  0xd360fcb6;       (* arm_LSR X22 X5 32 *)
  0xaa0682d6;       (* arm_ORR X22 X22 (Shiftedreg X6 LSL 32) *)
  0xd360fcd7;       (* arm_LSR X23 X6 32 *)
  0xaa0882f7;       (* arm_ORR X23 X23 (Shiftedreg X8 LSL 32) *)
  0x92607d18;       (* arm_AND X24 X8 (rvalue (word 18446744069414584320)) *)
  0xab0301e3;       (* arm_ADDS X3 X15 X3 *)
  0xba0501a5;       (* arm_ADCS X5 X13 X5 *)
  0xba060021;       (* arm_ADCS X1 X1 X6 *)
  0xba080166;       (* arm_ADCS X6 X11 X8 *)
  0xba0a0128;       (* arm_ADCS X8 X9 X10 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0x9a1f03e9;       (* arm_ADC X9 XZR XZR *)
  0xab100063;       (* arm_ADDS X3 X3 X16 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba130021;       (* arm_ADCS X1 X1 X19 *)
  0xba1400c6;       (* arm_ADCS X6 X6 X20 *)
  0xba150108;       (* arm_ADCS X8 X8 X21 *)
  0xba1600e7;       (* arm_ADCS X7 X7 X22 *)
  0xba170084;       (* arm_ADCS X4 X4 X23 *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0xab1800c6;       (* arm_ADDS X6 X6 X24 *)
  0xba0a0108;       (* arm_ADCS X8 X8 X10 *)
  0xba0c00e7;       (* arm_ADCS X7 X7 X12 *)
  0xba0e0084;       (* arm_ADCS X4 X4 X14 *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0x9100052a;       (* arm_ADD X10 X9 (rvalue (word 1)) *)
  0xd3607d2b;       (* arm_LSL X11 X9 32 *)
  0xd3607d4c;       (* arm_LSL X12 X10 32 *)
  0xab090069;       (* arm_ADDS X9 X3 X9 *)
  0xba1f00ad;       (* arm_ADCS X13 X5 XZR *)
  0xba1f002e;       (* arm_ADCS X14 X1 XZR *)
  0xba0b00cb;       (* arm_ADCS X11 X6 X11 *)
  0xba1f010f;       (* arm_ADCS X15 X8 XZR *)
  0xba1f00f0;       (* arm_ADCS X16 X7 XZR *)
  0x9a1f0091;       (* arm_ADC X17 X4 XZR *)
  0xab0a0063;       (* arm_ADDS X3 X3 X10 *)
  0xba1f00a5;       (* arm_ADCS X5 X5 XZR *)
  0xba1f0021;       (* arm_ADCS X1 X1 XZR *)
  0xba0c00c6;       (* arm_ADCS X6 X6 X12 *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0084;       (* arm_ADCS X4 X4 XZR *)
  0x9a892063;       (* arm_CSEL X3 X3 X9 Condition_CS *)
  0x9a8d20a5;       (* arm_CSEL X5 X5 X13 Condition_CS *)
  0x9a8e2021;       (* arm_CSEL X1 X1 X14 Condition_CS *)
  0x9a8b20c6;       (* arm_CSEL X6 X6 X11 Condition_CS *)
  0x9a8f2108;       (* arm_CSEL X8 X8 X15 Condition_CS *)
  0x9a9020e7;       (* arm_CSEL X7 X7 X16 Condition_CS *)
  0x9a912084;       (* arm_CSEL X4 X4 X17 Condition_CS *)
  0xa9001403;       (* arm_STP X3 X5 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011801;       (* arm_STP X1 X6 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021c08;       (* arm_STP X8 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001804;       (* arm_STR X4 X0 (Immediate_Offset (word 48)) *)
  0xa94263f7;       (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  0xa9415bf5;       (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  0xa8c353f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&48))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_SQR_P448_EXEC = ARM_MK_EXEC_RULE bignum_sqr_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the NEON products. Each pair of the cross products next to the *)
(* diagonal is computed from 32-bit pieces as in bignum_emontredc_8n, except *)
(* that the low half is formed with sli instead of a shifted addition,       *)
(* giving a form for which WORD_MUL64_LO_SLI plays the role of               *)
(* WORD_MUL64_LO; the high half is as before. The squares are formed as in   *)
(* bignum_ksqr_16_32 (WORD_SQR64_LO and WORD_SQR64_HI). The d-register load  *)
(* of the top word gives a 128-bit value with a zero upper half, which is    *)
(* written as a join so that it is handled like a q-register load.           *)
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

let P448_ZX_JOIN_LEMMA = prove
 (`!w:int64. (word_zx w:int128) = word_join (word 0:int64) w`,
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
(* Tactics for the square.                                                   *)
(*                                                                           *)
(* P448_JOIN128_TAC lo hi uses the digitized assumptions read(bytes64 a) s = *)
(* lo and read(bytes64 (a + 8)) s = hi to add read(bytes128 a) s =           *)
(* word_join hi lo, for the NEON loads of the input, taking the address a    *)
(* from the first assumption so as to be independent of its form.            *)
(*                                                                           *)
(* P448_PRODUCT_TAC n proves &x = &y for an accumulated product x and the    *)
(* corresponding polynomial y in the input words, both in [0,2^n), by        *)
(* showing that x - y is an integer multiple of 2^n.                         *)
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

let P448_PRODUCT_TAC n =
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [n; `&0:real`] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[ADD_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
  FIRST_ASSUM(MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
              DECARRY_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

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

let BIGNUM_SQR_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x510) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p448_mc /\
                  read PC s = word(pc + 0xc) /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x500) /\
                  bignum_from_memory (z,7) s = (n EXP 2) MOD p_448)
             (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X22;
                         X23; X24] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18;
                         Q19; Q20; Q21; Q22; Q23] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Digitize the input, also as the 128-bit words of the NEON loads ***)

  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN
  P448_JOIN128_TAC `x_0:int64` `x_1:int64` THEN
  P448_JOIN128_TAC `x_1:int64` `x_2:int64` THEN
  P448_JOIN128_TAC `x_2:int64` `x_3:int64` THEN
  P448_JOIN128_TAC `x_3:int64` `x_4:int64` THEN
  P448_JOIN128_TAC `x_4:int64` `x_5:int64` THEN
  P448_JOIN128_TAC `x_5:int64` `x_6:int64` THEN

  (*** The whole square: the cross products, with the six next to the  ***)
  (*** diagonal from NEON, their doubling and the addition of the NEON ***)
  (*** squares. The four "adc x, xzr, xzr" steps of the cross products ***)
  (*** and the one of the doubling are not accumulated but rewritten.  ***)

  ARM_REWRITE_ASSUM_AND_XACCSTEPS_TAC2 BIGNUM_SQR_P448_EXEC
   [176;178;180;182;184;190;192;198;200;206;207;210;211;
    227;228;230;232;234;236;238;240;242;244;246;248;250;252]
   [WORD_MUL64_LO_SLI; WORD_MUL64_HI; WORD_SQR64_LO; WORD_SQR64_HI;
    P448_ZX_JOIN_LEMMA]
   [4; 6; 12; 14; 16; 22; 24; 26; 28; 36; 38; 40; 46; 48; 50; 52; 58;
    60; 62; 64; 72; 74; 76; 82; 84; 86; 88; 94; 96; 98; 100; 106;
    108; 110; 112; 120; 122; 124; 130; 132; 134; 136; 142; 144; 146;
    148; 154; 156; 158; 160; 166; 168; 170; 172; 178; 180; 184; 186;
    188; 192; 194; 196; 200; 202; 204; 207; 208; 209; 211; 212; 213;
    214; 215; 216; 217; 218; 219; 220; 221; 222; 223; 224; 225; 228;
    229; 231; 232; 233; 235; 236; 237; 239; 240; 241; 243; 244; 245;
    247; 248; 249; 251; 252; 253]
   (1--253) [] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s228; sum_s229; sum_s231; sum_s233; sum_s235; sum_s237;
      sum_s239; sum_s241; sum_s243; sum_s245; sum_s247; sum_s249;
      sum_s251; sum_s253] =
    n EXP 2`
  (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_EQ;
                GSYM REAL_OF_NUM_CLAUSES] THEN
    P448_PRODUCT_TAC `896`;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a:int64 = b`]] THEN

  (*** Systematic names for the high and low halves of the square ***)

  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s228; sum_s229; sum_s231; sum_s233; sum_s235; sum_s237;
      sum_s239; sum_s241; sum_s243; sum_s245; sum_s247; sum_s249;
      sum_s251; sum_s253] =
    2 EXP 448 *
    bignum_of_wordlist
     [sum_s241; sum_s243; sum_s245; sum_s247; sum_s249; sum_s251; sum_s253] +
    bignum_of_wordlist
     [mullo_s228; sum_s229; sum_s231; sum_s233; sum_s235; sum_s237;
      sum_s239]`
  SUBST1_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
  REABBREV_TAC `h0 = read X3 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h1 = read X5 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h2 = read X6 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h3 = read X8 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h4 = read X10 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h5 = read X12 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `h6 = read X14 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l0 = read X15 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l1 = read X13 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l2 = read X1 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l3 = read X11 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l4 = read X9 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l5 = read X7 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN
  REABBREV_TAC `l6 = read X4 s253` THEN POP_ASSUM SUBST_ALL_TAC THEN

  (*** The reduction and final correction ***)

  P448_REDUCE_TAC BIGNUM_SQR_P448_EXEC 253);;

let BIGNUM_SQR_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      nonoverlapping (word pc,0x510) (z,8 * 7) /\
      ALL (nonoverlapping (word_sub stackpointer (word 48),48))
          [(word pc,0x510); (x,8 * 7); (z,8 * 7)]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_sqr_p448_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = (n EXP 2) MOD p_448)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P448_EXEC BIGNUM_SQR_P448_CORRECT
   `[X19;X20;X21;X22;X23;X24]` 48);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_sqr_p448" subroutine_signatures)
    BIGNUM_SQR_P448_CORRECT
    BIGNUM_SQR_P448_EXEC;;

let BIGNUM_SQR_P448_SAFE = time prove
 (`exists f_events.
       forall e z x pc.
           nonoverlapping (word pc,1296) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p448_mc /\
                    read PC s = word (pc + 12) /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 1280) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                 X15; X16; X17; X19; X20; X21; X22; X23; X24] ,,
                MAYCHANGE
                [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                 Q21; Q22; Q23] ,,
                MAYCHANGE [memory :> bytes (z,8 * 7)] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events])`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_SQR_P448_EXEC);;

let BIGNUM_SQR_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,1296) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 48),48))
           [word pc,1296; x,8 * 7; z,8 * 7]
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_sqr_p448_mc /\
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
                         f_events x z pc (word_sub stackpointer (word 48))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,56; z,56; word_sub stackpointer (word 48),48]
                         [z,56; word_sub stackpointer (word 48),48]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (z,8 * 7);
                 memory :> bytes (word_sub stackpointer (word 48),48)])`,
  ARM_ADD_RETURN_STACK_TAC
   BIGNUM_SQR_P448_EXEC BIGNUM_SQR_P448_SAFE
   `[X19;X20;X21;X22;X23;X24]` 48 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
