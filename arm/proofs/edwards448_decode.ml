(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Decoding of compressed form of point on edwards448.                       *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;

do_list hide_constant ["X1";"X2";"X3";"X4";"X5"];;
needs "EC/edwards448.ml";;
do_list unhide_constant ["X1";"X2";"X3";"X4";"X5"];;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/bignum_mul_p448.ml";;
needs "arm/proofs/bignum_sqr_p448.ml";;

(* ------------------------------------------------------------------------- *)
(* The code.                                                                 *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_from_elf "arm/curve448/edwards448_decode.o";;
 ****)

let edwards448_decode_mc = define_assert_from_elf "edwards448_decode_mc" "arm/curve448/edwards448_decode.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf7bf5;       (* arm_STP X21 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xd10a03ff;       (* arm_SUB SP SP (rvalue (word 640)) *)
  0xaa0003f3;       (* arm_MOV X19 X0 *)
  0x39400020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 0)) *)
  0xd3481c02;       (* arm_LSL X2 X0 56 *)
  0x39400420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 1)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39400820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 2)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39400c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 3)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39401020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 4)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39401420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 5)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39401820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 6)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39401c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 7)) *)
  0x93c22002;       (* arm_EXTR X2 X0 X2 8 *)
  0x39402020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 8)) *)
  0xd3481c03;       (* arm_LSL X3 X0 56 *)
  0x39402420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 9)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39402820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 10)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39402c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 11)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39403020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 12)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39403420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 13)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39403820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 14)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39403c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 15)) *)
  0x93c32003;       (* arm_EXTR X3 X0 X3 8 *)
  0x39404020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 16)) *)
  0xd3481c04;       (* arm_LSL X4 X0 56 *)
  0x39404420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 17)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39404820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 18)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39404c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 19)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39405020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 20)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39405420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 21)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39405820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 22)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39405c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 23)) *)
  0x93c42004;       (* arm_EXTR X4 X0 X4 8 *)
  0x39406020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 24)) *)
  0xd3481c05;       (* arm_LSL X5 X0 56 *)
  0x39406420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 25)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39406820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 26)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39406c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 27)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39407020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 28)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39407420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 29)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39407820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 30)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39407c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 31)) *)
  0x93c52005;       (* arm_EXTR X5 X0 X5 8 *)
  0x39408020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 32)) *)
  0xd3481c06;       (* arm_LSL X6 X0 56 *)
  0x39408420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 33)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39408820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 34)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39408c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 35)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39409020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 36)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39409420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 37)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39409820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 38)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x39409c20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 39)) *)
  0x93c62006;       (* arm_EXTR X6 X0 X6 8 *)
  0x3940a020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 40)) *)
  0xd3481c07;       (* arm_LSL X7 X0 56 *)
  0x3940a420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 41)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940a820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 42)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940ac20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 43)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940b020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 44)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940b420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 45)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940b820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 46)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940bc20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 47)) *)
  0x93c72007;       (* arm_EXTR X7 X0 X7 8 *)
  0x3940c020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 48)) *)
  0xd3481c08;       (* arm_LSL X8 X0 56 *)
  0x3940c420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 49)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940c820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 50)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940cc20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 51)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940d020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 52)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940d420;       (* arm_LDRB W0 X1 (Immediate_Offset (word 53)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940d820;       (* arm_LDRB W0 X1 (Immediate_Offset (word 54)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940dc20;       (* arm_LDRB W0 X1 (Immediate_Offset (word 55)) *)
  0x93c82008;       (* arm_EXTR X8 X0 X8 8 *)
  0x3940e020;       (* arm_LDRB W0 X1 (Immediate_Offset (word 56)) *)
  0xd347fc14;       (* arm_LSR X20 X0 7 *)
  0x92401809;       (* arm_AND X9 X0 (rvalue (word 127)) *)
  0xd2c0002b;       (* arm_MOVZ X11 (word 1) 32 *)
  0xb100044a;       (* arm_ADDS X10 X2 (rvalue (word 1)) *)
  0xba1f006a;       (* arm_ADCS X10 X3 XZR *)
  0xba1f008a;       (* arm_ADCS X10 X4 XZR *)
  0xba0b00aa;       (* arm_ADCS X10 X5 X11 *)
  0xba1f00ca;       (* arm_ADCS X10 X6 XZR *)
  0xba1f00ea;       (* arm_ADCS X10 X7 XZR *)
  0xba1f010a;       (* arm_ADCS X10 X8 XZR *)
  0x9a9f37f5;       (* arm_CSET X21 Condition_CS *)
  0xeb1f013f;       (* arm_CMP X9 XZR *)
  0x9a9f06b5;       (* arm_CSINC X21 X21 XZR Condition_EQ *)
  0xa9000fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  0xa90117e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&16))) *)
  0xa9021fe6;       (* arm_STP X6 X7 SP (Immediate_Offset (iword (&32))) *)
  0xf9001be8;       (* arm_STR X8 SP (Immediate_Offset (word 48)) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910003e1;       (* arm_ADD X1 SP (rvalue (word 0)) *)
  0x9400032f;       (* arm_BL (word 3260) *)
  0x92931522;       (* arm_MOVN X2 (word 39081) 0 *)
  0x92800003;       (* arm_MOVN X3 (word 0) 0 *)
  0x92c00025;       (* arm_MOVN X5 (word 1) 32 *)
  0xa9140fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&320))) *)
  0xa91517e3;       (* arm_STP X3 X5 SP (Immediate_Offset (iword (&336))) *)
  0xa9160fe3;       (* arm_STP X3 X3 SP (Immediate_Offset (iword (&352))) *)
  0xf900bbe3;       (* arm_STR X3 SP (Immediate_Offset (word 368)) *)
  0x910203e0;       (* arm_ADD X0 SP (rvalue (word 128)) *)
  0x910503e1;       (* arm_ADD X1 SP (rvalue (word 320)) *)
  0x910303e2;       (* arm_ADD X2 SP (rvalue (word 192)) *)
  0x940000f3;       (* arm_BL (word 972) *)
  0xa9480fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&128))) *)
  0xa94917e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  0xa94a1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  0xf9405be8;       (* arm_LDR X8 SP (Immediate_Offset (word 176)) *)
  0xd2c0002b;       (* arm_MOVZ X11 (word 1) 32 *)
  0xf1000442;       (* arm_SUBS X2 X2 (rvalue (word 1)) *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xfa1f0108;       (* arm_SBCS X8 X8 XZR *)
  0x9a9f316b;       (* arm_CSEL X11 X11 XZR Condition_CC *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xa9080fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&128))) *)
  0xa90917e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  0xa90a1fe6;       (* arm_STP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  0xf9005be8;       (* arm_STR X8 SP (Immediate_Offset (word 176)) *)
  0xa94c0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  0xa94d17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  0xa94e1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&224))) *)
  0xf9407be8;       (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  0xd2c0002b;       (* arm_MOVZ X11 (word 1) 32 *)
  0xf1000442;       (* arm_SUBS X2 X2 (rvalue (word 1)) *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xfa1f0108;       (* arm_SBCS X8 X8 XZR *)
  0x9a9f316b;       (* arm_CSEL X11 X11 XZR Condition_CC *)
  0xfa1f0042;       (* arm_SBCS X2 X2 XZR *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa0b00a5;       (* arm_SBCS X5 X5 X11 *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0108;       (* arm_SBC X8 X8 XZR *)
  0xa9040fe2;       (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  0xa90517e4;       (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  0xa9061fe6;       (* arm_STP X6 X7 SP (Immediate_Offset (iword (&96))) *)
  0xf9003be8;       (* arm_STR X8 SP (Immediate_Offset (word 112)) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910103e1;       (* arm_ADD X1 SP (rvalue (word 64)) *)
  0x910203e2;       (* arm_ADD X2 SP (rvalue (word 128)) *)
  0x940000bf;       (* arm_BL (word 764) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910103e1;       (* arm_ADD X1 SP (rvalue (word 64)) *)
  0x940002ed;       (* arm_BL (word 2996) *)
  0x910603e0;       (* arm_ADD X0 SP (rvalue (word 384)) *)
  0x910403e1;       (* arm_ADD X1 SP (rvalue (word 256)) *)
  0x910303e2;       (* arm_ADD X2 SP (rvalue (word 192)) *)
  0x940000b8;       (* arm_BL (word 736) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x940002e6;       (* arm_BL (word 2968) *)
  0x910703e0;       (* arm_ADD X0 SP (rvalue (word 448)) *)
  0x910603e1;       (* arm_ADD X1 SP (rvalue (word 384)) *)
  0x910403e2;       (* arm_ADD X2 SP (rvalue (word 256)) *)
  0x940000b1;       (* arm_BL (word 708) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910703e1;       (* arm_ADD X1 SP (rvalue (word 448)) *)
  0x940002df;       (* arm_BL (word 2940) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910703e2;       (* arm_ADD X2 SP (rvalue (word 448)) *)
  0x940000aa;       (* arm_BL (word 680) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910403e1;       (* arm_ADD X1 SP (rvalue (word 256)) *)
  0x940002d8;       (* arm_BL (word 2912) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910703e2;       (* arm_ADD X2 SP (rvalue (word 448)) *)
  0x940000a3;       (* arm_BL (word 652) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800061;       (* arm_MOV X1 (rvalue (word 3)) *)
  0x910403e2;       (* arm_ADD X2 SP (rvalue (word 256)) *)
  0x94000414;       (* arm_BL (word 4176) *)
  0x910803e0;       (* arm_ADD X0 SP (rvalue (word 512)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910403e2;       (* arm_ADD X2 SP (rvalue (word 256)) *)
  0x9400009b;       (* arm_BL (word 620) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd28000c1;       (* arm_MOV X1 (rvalue (word 6)) *)
  0x910803e2;       (* arm_ADD X2 SP (rvalue (word 512)) *)
  0x9400040c;       (* arm_BL (word 4144) *)
  0x910503e0;       (* arm_ADD X0 SP (rvalue (word 320)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910803e2;       (* arm_ADD X2 SP (rvalue (word 512)) *)
  0x94000093;       (* arm_BL (word 588) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800181;       (* arm_MOV X1 (rvalue (word 12)) *)
  0x910503e2;       (* arm_ADD X2 SP (rvalue (word 320)) *)
  0x94000404;       (* arm_BL (word 4112) *)
  0x910503e0;       (* arm_ADD X0 SP (rvalue (word 320)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910503e2;       (* arm_ADD X2 SP (rvalue (word 320)) *)
  0x9400008b;       (* arm_BL (word 556) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800301;       (* arm_MOV X1 (rvalue (word 24)) *)
  0x910503e2;       (* arm_ADD X2 SP (rvalue (word 320)) *)
  0x940003fc;       (* arm_BL (word 4080) *)
  0x910903e0;       (* arm_ADD X0 SP (rvalue (word 576)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910503e2;       (* arm_ADD X2 SP (rvalue (word 320)) *)
  0x94000083;       (* arm_BL (word 524) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800601;       (* arm_MOV X1 (rvalue (word 48)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x940003f4;       (* arm_BL (word 4048) *)
  0x910903e0;       (* arm_ADD X0 SP (rvalue (word 576)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x9400007b;       (* arm_BL (word 492) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800c01;       (* arm_MOV X1 (rvalue (word 96)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x940003ec;       (* arm_BL (word 4016) *)
  0x910903e0;       (* arm_ADD X0 SP (rvalue (word 576)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x94000073;       (* arm_BL (word 460) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2800301;       (* arm_MOV X1 (rvalue (word 24)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x940003e4;       (* arm_BL (word 3984) *)
  0x910903e0;       (* arm_ADD X0 SP (rvalue (word 576)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910503e2;       (* arm_ADD X2 SP (rvalue (word 320)) *)
  0x9400006b;       (* arm_BL (word 428) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd28000c1;       (* arm_MOV X1 (rvalue (word 6)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x940003dc;       (* arm_BL (word 3952) *)
  0x910903e0;       (* arm_ADD X0 SP (rvalue (word 576)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910803e2;       (* arm_ADD X2 SP (rvalue (word 512)) *)
  0x94000063;       (* arm_BL (word 396) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910903e1;       (* arm_ADD X1 SP (rvalue (word 576)) *)
  0x94000291;       (* arm_BL (word 2628) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910703e2;       (* arm_ADD X2 SP (rvalue (word 448)) *)
  0x9400005c;       (* arm_BL (word 368) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0xd2801be1;       (* arm_MOV X1 (rvalue (word 223)) *)
  0x910403e2;       (* arm_ADD X2 SP (rvalue (word 256)) *)
  0x940003cd;       (* arm_BL (word 3892) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910303e1;       (* arm_ADD X1 SP (rvalue (word 192)) *)
  0x910903e2;       (* arm_ADD X2 SP (rvalue (word 576)) *)
  0x94000054;       (* arm_BL (word 336) *)
  0x910403e0;       (* arm_ADD X0 SP (rvalue (word 256)) *)
  0x910603e1;       (* arm_ADD X1 SP (rvalue (word 384)) *)
  0x910403e2;       (* arm_ADD X2 SP (rvalue (word 256)) *)
  0x94000050;       (* arm_BL (word 320) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910403e1;       (* arm_ADD X1 SP (rvalue (word 256)) *)
  0x9400027e;       (* arm_BL (word 2552) *)
  0x910303e0;       (* arm_ADD X0 SP (rvalue (word 192)) *)
  0x910203e1;       (* arm_ADD X1 SP (rvalue (word 128)) *)
  0x910303e2;       (* arm_ADD X2 SP (rvalue (word 192)) *)
  0x94000049;       (* arm_BL (word 292) *)
  0xa94c0fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  0xa94d17e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  0xa94e1fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&224))) *)
  0xf9407be8;       (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  0xa9442be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&64))) *)
  0xca090042;       (* arm_EOR X2 X2 X9 *)
  0xca0a0063;       (* arm_EOR X3 X3 X10 *)
  0xa9452be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  0xca090084;       (* arm_EOR X4 X4 X9 *)
  0xca0a00a5;       (* arm_EOR X5 X5 X10 *)
  0xa9462be9;       (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  0xca0900c6;       (* arm_EOR X6 X6 X9 *)
  0xca0a00e7;       (* arm_EOR X7 X7 X10 *)
  0xf9403be9;       (* arm_LDR X9 SP (Immediate_Offset (word 112)) *)
  0xca090108;       (* arm_EOR X8 X8 X9 *)
  0xaa030042;       (* arm_ORR X2 X2 X3 *)
  0xaa050084;       (* arm_ORR X4 X4 X5 *)
  0xaa0700c6;       (* arm_ORR X6 X6 X7 *)
  0xaa040042;       (* arm_ORR X2 X2 X4 *)
  0xaa0800c6;       (* arm_ORR X6 X6 X8 *)
  0xaa060042;       (* arm_ORR X2 X2 X6 *)
  0xeb1f005f;       (* arm_CMP X2 XZR *)
  0x9a9f06b5;       (* arm_CSINC X21 X21 XZR Condition_EQ *)
  0xa9500fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  0xa95117e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  0xa9521fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&288))) *)
  0xf9409be8;       (* arm_LDR X8 SP (Immediate_Offset (word 304)) *)
  0xaa030049;       (* arm_ORR X9 X2 X3 *)
  0xaa05008a;       (* arm_ORR X10 X4 X5 *)
  0xaa0700cb;       (* arm_ORR X11 X6 X7 *)
  0xaa0a0129;       (* arm_ORR X9 X9 X10 *)
  0xaa08016b;       (* arm_ORR X11 X11 X8 *)
  0xaa0b0129;       (* arm_ORR X9 X9 X11 *)
  0xeb1f013f;       (* arm_CMP X9 XZR *)
  0x9a9f028a;       (* arm_CSEL X10 X20 XZR Condition_EQ *)
  0xaa0a02b5;       (* arm_ORR X21 X21 X10 *)
  0x92400040;       (* arm_AND X0 X2 (rvalue (word 1)) *)
  0xca140000;       (* arm_EOR X0 X0 X20 *)
  0x9280000d;       (* arm_MOVN X13 (word 0) 0 *)
  0xeb0201a9;       (* arm_SUBS X9 X13 X2 *)
  0xfa0301aa;       (* arm_SBCS X10 X13 X3 *)
  0xfa0401ab;       (* arm_SBCS X11 X13 X4 *)
  0x92c0002c;       (* arm_MOVN X12 (word 1) 32 *)
  0xfa05018c;       (* arm_SBCS X12 X12 X5 *)
  0xfa0601ae;       (* arm_SBCS X14 X13 X6 *)
  0xfa0701af;       (* arm_SBCS X15 X13 X7 *)
  0xda0801b0;       (* arm_SBC X16 X13 X8 *)
  0xeb1f001f;       (* arm_CMP X0 XZR *)
  0x9a821122;       (* arm_CSEL X2 X9 X2 Condition_NE *)
  0x9a831143;       (* arm_CSEL X3 X10 X3 Condition_NE *)
  0x9a841164;       (* arm_CSEL X4 X11 X4 Condition_NE *)
  0x9a851185;       (* arm_CSEL X5 X12 X5 Condition_NE *)
  0x9a8611c6;       (* arm_CSEL X6 X14 X6 Condition_NE *)
  0x9a8711e7;       (* arm_CSEL X7 X15 X7 Condition_NE *)
  0x9a881208;       (* arm_CSEL X8 X16 X8 Condition_NE *)
  0xa9000e62;       (* arm_STP X2 X3 X19 (Immediate_Offset (iword (&0))) *)
  0xa9011664;       (* arm_STP X4 X5 X19 (Immediate_Offset (iword (&16))) *)
  0xa9021e66;       (* arm_STP X6 X7 X19 (Immediate_Offset (iword (&32))) *)
  0xf9001a68;       (* arm_STR X8 X19 (Immediate_Offset (word 48)) *)
  0xa9400fe2;       (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&0))) *)
  0xa94117e4;       (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&16))) *)
  0xa9421fe6;       (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&32))) *)
  0xf9401be8;       (* arm_LDR X8 SP (Immediate_Offset (word 48)) *)
  0xa9038e62;       (* arm_STP X2 X3 X19 (Immediate_Offset (iword (&56))) *)
  0xa9049664;       (* arm_STP X4 X5 X19 (Immediate_Offset (iword (&72))) *)
  0xa9059e66;       (* arm_STP X6 X7 X19 (Immediate_Offset (iword (&88))) *)
  0xf9003668;       (* arm_STR X8 X19 (Immediate_Offset (word 104)) *)
  0xaa1503e0;       (* arm_MOV X0 X21 *)
  0x910a03ff;       (* arm_ADD SP SP (rvalue (word 640)) *)
  0xa8c17bf5;       (* arm_LDP X21 X30 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0;       (* arm_RET X30 *)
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
  0xd65f03c0;       (* arm_RET X30 *)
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
  0xd65f03c0;       (* arm_RET X30 *)
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xa9bf7bf5;       (* arm_STP X21 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xaa0003f3;       (* arm_MOV X19 X0 *)
  0xaa0103f4;       (* arm_MOV X20 X1 *)
  0xaa0203e1;       (* arm_MOV X1 X2 *)
  0xaa1303e0;       (* arm_MOV X0 X19 *)
  0x97fffeb6;       (* arm_BL (word 268434136) *)
  0xaa1303e1;       (* arm_MOV X1 X19 *)
  0xf1000694;       (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  0x54ffff81;       (* arm_BNE (word 2097136) *)
  0xa8c17bf5;       (* arm_LDP X21 X30 SP (Postimmediate_Offset (iword (&16))) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let EDWARDS448_DECODE_EXEC = ARM_MK_EXEC_RULE edwards448_decode_mc;;

(* ------------------------------------------------------------------------- *)
(* Local subroutines: copies of bignum_mul_p448 and bignum_sqr_p448,         *)
(* whose subroutine theorems apply directly, and the repeated                *)
(* squaring nsqr.                                                            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (edwards448_decode_mc,EDWARDS448_DECODE_EXEC,0x618,
    bignum_mul_p448_mc,BIGNUM_MUL_P448_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `read X2 s`;
    `read(memory :> bytes(read X1 s,8 * 7)) s`;
    `read(memory :> bytes(read X2 s,8 * 7)) s`;
    `pc + 0x618`; `read SP s`; `read X30 s`];;

let LOCAL_SQR_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (edwards448_decode_mc,EDWARDS448_DECODE_EXEC,0xedc,
    bignum_sqr_p448_mc,BIGNUM_SQR_P448_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`;
    `read(memory :> bytes(read X1 s,8 * 7)) s`;
    `pc + 0xedc`; `read SP s`; `read X30 s`];;

let NSQR_WSUB1 = prove
 (`!k i. i < k ==> word_sub (word (k - i)) (word 1):int64 = word (k - (i + 1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `k - (i + 1) = k - i - 1`] THEN
  GEN_REWRITE_TAC RAND_CONV [WORD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> 1 <= k - i`]);;

let LOCAL_NSQR_CORE_CORRECT = time prove
 (`!z k x n pc stackpointer.
        aligned 16 stackpointer /\
        nonoverlapping (word pc,0x1420) (z,8 * 7) /\
        ALL (nonoverlapping (stackpointer,48))
            [(word pc,0x1420); (x,8 * 7); (z,8 * 7)] /\
        1 <= val k
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word(pc + 0x13f4) /\
                  read SP s = word_add stackpointer (word 48) /\
                  C_ARGUMENTS [z; k; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x1414) /\
                  bignum_from_memory (z,7) s = (n EXP (2 EXP val k)) MOD p_448)
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                         X11; X12; X13; X14; X15; X16; X17; X19; X20; X30] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(stackpointer,48)])`,
  X_GEN_TAC `z:int64` THEN W64_GEN_TAC `k:num` THEN
  MAP_EVERY X_GEN_TAC
   [`x:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES;
              ALL; MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS;
              BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_WHILE_PUP_TAC `k:num` `pc + 0x1400` `pc + 0x1410`
   `\i s. (read SP s = word_add stackpointer (word 48) /\
           read X19 s = z /\
           read X20 s = word(k - i) /\
           read X1 s = (if i = 0 then x else z) /\
           read (memory :> bytes((if i = 0 then x else z),8 * 7)) s =
           (if i = 0 then n else (n EXP (2 EXP i)) MOD p_448)) /\
          (read ZF s <=> i = k)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LE_1];

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0];

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--2) THEN
    LOCAL_SQR_TAC 3 THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NSQR_WSUB1; VAL_WORD_EQ; DIMINDEX_64;
                 ARITH_RULE `k < 2 EXP 64 ==> k - j < 2 EXP 64`] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[EXP_ADD; EXP_1; EXP_EXP; ADD_CLAUSES] THEN
    ASM_ARITH_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ARM_SIM_TAC EDWARDS448_DECODE_EXEC [1];

    SUBGOAL_THEN `~(k = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
    ARM_SIM_TAC EDWARDS448_DECODE_EXEC [1]]);;

let LOCAL_NSQR_P448_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word pc,0x1420) (z,8 * 7) /\
        ALL (nonoverlapping (word_sub stackpointer (word 80),80))
            [(word pc,0x1420); (x,8 * 7); (z,8 * 7)] /\
        1 <= val k
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word(pc + 0x13ec) /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; k; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory (z,7) s = (n EXP (2 EXP val k)) MOD p_448)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 7);
                         memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2) EDWARDS448_DECODE_EXEC
    LOCAL_NSQR_CORE_CORRECT `[X19;X20;X21;X30]` 80);;

let LOCAL_NSQR_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (edwards448_decode_mc,EDWARDS448_DECODE_EXEC,0x0,
    edwards448_decode_mc,LOCAL_NSQR_P448_CORRECT)
   [`read X0 s`; `read X1 s`; `read X2 s`;
    `read(memory :> bytes(read X2 s,8 * 7)) s`;
    `pc:num`; `read SP s`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas to express specification and support proof.        *)
(* ------------------------------------------------------------------------- *)

let ed448_encode = new_definition
  `ed448_encode (X,Y) =
        let x = num_of_int(X rem &p_448)
        and y = num_of_int(Y rem &p_448) in
        2 EXP 455 * x MOD 2 + y`;;

let ed448_validencode = new_definition
  `ed448_validencode n <=>
        ?P. P IN group_carrier edwards448_group /\
            ed448_encode P = n`;;

let ed448_decode = new_definition
 `ed448_decode n =
        @P. P IN group_carrier edwards448_group /\
            ed448_encode P = n`;;

let ED448_D_NONSQUARE = prove
 (`~(?b. (b EXP 2 == d_448) (mod p_448))`,
  MP_TAC EDWARDS_NONSINGULAR_448 THEN
  REWRITE_TAC[edwards_nonsingular; INTEGER_MOD_RING_ROOT_EXISTS;
              INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&d_448:int = &0) /\ d_448 < p_448`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; d_448; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    MESON_TAC[]]);;

let EDWARDS448_NONZERO_DENOMINATORS = prove
 (`!y. ~(&p_448 divides &d_448 * y pow 2 - &1)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC ED448_D_NONSQUARE THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `?c:int. (c pow 2 == &d_448) (mod &p_448)` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `(p:int) divides d * y pow 2 - &1 ==> ?c. (y * c == &1) (mod p)`)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    UNDISCH_TAC `&p_448 divides &d_448 * y pow 2 - &1` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_TAC `c:int`)] THEN
  EXISTS_TAC `num_of_int(c rem &p_448)` THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&0:int <= c rem &p_448` ASSUME_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_OF_NUM_EQ; p_448; ARITH_EQ];
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT]] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_EQ]);;

let IN_GROUP_CARRIER_EDWARDS448 = prove
 (`!x y. (x,y) IN group_carrier edwards448_group <=>
         &0 <= x /\ x < &p_448 /\ &0 <= y /\ y < &p_448 /\
         ((&d_448 * y pow 2 - &1) * x pow 2 == y pow 2 - &1) (mod &p_448)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDWARDS448_GROUP] THEN
  REWRITE_TAC[IN] THEN REWRITE_TAC[edwards_curve] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_448; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM p_448; GSYM CONJ_ASSOC] THEN REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[e_448] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);;

let ED448_ENCODE_INJECTIVE = prove
 (`!P Q. P IN group_carrier edwards448_group /\
         Q IN group_carrier edwards448_group
         ==> (ed448_encode P = ed448_encode Q <=> P = Q)`,
  REWRITE_TAC[GSYM INJECTIVE_ON_ALT] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448; IMP_CONJ] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
  X_GEN_TAC `x1:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y1:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `x2:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y2:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `\x. x MOD 2 EXP 455` th) THEN
    MP_TAC(AP_TERM `\x. x DIV 2 EXP 455` th)) THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `!z. z < p_448 ==> z < 2 EXP 455` MP_TAC THENL
   [REWRITE_TAC[p_448] THEN ARITH_TAC; ASM_SIMP_TAC[MOD_LT; DIV_LT]] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_REM_EQ])) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `(a * x pow 2 == a * y pow 2) (mod p)
    ==> (p:int) divides a * ((x - y) * (x + y))`)) THEN
  SIMP_TAC[PRIME_INT_DIVPROD_EQ; PRIME_P448] THEN
  REWRITE_TAC[EDWARDS448_NONZERO_DENOMINATORS] THEN
  REWRITE_TAC[GSYM INT_CONG; GSYM num_congruent; CONG] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_divides] THEN
  DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP (NUMBER_RULE
   `p divides x + y
    ==> !q:num. q divides x + y /\ coprime(p,q) ==> p * q divides x + y`)) THEN
  REWRITE_TAC[DIVIDES_2; COPRIME_2; EVEN_ADD] THEN
  ASM_REWRITE_TAC[EVEN_MOD] THEN ANTS_TAC THENL
   [REWRITE_TAC[p_448; ARITH_EVEN; ARITH_ODD];
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE)] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

(* The candidate square root of u / v as in RFC 8032 section 5.2.3          *)

let ED448_DECODE_ROOT = prove
 (`!u v w x e.
        p_448 - 1 = 2 * (2 * e + 1) /\
        (w == u EXP 5 * v EXP 3) (mod p_448) /\
        (x == u EXP 3 * v * w EXP e) (mod p_448)
        ==> ((?X. (v * X EXP 2 == u) (mod p_448)) <=>
             (v * x EXP 2 == u) (mod p_448))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `X:num`); MESON_TAC[]] THEN
  ASM_CASES_TAC `p_448 divides u` THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x == u EXP 3 * v * w EXP e) (mod p_448)`; `p_448 divides u`] THEN
    SPEC_TAC(`w EXP e`,`W:num`) THEN SPEC_TAC(`p_448`,`p:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(v EXP 4 * X EXP 5,p_448)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LMUL; COPRIME_LEXP; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (NUMBER_RULE
     `(v * X EXP 2 == u) (mod p)
      ==> (p divides v ==> p divides u) /\ (p divides X ==> p divides u)`)) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v EXP 4 * X EXP 5`; `p_448`] FERMAT_LITTLE_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_P448] THEN
  SUBGOAL_THEN `(w == (v EXP 4 * X EXP 5) EXP 2) (mod p_448)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(v * X EXP 2 == u) (mod p_448)`;
      `(w == u EXP 5 * v EXP 3) (mod p_448)`] THEN
    SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL [`p_448`; `2 * e + 1`] CONG_EXP)) THEN
  REWRITE_TAC[EXP_EXP] THEN REWRITE_TAC[GSYM(ASSUME
   `p_448 - 1 = 2 * (2 * e + 1)`)] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP CONG_TRANS) THEN
  REWRITE_TAC[EXP_ADD; EXP_1; ONCE_REWRITE_RULE[MULT_SYM] (GSYM EXP_EXP)] THEN
  UNDISCH_TAC `(w == u EXP 5 * v EXP 3) (mod p_448)` THEN
  UNDISCH_TAC `(x == u EXP 3 * v * w EXP e) (mod p_448)` THEN
  SPEC_TAC(`w EXP e`,`W:num`) THEN SPEC_TAC(`p_448`,`p:num`) THEN
  CONV_TAC NUMBER_RULE);;

let ED448_V_COPRIME = prove
 (`!y. coprime(d_448 * y EXP 2 + (p_448 - 1),p_448)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P448] THEN
  MP_TAC(SPEC `&y:int` EDWARDS448_NONZERO_DENOMINATORS) THEN
  REWRITE_TAC[CONTRAPOS_THM; num_divides; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&(p_448 - 1):int = &p_448 - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    CONV_TAC INTEGER_RULE]);;

let IN_GROUP_CARRIER_EDWARDS448_NUM = prove
 (`!X y. (&X,&y) IN group_carrier edwards448_group <=>
         X < p_448 /\ y < p_448 /\
         ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 == y EXP 2 + (p_448 - 1))
         (mod p_448)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; LE_0] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `&(p_448 - 1):int = &p_448 - &1` SUBST1_TAC THENL
   [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    REPEAT AP_TERM_TAC THEN CONV_TAC INTEGER_RULE]);;

let DIVIDES_LT_2 = prove
 (`!p n. p divides n /\ n < 2 * p ==> n = 0 \/ n = p`,
  REWRITE_TAC[IMP_CONJ; divides; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`; `q:num`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_CASES_TAC `q = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_TAC THEN SUBGOAL_THEN `p * 2 <= p * q` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let ED448_DECODE_LEMMA = prove
 (`!b y x.
        b < 2 /\ y < 2 EXP 455 /\
        (y < p_448
         ==> x < p_448 /\
             ((?X. ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 ==
                    y EXP 2 + (p_448 - 1)) (mod p_448)) <=>
              ((d_448 * y EXP 2 + (p_448 - 1)) * x EXP 2 ==
               y EXP 2 + (p_448 - 1)) (mod p_448)))
        ==> (ed448_validencode (2 EXP 455 * b + y) <=>
             y < p_448 /\
             ((d_448 * y EXP 2 + (p_448 - 1)) * x EXP 2 ==
              y EXP 2 + (p_448 - 1)) (mod p_448) /\
             ~(x = 0 /\ b = 1)) /\
            (ed448_validencode (2 EXP 455 * b + y)
             ==> ed448_decode (2 EXP 455 * b + y) =
                 (&(if x MOD 2 = b then x else p_448 - x),&y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `y:num` ED448_V_COPRIME) THEN
  ABBREV_TAC `V = d_448 * y EXP 2 + (p_448 - 1)` THEN
  ABBREV_TAC `U = y EXP 2 + (p_448 - 1)` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier edwards448_group /\
        ed448_encode P = 2 EXP 455 * b + y <=>
        ?X. P = (&X,&y) /\ X < p_448 /\ y < p_448 /\
            (V * X EXP 2 == U) (mod p_448) /\ X MOD 2 = b`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
      REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MAP_EVERY UNDISCH_TAC [`&0:int <= X`; `&0:int <= Y`] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `y0:num` SUBST_ALL_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `x0:num` THEN
      UNDISCH_TAC `ed448_encode (&x0,&y0) = 2 EXP 455 * b + y` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_CLAUSES]) THEN
      ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM;
                   LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `y0 < 2 EXP 455` ASSUME_TAC THENL
       [UNDISCH_TAC `y0 < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(AP_TERM `\x. x MOD 2 EXP 455` th) THEN
        MP_TAC(AP_TERM `\x. x DIV 2 EXP 455` th)) THEN
      SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
      ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES] THEN
      DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
        [IN_GROUP_CARRIER_EDWARDS448_NUM]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x0:num` MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[IN_GROUP_CARRIER_EDWARDS448_NUM] THEN
      ASM_SIMP_TAC[ed448_encode; INT_OF_NUM_REM; MOD_LT; NUM_OF_INT_OF_NUM;
                   LET_DEF; LET_END_DEF]];
    ALL_TAC] THEN
  ASM_CASES_TAC `y < p_448` THENL
   [ALL_TAC; ASM_REWRITE_TAC[ed448_validencode]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(V * x EXP 2 == U) (mod p_448)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[ed448_validencode] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `!X. X < p_448 /\ (V * X EXP 2 == U) (mod p_448) <=>
        X = x \/ X = p_448 - x /\ ~(x = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:num` THEN
    SUBGOAL_THEN `x + (p_448 - x) = p_448` MP_TAC THENL
     [UNDISCH_TAC `x < p_448` THEN ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `k = p_448 - x` THEN DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `p_448 divides (X + x) * (X + k)` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(V * X EXP 2 == U) (mod p_448)`; `(V * x EXP 2 == U) (mod p_448)`;
          `coprime(V,p_448)`; `x + k = p_448`] THEN
        SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `X + x < 2 * p_448 /\ X + k < 2 * p_448`
      STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_P448] THEN
      DISCH_THEN(DISJ_CASES_THEN
       (MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] DIVIDES_LT_2))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(V * x EXP 2 == U) (mod p_448)` THEN
      UNDISCH_TAC `x + k = p_448` THEN
      SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p_448 - x) MOD 2 = b <=> ~(x MOD 2 = b)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ODD p_448 /\ ~EVEN p_448` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `b = 0 \/ b = 1` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[GSYM EVEN_MOD; GSYM ODD_MOD] THEN
    ASM_SIMP_TAC[EVEN_SUB; ODD_SUB; ARITH_RULE `x < p ==> ~(p <= x)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier edwards448_group /\
        ed448_encode P = 2 EXP 455 * b + y <=>
        ~(x = 0 /\ b = 1) /\
        P = (&(if x MOD 2 = b then x else p_448 - x),&y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:int#int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `a /\ b /\ c /\ d <=> (b /\ c) /\ a /\ d`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; GSYM CONJ_ASSOC] THEN
    REWRITE_TAC[UNWIND_THM2] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 MOD 2 = b <=> ~(b = 1)` ASSUME_TAC THENL
     [REWRITE_TAC[MOD_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `x = 0` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ed448_validencode; ed448_decode] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `x = 0 /\ b = 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXISTS_REFL; SELECT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Correctness proof. The first segment reads the input and                  *)
(* checks it is in range, the second computes the square root                *)
(* and the final result.                                                     *)
(* ------------------------------------------------------------------------- *)

let DECODE_SEG1 = time prove
 (`!z c n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,768))
            [(word pc,0x1420); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1420) (z,8 * 14)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = word_add stackpointer (word 128) /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word (pc + 0x218) /\
                  read SP s = word_add stackpointer (word 128) /\
                  read X19 s = z /\
                  read X20 s = word(n DIV 2 EXP 455) /\
                  read (memory :> bytes(word_add stackpointer (word 128),8 * 7))
                       s = n MOD 2 EXP 448 /\
                  read X21 s = word(bitval(p_448 <= n MOD 2 EXP 455)))
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X30] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,768)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  BYTES_DIGITIZE_TAC "c_" `read (memory :> bytes (c,57)) s0` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--17) THEN
  REABBREV_TAC `n_0 = read X2 s17` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (18--33) THEN
  REABBREV_TAC `n_1 = read X3 s33` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (34--49) THEN
  REABBREV_TAC `n_2 = read X4 s49` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (50--65) THEN
  REABBREV_TAC `n_3 = read X5 s65` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (66--81) THEN
  REABBREV_TAC `n_4 = read X6 s81` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (82--97) THEN
  REABBREV_TAC `n_5 = read X7 s97` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (98--113) THEN
  REABBREV_TAC `n_6 = read X8 s113` THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC (118--124) (114--131) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s131" THEN
  SUBGOAL_THEN
   `n = bignum_of_wordlist [n_0;n_1;n_2;n_3;n_4;n_5;n_6] +
        2 EXP 448 * val(c_56:byte)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC
     ["n_0";"n_1";"n_2";"n_3";"n_4";"n_5";"n_6";"n"] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s124 <=>
    p_448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6]`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `p_448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6] <=>
      2 EXP 448 <= bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6] +
                   2 EXP 224 + 1`
    SUBST1_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `n:num`)) THEN
  SUBGOAL_THEN
   `word_ushr (word_zx (word_zx (c_56:byte):int32):int64) 7 =
    word(val c_56 DIV 2 EXP 7) /\
    val(word_sub (word_and (word_zx (word_zx c_56:int32):int64) (word 127))
                 (word 0)) = val c_56 MOD 2 EXP 7`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
  ABBREV_TAC `L = bignum_of_wordlist [n_0; n_1; n_2; n_3; n_4; n_5; n_6]` THEN
  SUBGOAL_THEN `L < 2 EXP 448` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN BOUNDER_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `c_56:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  SPEC_TAC(`val(c_56:byte)`,`b:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(L + 2 EXP 448 * b) DIV 2 EXP 455 = b DIV 2 EXP 7 /\
    (L + 2 EXP 448 * b) MOD 2 EXP 455 = L + 2 EXP 448 * b MOD 2 EXP 7`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN
    MP_TAC(SPECL [`b:num`; `2 EXP 7`] DIVISION) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(L + 2 EXP 448 * b) MOD 2 EXP 448 = L` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `b MOD 2 EXP 7 = 0` THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; COND_SWAP; GSYM WORD_BITVAL] THEN
  SUBGOAL_THEN `p_448 <= L + 2 EXP 448 * b MOD 2 EXP 7`
   (fun th -> REWRITE_TAC[th; BITVAL_CLAUSES]) THEN
  UNDISCH_TAC `~(b MOD 2 EXP 7 = 0)` THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

let MINUS_ONE_MOD_LEMMA = prove
 (`!a r. a < p_448 /\ &r:real = &a - &1 + (if a < 1 then &p_448 else &0)
         ==> r = (a + (p_448 - 1)) MOD p_448`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_ARITH `x:real = y - &1 + z <=> x + &1 = y + z`] THEN
  REWRITE_TAC[REAL_OF_NUM_CLAUSES; ADD_CLAUSES] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THENL
   [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[p_448] THEN ARITH_TAC);;

let DECODE_COND_BITVAL_1 = prove
 (`!c q. (if c then word(bitval q) else word 1):int64 = word(bitval(~c \/ q))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]);;

let DECODE_COND_BITVAL_0 = prove
 (`!c q. (if c then word(bitval q) else word 0):int64 = word(bitval(c /\ q))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]);;

let POWNORM_CONV =
  let th1 = MESON[EXP; MULT_SYM] `!x n. x EXP n * x = x EXP SUC n`
  and th2 = MESON[EXP; MULT_SYM] `!x n. x * x EXP n = x EXP SUC n` in
  DEPTH_CONV WORD_NUM_RED_CONV THENC
  MOD_DOWN_CONV THENC
  REWRITE_CONV[EXP_EXP; GSYM EXP_ADD; th1; th2] THENC
  NUM_REDUCE_CONV;;

let POWNORM_TAC n =
  let sv = mk_var("s"^string_of_int n,`:armstate`) in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && free_in `w:num` (rand c) && free_in sv (lhand c) &&
       not (is_var (rand c))
    then CONV_RULE(RAND_CONV POWNORM_CONV) th else th);;

let DECODE_CHAIN_TAC =
  let calls = ["sqr",91; "mul",96; "sqr",100; "mul",105; "nsqr",110;
               "mul",115; "nsqr",120; "mul",125; "nsqr",130; "mul",135;
               "nsqr",140; "mul",145; "nsqr",150; "mul",155; "nsqr",160;
               "mul",165; "nsqr",170; "mul",175; "nsqr",180; "mul",185;
               "sqr",189; "mul",194; "nsqr",199; "mul",204] in
  let rec mk prev l =
    match l with
      [] -> ALL_TAC
    | (k,n)::t ->
        let ctac = if k = "sqr" then LOCAL_SQR_TAC n
                   else if k = "mul" then LOCAL_MUL_TAC n
                   else LOCAL_NSQR_TAC n in
        ARM_STEPS_TAC EDWARDS448_DECODE_EXEC ((prev+1)--(n-1)) THEN
        ctac THEN POWNORM_TAC n THEN mk n t in
  mk 87 calls;;

let DECODE_SEG2 = time prove
 (`!z c n pc stackpointer y b yl.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,768))
            [(word pc,0x1420); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1420) (z,8 * 14) /\
        n < 2 EXP 456 /\
        n MOD 2 EXP 455 = y /\ n DIV 2 EXP 455 = b /\ n MOD 2 EXP 448 = yl
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word(pc + 0x218) /\
                  read SP s = word_add stackpointer (word 128) /\
                  read X19 s = z /\
                  read X20 s = word b /\
                  read (memory :> bytes(word_add stackpointer (word 128),8 * 7))
                       s = yl /\
                  read X21 s = word(bitval(p_448 <= y)))
             (\s. read PC s = word (pc + 0x608) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X30] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,768)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`;
    `y:num`; `b:num`; `yl:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** v = d * y^2 - 1 and u = y^2 - 1 ***)

  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--3) THEN LOCAL_SQR_TAC 4 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (5--15) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 448),8 * 7)) s15 = d_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[bignum_of_wordlist; d_448] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV);
    ALL_TAC] THEN
  LOCAL_MUL_TAC 16 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN

  ABBREV_TAC `vv = (d_448 * yl EXP 2) MOD p_448` THEN
  SUBGOAL_THEN `vv < p_448` ASSUME_TAC THENL
   [EXPAND_TAC "vv" THEN REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ]; ALL_TAC] THEN
  BIGNUM_LDIGITIZE_TAC "v_"
   `read (memory :> bytes (word_add stackpointer (word 256),8 * 7)) s16` THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC (22--28) (17--28) THEN
  SUBGOAL_THEN `carry_s28 <=> vv < 1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [v_0; v_1; v_2; v_3; v_4; v_5; v_6] = vv`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC (30--36) (29--40) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 256),8 * 7)) s40 =
    (vv + (p_448 - 1)) MOD p_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINUS_ONE_MOD_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `vv < p_448` THEN COND_CASES_TAC THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_448] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ABBREV_TAC `bb <=> vv < 1` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [v_0; v_1; v_2; v_3; v_4; v_5; v_6] = vv`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  ABBREV_TAC `uu = yl EXP 2 MOD p_448` THEN
  SUBGOAL_THEN `uu < p_448` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ]; ALL_TAC] THEN
  BIGNUM_LDIGITIZE_TAC "u_"
   `read (memory :> bytes (word_add stackpointer (word 320),8 * 7)) s40` THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC (46--52) (41--52) THEN
  SUBGOAL_THEN `carry_s52 <=> uu < 1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [u_0; u_1; u_2; u_3; u_4; u_5; u_6] = uu`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC (54--60) (53--64) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 7)) s64 =
    (uu + (p_448 - 1)) MOD p_448`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MINUS_ONE_MOD_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `uu < p_448` THEN COND_CASES_TAC THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_448] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ABBREV_TAC `bb <=> uu < 1` THEN
    REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [u_0; u_1; u_2; u_3; u_4; u_5; u_6] = uu`)] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The modular exponentiation to get the candidate root x ***)

  ABBREV_TAC `u = (uu + (p_448 - 1)) MOD p_448` THEN
  ABBREV_TAC `v = (vv + (p_448 - 1)) MOD p_448` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (65--68) THEN LOCAL_MUL_TAC 69 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (70--72) THEN LOCAL_SQR_TAC 73 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (74--77) THEN LOCAL_MUL_TAC 78 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (79--81) THEN LOCAL_SQR_TAC 82 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (83--86) THEN LOCAL_MUL_TAC 87 THEN
  RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  REABBREV_TAC
   `w = read (memory :> bytes (word_add stackpointer (word 576),8 * 7))
            s87` THEN
  DECODE_CHAIN_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [SYM(NUM_REDUCE_CONV `2 EXP 446 - 2 EXP 222 - 1`)]) THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (205--208) THEN
  LOCAL_MUL_TAC 209 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  REABBREV_TAC
   `x = read (memory :> bytes (word_add stackpointer (word 384),8 * 7))
            s209` THEN

  (*** Checking v * x^2 = u and x = 0 to get the error indication ***)

  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (210--212) THEN
  LOCAL_SQR_TAC 213 THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (214--217) THEN
  LOCAL_MUL_TAC 218 THEN RULE_ASSUM_TAC(CONV_RULE MOD_DOWN_CONV) THEN
  BIGNUM_LDIGITIZE_TAC "t_"
   `read (memory :> bytes (word_add stackpointer (word 320),8 * 7)) s218` THEN
  BIGNUM_LDIGITIZE_TAC "uw_"
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 7)) s218` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (219--241) THEN
  BIGNUM_LDIGITIZE_TAC "x_"
   `read (memory :> bytes (word_add stackpointer (word 384),8 * 7)) s241` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (242--254) THEN
  SUBGOAL_THEN
   `(v * x EXP 2) MOD p_448 = u <=>
    (t_0:int64) = sum_s54 /\ (t_1:int64) = sum_s55 /\
    (t_2:int64) = sum_s56 /\ (t_3:int64) = sum_s57 /\
    (t_4:int64) = sum_s58 /\ (t_5:int64) = sum_s59 /\ (t_6:int64) = sum_s60`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [t_0:int64; t_1; t_2; t_3; t_4; t_5; t_6] =
      (v * x EXP 2) MOD p_448`);
                GSYM(ASSUME
     `bignum_of_wordlist [uw_0:int64; uw_1; uw_2; uw_3; uw_4; uw_5; uw_6] =
      u`)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x = 0 <=>
    (x_0:int64) = word 0 /\ (x_1:int64) = word 0 /\ (x_2:int64) = word 0 /\
    (x_3:int64) = word 0 /\ (x_4:int64) = word 0 /\ (x_5:int64) = word 0 /\
    (x_6:int64) = word 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME
     `bignum_of_wordlist [x_0:int64; x_1; x_2; x_3; x_4; x_5; x_6] = x`)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X21 s254`)) THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_0; WORD_OR_EQ_0; WORD_XOR_EQ_0;
              GSYM CONJ_ASSOC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `x = 0`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `(v * x EXP 2) MOD p_448 = u`)) THEN
  DISCH_TAC THEN

  (*** The parity test and computation of p_448 - x ***)

  SUBGOAL_THEN `b < 2` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN UNDISCH_TAC `n < 2 EXP 456` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x < p_448` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rand c = `x:num` &&
         (try fst(dest_const(fst(strip_comb(lhand c)))) = "MOD"
          with Failure _ -> false)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ];
    ALL_TAC] THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (255--256) THEN
  SUBGOAL_THEN
   `word_xor (word_and x_0 (word 1)) (word b):int64 =
    word(bitval(~(x MOD 2 = b)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_AND_1_BITVAL; BIT_LSB; MOD_2_CASES] THEN
    EXPAND_TAC "x" THEN
    REWRITE_TAC[bignum_of_wordlist; EVEN_MULT; EVEN_ADD; EVEN_EXP] THEN
    CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `b < 2` THEN
    SPEC_TAC(`b:num`,`b:num`) THEN REWRITE_TAC[GSYM NOT_ODD; COND_SWAP] THEN
    CONV_TAC EXPAND_CASES_CONV THEN COND_CASES_TAC THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV);
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS448_DECODE_EXEC [258;259;260;262;263;264;265]
   (257--265) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s258; sum_s259; sum_s260; sum_s262;
                        sum_s263; sum_s264; sum_s265] = p_448 - x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 448` THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN EXPAND_TAC "x" THEN
    REWRITE_TAC[p_448; GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final selection, copying of y and return ***)

  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add stackpointer (word 128),8 * 7)) s265` THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (266--286) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_pair_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[WORD_RULE `word(8 * 7) = word 56`] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_0; WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[COND_SWAP; TAUT `(if p then T else q) <=> p \/ q`] THEN
  DISCARD_STATE_TAC "s286" THEN

  (*** The final mathematics ***)

  SUBGOAL_THEN `word b:int64 = word(bitval(b = 1))` SUBST1_TAC THENL
   [AP_TERM_TAC THEN UNDISCH_TAC `b < 2` THEN SPEC_TAC(`b:num`,`b:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[DECODE_COND_BITVAL_1; DECODE_COND_BITVAL_0;
              WORD_OR_CONDITIONS; WORD_BITVAL_EQ_0; NOT_CLAUSES] THEN
  REWRITE_TAC[MESON[]
   `[if p then x else y] = if p then [x] else [y]`] THEN
  REWRITE_TAC[MESON[]
   `CONS (if p then x else y) (if p then u else v) =
    if p then CONS x u else CONS y v`] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN ASM_REWRITE_TAC[] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`bignum_of_wordlist l = n`] THEN
  SUBGOAL_THEN `n = 2 EXP 455 * b + y` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "y"] THEN REWRITE_TAC[DIVISION_SIMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `y < 2 EXP 455` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `y < p_448` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`b:num`; `y:num`; `x:num`] ED448_DECODE_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `yl:num = y` SUBST_ALL_TAC THENL
   [TRANS_TAC EQ_TRANS `y MOD 2 EXP 448` THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["yl"; "y"] THEN
      REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `y < p_448` THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. (v * X EXP 2 == u) (mod p_448) <=>
        ((d_448 * y EXP 2 + (p_448 - 1)) * X EXP 2 ==
         y EXP 2 + (p_448 - 1)) (mod p_448)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(v == d_448 * y EXP 2 + (p_448 - 1)) (mod p_448) /\
      (u == y EXP 2 + (p_448 - 1)) (mod p_448)`
    MP_TAC THENL
     [MAP_EVERY EXPAND_TAC ["v"; "u"; "vv"; "uu"] THEN
      REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[];
      SPEC_TAC(`d_448 * y EXP 2 + (p_448 - 1)`,`V:num`) THEN
      SPEC_TAC(`y EXP 2 + (p_448 - 1)`,`U:num`) THEN
      SPEC_TAC(`p_448`,`p:num`) THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v * x EXP 2) MOD p_448 = u <=> (v * x EXP 2 == u) (mod p_448)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONG] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[MOD_LT_EQ; p_448; ARITH_EQ];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`u:num`; `v:num`; `w:num`; `x:num`;
                `2 EXP 446 - 2 EXP 222 - 1`] ED448_DECODE_ROOT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV;
      EXPAND_TAC "w" THEN REWRITE_TAC[CONG; MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_RING;
      EXPAND_TAC "x" THEN REWRITE_TAC[CONG; MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SPEC_TAC(`w EXP (2 EXP 446 - 2 EXP 222 - 1)`,`W:num`) THEN
      CONV_TAC NUM_RING];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`b:num`; `y:num`; `x:num`] ED448_DECODE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_iff(concl th) &&
       lhand(concl th) = `ed448_validencode (2 EXP 455 * b + y)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    CONV_TAC TAUT;
    STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(if x MOD 2 = b then x else p_448 - x) < p_448`
  ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(x MOD 2 = b)`; `~(x = 0 /\ b = 1)`; `b < 2`; `x < p_448`] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ASM_SIMP_TAC[paired; modular_encode; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM;
                 MOD_LT]]);;

let DECODE_RANGE_LEMMA = prove
 (`!n. n < 2 EXP 456 \/ !s c. ~(read (memory :> bytes(c,57)) s = n)`,
  GEN_TAC THEN ASM_CASES_TAC `n < 2 EXP 456` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`c:int64`; `57`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let EDWARDS448_DECODE_CORRECT = time prove
 (`!z c n pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,768))
            [(word pc,0x1420); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1420) (z,8 * 14)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word(pc + 0xc) /\
                  read SP s = word_add stackpointer (word 128) /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read PC s = word (pc + 0x608) /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15; X16; X17; X19; X20; X21; X30] ,,
              MAYCHANGE MODIFIABLE_SIMD_REGS ,,
              MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                         memory :> bytes(stackpointer,768)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `n:num`; `pc:num`; `stackpointer:int64`] THEN
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
   (fun th -> REWRITE_TAC[th; ENSURES_TRIVIAL] THEN NO_TAC)
   (SPEC `n:num` DECODE_RANGE_LEMMA) THEN
  REWRITE_TAC[MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS;
              SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x218`
   `\s. read SP s = word_add stackpointer (word 128) /\
        read X19 s = z /\
        read X20 s = word(n DIV 2 EXP 455) /\
        read (memory :> bytes(word_add stackpointer (word 128),8 * 7)) s =
        n MOD 2 EXP 448 /\
        read X21 s = word(bitval(p_448 <= n MOD 2 EXP 455))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE
     [MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS]
     DECODE_SEG1) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REWRITE_RULE
     [MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS]
     DECODE_SEG2) THEN
    EXISTS_TAC `c:int64` THEN ASM_REWRITE_TAC[]]);;

let EDWARDS448_DECODE_SUBROUTINE_CORRECT = time prove
 (`!z c n pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 800),800))
            [(word pc,0x1420); (z,8 * 14); (c,57)] /\
        nonoverlapping (word pc,0x1420) (z,8 * 14)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; c] s /\
                  read (memory :> bytes(c,57)) s = n)
             (\s. read PC s = returnaddress /\
                  C_RETURN s = word(bitval(~ed448_validencode n)) /\
                  (ed448_validencode n
                   ==> bignum_pair_from_memory(z,7) s =
                       paired (modular_encode (448,p_448))
                              (ed448_decode n)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(z,8 * 14);
                       memory :> bytes(word_sub stackpointer (word 800),800)])`,
  ARM_ADD_RETURN_STACK_TAC EDWARDS448_DECODE_EXEC
    EDWARDS448_DECODE_CORRECT `[X19;X20;X21;X30]` 800);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let LOCAL_NSQR_CORE_SAFE = time prove
 (`exists f_events.
       forall e z k x pc stackpointer.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,0x1420) (z,8 * 7) /\
           ALL (nonoverlapping (stackpointer,48))
               [(word pc,0x1420); (x,8 * 7); (z,8 * 7)] /\
           1 <= val k
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                    read PC s = word (pc + 0x13f4) /\
                    read SP s = word_add stackpointer (word 48) /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x1414) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z k pc stackpointer /\
                         memaccess_inbounds e2
                          [x,56; z,56; stackpointer,48]
                          [z,56; stackpointer,48]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20; X30] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                           memory :> bytes(stackpointer,48)])`,
  let nsqr_ev =
    [`x:int64`; `z:int64`; `k:int64`; `pc:num`; `stackpointer:int64`;
     `i:num`;
     `f_ev_loop:int64->int64->int64->num->int64->num->(uarch_event)list`;
     `f_ev_loop_pre:int64->int64->int64->num->int64->(uarch_event)list`;
     `f_ev_loop_post:int64->int64->int64->num->int64->(uarch_event)list`] in
  let LOCAL_SQR_SAFETY_TAC (assump_name:string) (n:int) =
    REMOVE_THEN assump_name (fun safety_th ->
      ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
          (edwards448_decode_mc,EDWARDS448_DECODE_EXEC,0xedc,
           bignum_sqr_p448_mc,safety_th)
          [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `pc + 0xedc`;
           `read SP s`; `read X30 s`] n
      THENL [EXISTS_E2_TAC(ref nsqr_ev); LABEL_TAC assump_name safety_th]) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    BIGNUM_SQR_P448_SUBROUTINE_SAFE "H_SQR" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (k:int64) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_loop_post x z k pc stackpointer)
        (APPEND
          (ENUMERATEL (val k) (f_ev_loop x z k pc stackpointer))
            (f_ev_loop_pre x z k pc stackpointer))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MODIFIABLE_SIMD_REGS;
              MODIFIABLE_UPPER_SIMD_REGS] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `val (k:int64)` `pc + 0x1400` `pc + 0x1414`
   `\i s. read SP s = word_add stackpointer (word 48) /\
          read X19 s = z /\
          read X20 s = word(val (k:int64) - i) /\
          read X1 s = (if i = 0 then x else z)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0; WORD_VAL] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ABBREV_TAC `xin:int64 = if i = 0 then x else z` THEN
    SUBGOAL_THEN
     `nonoverlapping_modulo (2 EXP 64) (val (stackpointer:int64),48)
                                       (val (xin:int64),8 * 7)`
    ASSUME_TAC THENL
     [EXPAND_TAC "xin" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--2) THEN
    LOCAL_SQR_SAFETY_TAC "H_SQR" 3 THEN
    ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (4--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[NSQR_WSUB1] THEN
    SUBGOAL_THEN `val(word(val(k:int64) - (i + 1)):int64) = val k - (i + 1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      MP_TAC(ISPEC `k:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `~(k - (i + 1) = 0) <=> i + 1 < k`] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `xin:int64`)) THEN
    SAFE_META_EXISTS_TAC allowed_vars_e THEN
    CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
    CONJ_TAC THENL
     [PURE_REWRITE_TAC[APPEND_NIL; CONJUNCT1 APPEND] THEN
      REWRITE_TAC[APPEND_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [ENUMERATEL_ADD1] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN UNIFY_F_EVENTS_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THEN
    FIRST_ASSUM(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC]);;

let LOCAL_NSQR_P448_SAFE = time prove
 (`exists f_events.
       forall e z k x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,0x1420) (z,8 * 7) /\
           ALL (nonoverlapping (word_sub stackpointer (word 80),80))
               [(word pc,0x1420); (x,8 * 7); (z,8 * 7)] /\
           1 <= val k
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                    read PC s = word (pc + 0x13ec) /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z k pc
                               (word_sub stackpointer (word 80))
                               returnaddress /\
                         memaccess_inbounds e2
                          [x,56; z,56; word_sub stackpointer (word 80),80]
                          [z,56; word_sub stackpointer (word 80),80]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(z,8 * 7);
                       memory :> bytes(word_sub stackpointer (word 80),80)])`,
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(2,2) EDWARDS448_DECODE_EXEC
    LOCAL_NSQR_CORE_SAFE `[X19;X20;X21;X30]` 80 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let DECODE_SAFETY_TAC off submc insts (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (edwards448_decode_mc,EDWARDS448_DECODE_EXEC,off,submc,
         safety_th)
        (`e:(uarch_event)list` :: insts) n THENL
     [EXISTS_E2_TAC(ref
        [`c:int64`; `z:int64`; `pc:num`; `stackpointer:int64`]);
      LABEL_TAC assump_name safety_th]);;

let LOCAL_MUL_SAFETY_TAC = DECODE_SAFETY_TAC 0x618 bignum_mul_p448_mc
  [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x618`;
   `read SP s`; `read X30 s`] "H_MUL";;

let LOCAL_SQR_SAFETY_TAC = DECODE_SAFETY_TAC 0xedc bignum_sqr_p448_mc
  [`read X0 s`; `read X1 s`; `pc + 0xedc`; `read SP s`; `read X30 s`]
  "H_SQR";;

let LOCAL_NSQR_SAFETY_TAC = DECODE_SAFETY_TAC 0x0 edwards448_decode_mc
  [`read X0 s`; `read X1 s`; `read X2 s`; `pc:num`;
   `read SP s`; `read X30 s`] "H_NSQR";;

let DECODE_SAFE_CHAIN_TAC =
  let calls = ["sqr",135; "mul",147; "mul",200; "sqr",204; "mul",209;
               "sqr",213; "mul",218; "sqr",222; "mul",227; "sqr",231;
               "mul",236; "nsqr",241; "mul",246; "nsqr",251; "mul",256;
               "nsqr",261; "mul",266; "nsqr",271; "mul",276; "nsqr",281;
               "mul",286; "nsqr",291; "mul",296; "nsqr",301; "mul",306;
               "nsqr",311; "mul",316; "sqr",320; "mul",325; "nsqr",330;
               "mul",335; "mul",340; "sqr",344; "mul",349] in
  let rec mk prev l =
    match l with
      [] -> ALL_TAC
    | (k,n)::t ->
        let ctac = if k = "sqr" then LOCAL_SQR_SAFETY_TAC n
                   else if k = "mul" then LOCAL_MUL_SAFETY_TAC n
                   else LOCAL_NSQR_SAFETY_TAC n in
        ARM_STEPS_TAC EDWARDS448_DECODE_EXEC ((prev+1)--(n-1)) THEN
        ctac THEN mk n t in
  mk 131 calls;;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "edwards448_decode" subroutine_signatures)
    EDWARDS448_DECODE_CORRECT
    EDWARDS448_DECODE_EXEC;;

let EDWARDS448_DECODE_SAFE = time prove
 (`exists f_events.
       forall e z c pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,768))
               [(word pc,0x1420); (z,8 * 14); (c,57)] /\
           nonoverlapping (word pc,0x1420) (z,8 * 14)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                    read PC s = word (pc + 0xc) /\
                    read SP s = word_add stackpointer (word 128) /\
                    C_ARGUMENTS [z; c] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x608) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events c z pc stackpointer /\
                         memaccess_inbounds e2
                          [c,57; z,112; stackpointer,768]
                          [z,112; stackpointer,768]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20; X21;
                           X30] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE MODIFIABLE_UPPER_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(z,8 * 14);
                           memory :> bytes(stackpointer,768)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    BIGNUM_MUL_P448_SUBROUTINE_SAFE "H_MUL" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    BIGNUM_SQR_P448_SUBROUTINE_SAFE "H_SQR" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_NSQR_P448_SAFE "H_NSQR" THEN
  META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; SOME_FLAGS;
              MODIFIABLE_SIMD_REGS; MODIFIABLE_UPPER_SIMD_REGS] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (1--131) THEN
  DECODE_SAFE_CHAIN_TAC THEN
  ARM_STEPS_TAC EDWARDS448_DECODE_EXEC (350--417) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "edwards448_decode" subroutine_signatures)
    EDWARDS448_DECODE_SUBROUTINE_CORRECT
    EDWARDS448_DECODE_EXEC;;

let EDWARDS448_DECODE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 800),800))
               [(word pc,0x1420); (z,8 * 14); (c,57)] /\
           nonoverlapping (word pc,0x1420) (z,8 * 14)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) edwards448_decode_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; c] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events c z pc (word_sub stackpointer (word 800))
                                       returnaddress /\
                         memaccess_inbounds e2
                          [c,57; z,112; word_sub stackpointer (word 800),800]
                          [z,112; word_sub stackpointer (word 800),800]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(z,8 * 14);
                       memory :> bytes(word_sub stackpointer (word 800),800)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC EDWARDS448_DECODE_EXEC
    EDWARDS448_DECODE_SAFE `[X19;X20;X21;X30]` 800 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
