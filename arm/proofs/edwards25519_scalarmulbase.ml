(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Basepoint scalar multiplication for edwards25519.                         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/bignum_inv_p25519.ml";;
needs "common/ecencoding.ml";;

do_list hide_constant ["X1";"X2";"X3";"X4";"X5"];;
needs "EC/edwards25519.ml";;
needs "EC/exprojective.ml";;
do_list unhide_constant ["X1";"X2";"X3";"X4";"X5"];;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The code, and also the data table from the .rodata section.               *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf  "arm/curve25519/edwards25519_scalarmulbase.o";;
 ****)

let edwards25519_scalarmulbase_mc,const_data_list =
  define_assert_relocs_from_elf
    ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "edwards25519_scalarmulbase_constant"
      | "_edwards25519_scalarmulbase_constant"
        -> "edwards25519_scalarmulbase_constant_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "edwards25519_scalarmulbase_mc"
    "arm/curve25519/edwards25519_scalarmulbase.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10703ff;         (* arm_SUB SP SP (rvalue (word 448)) *)
  w 0xaa0003f7;         (* arm_MOV X23 X0 *)
  w 0xa9402c2a;         (* arm_LDP X10 X11 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa941342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd37cfda9;         (* arm_LSR X9 X13 60 *)
  w 0xd29a7da0;         (* arm_MOV X0 (rvalue (word 54253)) *)
  w 0xf2ab9ea0;         (* arm_MOVK X0 (word 23797) 16 *)
  w 0xf2cc6340;         (* arm_MOVK X0 (word 25370) 32 *)
  w 0xf2eb0240;         (* arm_MOVK X0 (word 22546) 48 *)
  w 0xd2939ac1;         (* arm_MOV X1 (rvalue (word 40150)) *)
  w 0xf2b45ee1;         (* arm_MOVK X1 (word 41719) 16 *)
  w 0xf2df3bc1;         (* arm_MOVK X1 (word 63966) 32 *)
  w 0xf2e29bc1;         (* arm_MOVK X1 (word 5342) 48 *)
  w 0x9b007d22;         (* arm_MUL X2 X9 X0 *)
  w 0x9b017d23;         (* arm_MUL X3 X9 X1 *)
  w 0x9bc07d24;         (* arm_UMULH X4 X9 X0 *)
  w 0x9bc17d25;         (* arm_UMULH X5 X9 X1 *)
  w 0xab040063;         (* arm_ADDS X3 X3 X4 *)
  w 0x9a1f00a4;         (* arm_ADC X4 X5 XZR *)
  w 0xd3440d25;         (* arm_LSL X5 X9 60 *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa04018c;         (* arm_SBCS X12 X12 X4 *)
  w 0xfa0501ad;         (* arm_SBCS X13 X13 X5 *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab09013f;         (* arm_CMN X9 X9 *)
  w 0xca09014a;         (* arm_EOR X10 X10 X9 *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xca09016b;         (* arm_EOR X11 X11 X9 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xca09018c;         (* arm_EOR X12 X12 X9 *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xca0901ad;         (* arm_EOR X13 X13 X9 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0x92410129;         (* arm_AND X9 X9 (rvalue (word 9223372036854775808)) *)
  w 0xaa0901ad;         (* arm_ORR X13 X13 X9 *)
  w 0xa9002fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&0))) *)
  w 0xf24501bf;         (* arm_TST X13 (rvalue (word 576460752303423488)) *)
  w 0x9244f9ad;         (* arm_AND X13 X13 (rvalue (word 17870283321406128127)) *)
  w 0xa90137ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&16))) *)
  ADRP (mk_var("edwards25519_scalarmulbase_constant_data",`:num`),0,172,19);
  ADD_rri64 (mk_var("edwards25519_scalarmulbase_constant_data",`:num`),0,19,19);
  w 0xa9400660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&0))) *)
  w 0xa9460e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&96))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90807e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9410660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&16))) *)
  w 0xa9470e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&112))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90907e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9420660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&32))) *)
  w 0xa9480e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&128))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90a07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9430660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&48))) *)
  w 0xa9490e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&144))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90b07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xa90c7fe0;         (* arm_STP X0 XZR SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&208))) *)
  w 0xa9440660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa94a0e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&160))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90e07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9450660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&80))) *)
  w 0xa94b0e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&176))) *)
  w 0x9a820000;         (* arm_CSEL X0 X0 X2 Condition_EQ *)
  w 0x9a830021;         (* arm_CSEL X1 X1 X3 Condition_EQ *)
  w 0xa90f07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&240))) *)
  w 0xd2800014;         (* arm_MOV X20 (rvalue (word 0)) *)
  w 0x91030273;         (* arm_ADD X19 X19 (rvalue (word 192)) *)
  w 0xaa1f03f5;         (* arm_MOV X21 XZR *)
  w 0xd346fe80;         (* arm_LSR X0 X20 6 *)
  w 0xf8607be2;         (* arm_LDR X2 SP (Shiftreg_Offset X0 3) *)
  w 0x9ad42442;         (* arm_LSRV X2 X2 X20 *)
  w 0x92400c42;         (* arm_AND X2 X2 (rvalue (word 15)) *)
  w 0x8b150056;         (* arm_ADD X22 X2 X21 *)
  w 0xf10026df;         (* arm_CMP X22 (rvalue (word 9)) *)
  w 0x9a9f37f5;         (* arm_CSET X21 Condition_CS *)
  w 0xd2800200;         (* arm_MOV X0 (rvalue (word 16)) *)
  w 0xcb160000;         (* arm_SUB X0 X0 X22 *)
  w 0xeb1f02bf;         (* arm_CMP X21 XZR *)
  w 0x9a961016;         (* arm_CSEL X22 X0 X22 Condition_NE *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xaa1f03e1;         (* arm_MOV X1 XZR *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0xaa1f03e3;         (* arm_MOV X3 XZR *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xaa1f03e5;         (* arm_MOV X5 XZR *)
  w 0xaa1f03e6;         (* arm_MOV X6 XZR *)
  w 0xaa1f03e7;         (* arm_MOV X7 XZR *)
  w 0xaa1f03e8;         (* arm_MOV X8 XZR *)
  w 0xaa1f03e9;         (* arm_MOV X9 XZR *)
  w 0xaa1f03ea;         (* arm_MOV X10 XZR *)
  w 0xaa1f03eb;         (* arm_MOV X11 XZR *)
  w 0xf10006df;         (* arm_CMP X22 (rvalue (word 1)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf1000adf;         (* arm_CMP X22 (rvalue (word 2)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf1000edf;         (* arm_CMP X22 (rvalue (word 3)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf10012df;         (* arm_CMP X22 (rvalue (word 4)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf10016df;         (* arm_CMP X22 (rvalue (word 5)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf1001adf;         (* arm_CMP X22 (rvalue (word 6)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf1001edf;         (* arm_CMP X22 (rvalue (word 7)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf10022df;         (* arm_CMP X22 (rvalue (word 8)) *)
  w 0xa940366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa941366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0xa942366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa943366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa944366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa945366c;         (* arm_LDP X12 X13 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x91018273;         (* arm_ADD X19 X19 (rvalue (word 96)) *)
  w 0xf10002bf;         (* arm_CMP X21 (rvalue (word 0)) *)
  w 0x9a84000c;         (* arm_CSEL X12 X0 X4 Condition_EQ *)
  w 0x9a85002d;         (* arm_CSEL X13 X1 X5 Condition_EQ *)
  w 0x9a86004e;         (* arm_CSEL X14 X2 X6 Condition_EQ *)
  w 0x9a87006f;         (* arm_CSEL X15 X3 X7 Condition_EQ *)
  w 0xa90237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9033fee;         (* arm_STP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  w 0x9a84100c;         (* arm_CSEL X12 X0 X4 Condition_NE *)
  w 0x9a85102d;         (* arm_CSEL X13 X1 X5 Condition_NE *)
  w 0x9a86104e;         (* arm_CSEL X14 X2 X6 Condition_NE *)
  w 0x9a87106f;         (* arm_CSEL X15 X3 X7 Condition_NE *)
  w 0xa90437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9053fee;         (* arm_STP X14 X15 SP (Immediate_Offset (iword (&80))) *)
  w 0x92800240;         (* arm_MOVN X0 (word 18) 0 *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x92800002;         (* arm_MOVN X2 (word 0) 0 *)
  w 0xfa090041;         (* arm_SBCS X1 X2 X9 *)
  w 0xfa0a0042;         (* arm_SBCS X2 X2 X10 *)
  w 0x92f00003;         (* arm_MOVN X3 (word 32768) 48 *)
  w 0xda0b0063;         (* arm_SBC X3 X3 X11 *)
  w 0xeb1f02df;         (* arm_CMP X22 XZR *)
  w 0xfa5f12a4;         (* arm_CCMP X21 XZR (word 4) Condition_NE *)
  w 0x9a881000;         (* arm_CSEL X0 X0 X8 Condition_NE *)
  w 0x9a891021;         (* arm_CSEL X1 X1 X9 Condition_NE *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0x9a8a1042;         (* arm_CSEL X2 X2 X10 Condition_NE *)
  w 0x9a8b1063;         (* arm_CSEL X3 X3 X11 Condition_NE *)
  w 0xa9070fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xab030063;         (* arm_ADDS X3 X3 X3 *)
  w 0xba040084;         (* arm_ADCS X4 X4 X4 *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xba0500a5;         (* arm_ADCS X5 X5 X5 *)
  w 0xba0600c6;         (* arm_ADCS X6 X6 X6 *)
  w 0xd28004c9;         (* arm_MOV X9 (rvalue (word 38)) *)
  w 0x9a9f2129;         (* arm_CSEL X9 X9 XZR Condition_CS *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xa91013e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9111be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xd28004c4;         (* arm_MOV X4 (rvalue (word 38)) *)
  w 0x9a9f3083;         (* arm_CSEL X3 X4 XZR Condition_CC *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xd28004c9;         (* arm_MOV X9 (rvalue (word 38)) *)
  w 0x9a9f2129;         (* arm_CSEL X9 X9 XZR Condition_CS *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xa91413e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9151be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa94f13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94e43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa94603ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa91623e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9172be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95313e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95243ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa94203ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&32))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa91223e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9132be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95513e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9451be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&80))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95513e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95443ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa94403ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&64))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa91423e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9152be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9560fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&352))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9570fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&368))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xd28004c4;         (* arm_MOV X4 (rvalue (word 38)) *)
  w 0x9a9f3083;         (* arm_CSEL X3 X4 XZR Condition_CC *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xa9181be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xd28004c9;         (* arm_MOV X9 (rvalue (word 38)) *)
  w 0x9a9f2129;         (* arm_CSEL X9 X9 XZR Condition_CS *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xa91013e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9111be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9520fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9530fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&304))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xd28004c4;         (* arm_MOV X4 (rvalue (word 38)) *)
  w 0x9a9f3083;         (* arm_CSEL X3 X4 XZR Condition_CC *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xa91a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xa9551be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xd28004c9;         (* arm_MOV X9 (rvalue (word 38)) *)
  w 0x9a9f2129;         (* arm_CSEL X9 X9 XZR Condition_CS *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0xa91213e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9131be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa95813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95843ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&384))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa95003ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90c23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9581be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9591be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&400))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&416))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa95803ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&384))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90823e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9092be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0xa95013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95113e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95113e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&272))) *)
  w 0xa95043ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa95203ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90a23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&416))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa95203ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&288))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba07ca5;         (* arm_UMULL X5 W5 W0 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xa90e23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&240))) *)
  w 0x91001294;         (* arm_ADD X20 X20 (rvalue (word 4)) *)
  w 0xf103f29f;         (* arm_CMP X20 (rvalue (word 252)) *)
  w 0x54ff4123;         (* arm_BCC (word 2091044) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x928004a4;         (* arm_MOVN X4 (word 37) 0 *)
  w 0xeb000084;         (* arm_SUBS X4 X4 X0 *)
  w 0x92800007;         (* arm_MOVN X7 (word 0) 0 *)
  w 0xfa0100e5;         (* arm_SBCS X5 X7 X1 *)
  w 0xfa0200e6;         (* arm_SBCS X6 X7 X2 *)
  w 0xda0300e7;         (* arm_SBC X7 X7 X3 *)
  w 0xf9400fea;         (* arm_LDR X10 SP (Immediate_Offset (word 24)) *)
  w 0xf241015f;         (* arm_TST X10 (rvalue (word 9223372036854775808)) *)
  w 0x9a801080;         (* arm_CSEL X0 X4 X0 Condition_NE *)
  w 0x9a8110a1;         (* arm_CSEL X1 X5 X1 Condition_NE *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0x9a8310e3;         (* arm_CSEL X3 X7 X3 Condition_NE *)
  w 0xa90807e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9090fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x910383e0;         (* arm_ADD X0 SP (rvalue (word 224)) *)
  w 0x910303e1;         (* arm_ADD X1 SP (rvalue (word 192)) *)
  w 0xaa0003f4;         (* arm_MOV X20 X0 *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd37ffcab;         (* arm_LSR X11 X5 63 *)
  w 0x9240f8a5;         (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  w 0xd280026e;         (* arm_MOV X14 (rvalue (word 19)) *)
  w 0x9b0e7d6c;         (* arm_MUL X12 X11 X14 *)
  w 0x9bce7d6d;         (* arm_UMULH X13 X11 X14 *)
  w 0xab0c0042;         (* arm_ADDS X2 X2 X12 *)
  w 0xba0d0063;         (* arm_ADCS X3 X3 X13 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9280024b;         (* arm_MOVN X11 (word 18) 0 *)
  w 0xeb0b004b;         (* arm_SUBS X11 X2 X11 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0xfa0c006c;         (* arm_SBCS X12 X3 X12 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0d008d;         (* arm_SBCS X13 X4 X13 *)
  w 0x92f0000e;         (* arm_MOVN X14 (word 32768) 48 *)
  w 0xfa0e00ae;         (* arm_SBCS X14 X5 X14 *)
  w 0x9a822162;         (* arm_CSEL X2 X11 X2 Condition_CS *)
  w 0x9a832183;         (* arm_CSEL X3 X12 X3 Condition_CS *)
  w 0x9a8421a4;         (* arm_CSEL X4 X13 X4 Condition_CS *)
  w 0x9a8521c5;         (* arm_CSEL X5 X14 X5 Condition_CS *)
  w 0xb24077ed;         (* arm_MOV X13 (rvalue (word 1073741823)) *)
  w 0xd29ffdac;         (* arm_MOV X12 (rvalue (word 65517)) *)
  w 0xf2a7ffec;         (* arm_MOVK X12 (word 16383) 16 *)
  w 0xd3407440;         (* arm_UBFM X0 X2 0 29 *)
  w 0xaa008180;         (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  w 0xf90003e0;         (* arm_STR X0 SP (Immediate_Offset (word 0)) *)
  w 0xd35eec40;         (* arm_UBFM X0 X2 30 59 *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf90007e0;         (* arm_STR X0 SP (Immediate_Offset (word 8)) *)
  w 0x93c2f060;         (* arm_EXTR X0 X3 X2 60 *)
  w 0x92407400;         (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf9000be0;         (* arm_STR X0 SP (Immediate_Offset (word 16)) *)
  w 0xd35adc60;         (* arm_UBFM X0 X3 26 55 *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf9000fe0;         (* arm_STR X0 SP (Immediate_Offset (word 24)) *)
  w 0x93c3e080;         (* arm_EXTR X0 X4 X3 56 *)
  w 0x92407400;         (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf90013e0;         (* arm_STR X0 SP (Immediate_Offset (word 32)) *)
  w 0xd356cc80;         (* arm_UBFM X0 X4 22 51 *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf90017e0;         (* arm_STR X0 SP (Immediate_Offset (word 40)) *)
  w 0x93c4d0a0;         (* arm_EXTR X0 X5 X4 52 *)
  w 0x92407400;         (* arm_AND X0 X0 (rvalue (word 1073741823)) *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf9001be0;         (* arm_STR X0 SP (Immediate_Offset (word 48)) *)
  w 0xd352bca0;         (* arm_UBFM X0 X5 18 47 *)
  w 0xaa0081a0;         (* arm_ORR X0 X13 (Shiftedreg X0 LSL 32) *)
  w 0xf9001fe0;         (* arm_STR X0 SP (Immediate_Offset (word 56)) *)
  w 0xd28fffec;         (* arm_MOV X12 (rvalue (word 32767)) *)
  w 0xd370fca0;         (* arm_LSR X0 X5 48 *)
  w 0xaa008180;         (* arm_ORR X0 X12 (Shiftedreg X0 LSL 32) *)
  w 0xf90023e0;         (* arm_STR X0 SP (Immediate_Offset (word 64)) *)
  w 0xf90027ff;         (* arm_STR XZR SP (Immediate_Offset (word 72)) *)
  w 0xad4007e0;         (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  w 0xad410fe2;         (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc013e4;         (* arm_LDR Q4 SP (Immediate_Offset (word 64)) *)
  w 0xd2c00020;         (* arm_MOVZ X0 (word 1) 32 *)
  w 0x9e670005;         (* arm_FMOV_ItoF Q5 X0 0 *)
  w 0x6f00e406;         (* arm_MOVI Q6 (word 0) *)
  w 0x6f00e407;         (* arm_MOVI Q7 (word 0) *)
  w 0x6f00e410;         (* arm_MOVI Q16 (word 0) *)
  w 0x6f00e411;         (* arm_MOVI Q17 (word 0) *)
  w 0xd2994360;         (* arm_MOV X0 (rvalue (word 51739)) *)
  w 0xf2a50d60;         (* arm_MOVK X0 (word 10347) 16 *)
  w 0xf2c00260;         (* arm_MOVK X0 (word 19) 32 *)
  w 0x9e67001f;         (* arm_FMOV_ItoF Q31 X0 0 *)
  w 0x92407443;         (* arm_AND X3 X2 (rvalue (word 1073741823)) *)
  w 0xd35efc48;         (* arm_LSR X8 X2 30 *)
  w 0xd2a80013;         (* arm_MOVZ X19 (word 16384) 16 *)
  w 0xd286bca2;         (* arm_MOV X2 (rvalue (word 13797)) *)
  w 0xf2b2f282;         (* arm_MOVK X2 (word 38804) 16 *)
  w 0xaa1f03e1;         (* arm_MOV X1 XZR *)
  w 0xd29ffec4;         (* arm_MOV X4 (rvalue (word 65526)) *)
  w 0xf2a3ffe4;         (* arm_MOVK X4 (word 8191) 16 *)
  w 0xb2420065;         (* arm_ORR X5 X3 (rvalue (word 4611686018427387904)) *)
  w 0xd2994369;         (* arm_MOV X9 (rvalue (word 51739)) *)
  w 0xf2b50d69;         (* arm_MOVK X9 (word 43115) 16 *)
  w 0x1b097c69;         (* arm_MUL W9 W3 W9 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4b090116;         (* arm_SUB W22 W8 W9 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xd2800275;         (* arm_MOV X21 (rvalue (word 19)) *)
  w 0x8b130088;         (* arm_ADD X8 X4 X19 *)
  w 0x8b1304a9;         (* arm_ADD X9 X5 (Shiftedreg X19 LSL 1) *)
  w 0x935ffd08;         (* arm_ASR X8 X8 31 *)
  w 0x9360fd29;         (* arm_ASR X9 X9 32 *)
  w 0xd37ff88a;         (* arm_LSL X10 X4 1 *)
  w 0xaa0503eb;         (* arm_MOV X11 X5 *)
  w 0x9b16290c;         (* arm_MADD X12 X8 X22 X10 *)
  w 0x9b162d2d;         (* arm_MADD X13 X9 X22 X11 *)
  w 0xd3417584;         (* arm_UBFM X4 X12 1 29 *)
  w 0x924075ae;         (* arm_AND X14 X13 (rvalue (word 1073741823)) *)
  w 0xb24201c5;         (* arm_ORR X5 X14 (rvalue (word 4611686018427387904)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xcb08814a;         (* arm_SUB X10 X10 (Shiftedreg X8 LSL 32) *)
  w 0xcb09816b;         (* arm_SUB X11 X11 (Shiftedreg X9 LSL 32) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x1200758c;         (* arm_AND W12 W12 (rvalue (word 1073741823)) *)
  w 0x3200018c;         (* arm_ORR W12 W12 (rvalue (word 1)) *)
  w 0x120075ad;         (* arm_AND W13 W13 (rvalue (word 1073741823)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x5280002e;         (* arm_MOV W14 (rvalue (word 1)) *)
  w 0x1b0cb98f;         (* arm_MSUB W15 W12 W12 W14 *)
  w 0x1b0f318f;         (* arm_MADD W15 W12 W15 W12 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x1b0fb990;         (* arm_MSUB W16 W12 W15 W14 *)
  w 0x1b103def;         (* arm_MADD W15 W15 W16 W15 *)
  w 0x1b0fb990;         (* arm_MSUB W16 W12 W15 W14 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x1b103def;         (* arm_MADD W15 W15 W16 W15 *)
  w 0x1b0fb98c;         (* arm_MSUB W12 W12 W15 W14 *)
  w 0x1b0c3dec;         (* arm_MADD W12 W15 W12 W15 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x5302054e;         (* arm_LSL W14 W10 30 *)
  w 0x1b03b90e;         (* arm_MSUB W14 W8 W3 W14 *)
  w 0x1b027dce;         (* arm_MUL W14 W14 W2 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x5302056f;         (* arm_LSL W15 W11 30 *)
  w 0x1b03bd2f;         (* arm_MSUB W15 W9 W3 W15 *)
  w 0x1b027def;         (* arm_MUL W15 W15 W2 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xaa0f81d0;         (* arm_ORR X16 X14 (Shiftedreg X15 LSL 32) *)
  w 0x2a0803f1;         (* arm_MOV W17 W8 *)
  w 0xaa098231;         (* arm_ORR X17 X17 (Shiftedreg X9 LSL 32) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x9e670212;         (* arm_FMOV_ItoF Q18 X16 0 *)
  w 0x4e181e32;         (* arm_INS_GEN Q18 X17 64 64 *)
  w 0x93407dce;         (* arm_SBFM X14 X14 0 31 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xb9400bf0;         (* arm_LDR W16 SP (Immediate_Offset (word 8)) *)
  w 0x9b1029ca;         (* arm_MADD X10 X14 X16 X10 *)
  w 0xb9400ff0;         (* arm_LDR W16 SP (Immediate_Offset (word 12)) *)
  w 0x0f80a253;         (* arm_SMULL_VEC Q19 Q18 (Q0 :> LANE_S 0) 32 *)
  w 0x4fa02253;         (* arm_SMLAL2_VEC Q19 Q18 (Q0 :> LANE_S 1) 32 *)
  w 0x0f80aa54;         (* arm_SMULL_VEC Q20 Q18 (Q0 :> LANE_S 2) 32 *)
  w 0x4fa02a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q0 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x9b10290a;         (* arm_MADD X10 X8 X16 X10 *)
  w 0xb94013f0;         (* arm_LDR W16 SP (Immediate_Offset (word 16)) *)
  w 0x9b107dce;         (* arm_MUL X14 X14 X16 *)
  w 0x0f81a253;         (* arm_SMULL_VEC Q19 Q18 (Q1 :> LANE_S 0) 32 *)
  w 0x4fa12253;         (* arm_SMLAL2_VEC Q19 Q18 (Q1 :> LANE_S 1) 32 *)
  w 0x4f621693;         (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  w 0x4e931a80;         (* arm_UZP1 Q0 Q20 Q19 32 *)
  w 0x4f225400;         (* arm_SHL_VEC Q0 Q0 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xb94017f0;         (* arm_LDR W16 SP (Immediate_Offset (word 20)) *)
  w 0x9b103908;         (* arm_MADD X8 X8 X16 X14 *)
  w 0x8b087948;         (* arm_ADD X8 X10 (Shiftedreg X8 LSL 30) *)
  w 0x6f3e0400;         (* arm_USHR_VEC Q0 Q0 2 32 128 *)
  w 0x0f81aa54;         (* arm_SMULL_VEC Q20 Q18 (Q1 :> LANE_S 2) 32 *)
  w 0x4fa12a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q1 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x0f82a253;         (* arm_SMULL_VEC Q19 Q18 (Q2 :> LANE_S 0) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xd35efd08;         (* arm_LSR X8 X8 30 *)
  w 0x93407dea;         (* arm_SBFM X10 X15 0 31 *)
  w 0xb9400bee;         (* arm_LDR W14 SP (Immediate_Offset (word 8)) *)
  w 0x4fa22253;         (* arm_SMLAL2_VEC Q19 Q18 (Q2 :> LANE_S 1) 32 *)
  w 0x4f621693;         (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  w 0x4e931a81;         (* arm_UZP1 Q1 Q20 Q19 32 *)
  w 0x4f225421;         (* arm_SHL_VEC Q1 Q1 2 32 128 *)
  w 0x6f3e0421;         (* arm_USHR_VEC Q1 Q1 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x9b0e2d4b;         (* arm_MADD X11 X10 X14 X11 *)
  w 0xb9400fee;         (* arm_LDR W14 SP (Immediate_Offset (word 12)) *)
  w 0x9b0e2d2b;         (* arm_MADD X11 X9 X14 X11 *)
  w 0x0f82aa54;         (* arm_SMULL_VEC Q20 Q18 (Q2 :> LANE_S 2) 32 *)
  w 0x4fa22a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q2 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x0f83a253;         (* arm_SMULL_VEC Q19 Q18 (Q3 :> LANE_S 0) 32 *)
  w 0x4fa32253;         (* arm_SMLAL2_VEC Q19 Q18 (Q3 :> LANE_S 1) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xb94013ee;         (* arm_LDR W14 SP (Immediate_Offset (word 16)) *)
  w 0x9b0e7d4a;         (* arm_MUL X10 X10 X14 *)
  w 0xb94017ee;         (* arm_LDR W14 SP (Immediate_Offset (word 20)) *)
  w 0x4f621693;         (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  w 0x4e931a82;         (* arm_UZP1 Q2 Q20 Q19 32 *)
  w 0x4f225442;         (* arm_SHL_VEC Q2 Q2 2 32 128 *)
  w 0x6f3e0442;         (* arm_USHR_VEC Q2 Q2 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x9b0e2929;         (* arm_MADD X9 X9 X14 X10 *)
  w 0x8b097969;         (* arm_ADD X9 X11 (Shiftedreg X9 LSL 30) *)
  w 0xd35efd29;         (* arm_LSR X9 X9 30 *)
  w 0x0f83aa54;         (* arm_SMULL_VEC Q20 Q18 (Q3 :> LANE_S 2) 32 *)
  w 0x4fa32a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q3 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x0f84a253;         (* arm_SMULL_VEC Q19 Q18 (Q4 :> LANE_S 0) 32 *)
  w 0x4fa42253;         (* arm_SMLAL2_VEC Q19 Q18 (Q4 :> LANE_S 1) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x1b0c7daa;         (* arm_MUL W10 W13 W12 *)
  w 0x1b087d4a;         (* arm_MUL W10 W10 W8 *)
  w 0x4b0a0136;         (* arm_SUB W22 W9 W10 *)
  w 0x4f621693;         (* arm_SSRA_VEC Q19 Q20 30 64 128 *)
  w 0x4e931a83;         (* arm_UZP1 Q3 Q20 Q19 32 *)
  w 0x4f225463;         (* arm_SHL_VEC Q3 Q3 2 32 128 *)
  w 0x6f3e0463;         (* arm_USHR_VEC Q3 Q3 2 32 128 *)
  w 0x0f84aa54;         (* arm_SMULL_VEC Q20 Q18 (Q4 :> LANE_S 2) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x2a0c03e2;         (* arm_MOV W2 W12 *)
  w 0x2a0d03e3;         (* arm_MOV W3 W13 *)
  w 0x4fa42a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q4 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x4f620693;         (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  w 0x4f5e5675;         (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  w 0x6ef58694;         (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4e931a84;         (* arm_UZP1 Q4 Q20 Q19 32 *)
  w 0x0f85a253;         (* arm_SMULL_VEC Q19 Q18 (Q5 :> LANE_S 0) 32 *)
  w 0x4fa52253;         (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 1) 32 *)
  w 0x4f625674;         (* arm_SHL_VEC Q20 Q19 34 64 128 *)
  w 0x6f5e0694;         (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x0ea12a94;         (* arm_XTN Q20 Q20 32 *)
  w 0x2f9fa294;         (* arm_UMULL_VEC Q20 Q20 (Q31 :> LANE_S 0) 32 *)
  w 0x4f625694;         (* arm_SHL_VEC Q20 Q20 34 64 128 *)
  w 0x6f5e0694;         (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  w 0x0ea12a95;         (* arm_XTN Q21 Q20 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x2fbfa2b5;         (* arm_UMULL_VEC Q21 Q21 (Q31 :> LANE_S 1) 32 *)
  w 0x6ef58673;         (* arm_SUB_VEC Q19 Q19 Q21 64 128 *)
  w 0x0f85aa55;         (* arm_SMULL_VEC Q21 Q18 (Q5 :> LANE_S 2) 32 *)
  w 0x4fa52a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x0f86a253;         (* arm_SMULL_VEC Q19 Q18 (Q6 :> LANE_S 0) 32 *)
  w 0x4fa62253;         (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa5;         (* arm_UZP1 Q5 Q21 Q19 32 *)
  w 0x4f2254a5;         (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x6f3e04a5;         (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  w 0x0f86aa55;         (* arm_SMULL_VEC Q21 Q18 (Q6 :> LANE_S 2) 32 *)
  w 0x4fa62a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f87a253;         (* arm_SMULL_VEC Q19 Q18 (Q7 :> LANE_S 0) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4fa72253;         (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa6;         (* arm_UZP1 Q6 Q21 Q19 32 *)
  w 0x4f2254c6;         (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  w 0x6f3e04c6;         (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x0f87aa55;         (* arm_SMULL_VEC Q21 Q18 (Q7 :> LANE_S 2) 32 *)
  w 0x4fa72a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f90a253;         (* arm_SMULL_VEC Q19 Q18 (Q16 :> LANE_S 0) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4fb02253;         (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa7;         (* arm_UZP1 Q7 Q21 Q19 32 *)
  w 0x4f2254e7;         (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  w 0x6f3e04e7;         (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x0f90aa55;         (* arm_SMULL_VEC Q21 Q18 (Q16 :> LANE_S 2) 32 *)
  w 0x4fb02a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f91a253;         (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 0) 32 *)
  w 0x4fb12253;         (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 1) 32 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4f4f5694;         (* arm_SHL_VEC Q20 Q20 15 64 128 *)
  w 0x4ef48673;         (* arm_ADD_VEC Q19 Q19 Q20 64 128 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931ab0;         (* arm_UZP1 Q16 Q21 Q19 32 *)
  w 0x4f225610;         (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x6f3e0610;         (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  w 0x0f91aa54;         (* arm_SMULL_VEC Q20 Q18 (Q17 :> LANE_S 2) 32 *)
  w 0x4fb12a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q17 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x4f620693;         (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0x4f5e5675;         (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  w 0x6ef58694;         (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  w 0x4e931a91;         (* arm_UZP1 Q17 Q20 Q19 32 *)
  w 0x3d8003e0;         (* arm_STR Q0 SP (Immediate_Offset (word 0)) *)
  w 0x3d8007e1;         (* arm_STR Q1 SP (Immediate_Offset (word 16)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0xca81fc86;         (* arm_EOR X6 X4 (Shiftedreg X1 ASR 63) *)
  w 0x9341fca0;         (* arm_ASR X0 X5 1 *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x91000427;         (* arm_ADD X7 X1 (rvalue (word 1)) *)
  w 0xfa5f102a;         (* arm_CCMP X1 XZR (word 10) Condition_NE *)
  w 0xcb060005;         (* arm_SUB X5 X0 X6 *)
  w 0xda81b4e1;         (* arm_CSNEG X1 X7 X1 Condition_LT *)
  w 0x9a80b084;         (* arm_CSEL X4 X4 X0 Condition_LT *)
  w 0xf10006b5;         (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  w 0x54ffc941;         (* arm_BNE (word 2095400) *)
  w 0x8b130088;         (* arm_ADD X8 X4 X19 *)
  w 0x935ffd08;         (* arm_ASR X8 X8 31 *)
  w 0xd37ff889;         (* arm_LSL X9 X4 1 *)
  w 0x9b16250a;         (* arm_MADD X10 X8 X22 X9 *)
  w 0x935d754a;         (* arm_SBFM X10 X10 29 29 *)
  w 0x91000529;         (* arm_ADD X9 X9 (rvalue (word 1)) *)
  w 0xcb088129;         (* arm_SUB X9 X9 (Shiftedreg X8 LSL 32) *)
  w 0x53020529;         (* arm_LSL W9 W9 30 *)
  w 0x1b03a509;         (* arm_MSUB W9 W8 W3 W9 *)
  w 0x1b027d29;         (* arm_MUL W9 W9 W2 *)
  w 0x4a0a0129;         (* arm_EOR W9 W9 W10 *)
  w 0x4b0a0129;         (* arm_SUB W9 W9 W10 *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xcb0a0108;         (* arm_SUB X8 X8 X10 *)
  w 0x2a0803e8;         (* arm_MOV W8 W8 *)
  w 0x9e670132;         (* arm_FMOV_ItoF Q18 X9 0 *)
  w 0x4e181d12;         (* arm_INS_GEN Q18 X8 64 64 *)
  w 0x0f85a253;         (* arm_SMULL_VEC Q19 Q18 (Q5 :> LANE_S 0) 32 *)
  w 0x4fa52253;         (* arm_SMLAL2_VEC Q19 Q18 (Q5 :> LANE_S 1) 32 *)
  w 0x4f625674;         (* arm_SHL_VEC Q20 Q19 34 64 128 *)
  w 0x6f5e0694;         (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  w 0x0ea12a94;         (* arm_XTN Q20 Q20 32 *)
  w 0x2f9fa294;         (* arm_UMULL_VEC Q20 Q20 (Q31 :> LANE_S 0) 32 *)
  w 0x4f625694;         (* arm_SHL_VEC Q20 Q20 34 64 128 *)
  w 0x6f5e0694;         (* arm_USHR_VEC Q20 Q20 34 64 128 *)
  w 0x0ea12a95;         (* arm_XTN Q21 Q20 32 *)
  w 0x2fbfa2b5;         (* arm_UMULL_VEC Q21 Q21 (Q31 :> LANE_S 1) 32 *)
  w 0x6ef58673;         (* arm_SUB_VEC Q19 Q19 Q21 64 128 *)
  w 0x0f85aa55;         (* arm_SMULL_VEC Q21 Q18 (Q5 :> LANE_S 2) 32 *)
  w 0x4fa52a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q5 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f86a253;         (* arm_SMULL_VEC Q19 Q18 (Q6 :> LANE_S 0) 32 *)
  w 0x4fa62253;         (* arm_SMLAL2_VEC Q19 Q18 (Q6 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa5;         (* arm_UZP1 Q5 Q21 Q19 32 *)
  w 0x4f2254a5;         (* arm_SHL_VEC Q5 Q5 2 32 128 *)
  w 0x6f3e04a5;         (* arm_USHR_VEC Q5 Q5 2 32 128 *)
  w 0x0f86aa55;         (* arm_SMULL_VEC Q21 Q18 (Q6 :> LANE_S 2) 32 *)
  w 0x4fa62a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q6 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f87a253;         (* arm_SMULL_VEC Q19 Q18 (Q7 :> LANE_S 0) 32 *)
  w 0x4fa72253;         (* arm_SMLAL2_VEC Q19 Q18 (Q7 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa6;         (* arm_UZP1 Q6 Q21 Q19 32 *)
  w 0x4f2254c6;         (* arm_SHL_VEC Q6 Q6 2 32 128 *)
  w 0x6f3e04c6;         (* arm_USHR_VEC Q6 Q6 2 32 128 *)
  w 0x0f87aa55;         (* arm_SMULL_VEC Q21 Q18 (Q7 :> LANE_S 2) 32 *)
  w 0x4fa72a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q7 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f90a253;         (* arm_SMULL_VEC Q19 Q18 (Q16 :> LANE_S 0) 32 *)
  w 0x4fb02253;         (* arm_SMLAL2_VEC Q19 Q18 (Q16 :> LANE_S 1) 32 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931aa7;         (* arm_UZP1 Q7 Q21 Q19 32 *)
  w 0x4f2254e7;         (* arm_SHL_VEC Q7 Q7 2 32 128 *)
  w 0x6f3e04e7;         (* arm_USHR_VEC Q7 Q7 2 32 128 *)
  w 0x0f90aa55;         (* arm_SMULL_VEC Q21 Q18 (Q16 :> LANE_S 2) 32 *)
  w 0x4fb02a55;         (* arm_SMLAL2_VEC Q21 Q18 (Q16 :> LANE_S 3) 32 *)
  w 0x4f621675;         (* arm_SSRA_VEC Q21 Q19 30 64 128 *)
  w 0x0f91a253;         (* arm_SMULL_VEC Q19 Q18 (Q17 :> LANE_S 0) 32 *)
  w 0x4fb12253;         (* arm_SMLAL2_VEC Q19 Q18 (Q17 :> LANE_S 1) 32 *)
  w 0x4f4f5694;         (* arm_SHL_VEC Q20 Q20 15 64 128 *)
  w 0x4ef48673;         (* arm_ADD_VEC Q19 Q19 Q20 64 128 *)
  w 0x4f6216b3;         (* arm_SSRA_VEC Q19 Q21 30 64 128 *)
  w 0x4e931ab0;         (* arm_UZP1 Q16 Q21 Q19 32 *)
  w 0x4f225610;         (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  w 0x6f3e0610;         (* arm_USHR_VEC Q16 Q16 2 32 128 *)
  w 0x0f91aa54;         (* arm_SMULL_VEC Q20 Q18 (Q17 :> LANE_S 2) 32 *)
  w 0x4fb12a54;         (* arm_SMLAL2_VEC Q20 Q18 (Q17 :> LANE_S 3) 32 *)
  w 0x4f621674;         (* arm_SSRA_VEC Q20 Q19 30 64 128 *)
  w 0x4f620693;         (* arm_SSHR_VEC Q19 Q20 30 64 128 *)
  w 0x4f5e5675;         (* arm_SHL_VEC Q21 Q19 30 64 128 *)
  w 0x6ef58694;         (* arm_SUB_VEC Q20 Q20 Q21 64 128 *)
  w 0x4e931a91;         (* arm_UZP1 Q17 Q20 Q19 32 *)
  w 0xad001be5;         (* arm_STP Q5 Q6 SP (Immediate_Offset (iword (&0))) *)
  w 0xad0143e7;         (* arm_STP Q7 Q16 SP (Immediate_Offset (iword (&32))) *)
  w 0x3d8013f1;         (* arm_STR Q17 SP (Immediate_Offset (word 64)) *)
  w 0xb94003e0;         (* arm_LDR W0 SP (Immediate_Offset (word 0)) *)
  w 0xd340fc02;         (* arm_LSR X2 X0 0 *)
  w 0xb9400be0;         (* arm_LDR W0 SP (Immediate_Offset (word 8)) *)
  w 0xaa007842;         (* arm_ORR X2 X2 (Shiftedreg X0 LSL 30) *)
  w 0xb94013e0;         (* arm_LDR W0 SP (Immediate_Offset (word 16)) *)
  w 0xaa00f042;         (* arm_ORR X2 X2 (Shiftedreg X0 LSL 60) *)
  w 0xb94013e0;         (* arm_LDR W0 SP (Immediate_Offset (word 16)) *)
  w 0xd344fc03;         (* arm_LSR X3 X0 4 *)
  w 0xb9401be0;         (* arm_LDR W0 SP (Immediate_Offset (word 24)) *)
  w 0xaa006863;         (* arm_ORR X3 X3 (Shiftedreg X0 LSL 26) *)
  w 0xb94023e0;         (* arm_LDR W0 SP (Immediate_Offset (word 32)) *)
  w 0xaa00e063;         (* arm_ORR X3 X3 (Shiftedreg X0 LSL 56) *)
  w 0xb94023e0;         (* arm_LDR W0 SP (Immediate_Offset (word 32)) *)
  w 0xd348fc04;         (* arm_LSR X4 X0 8 *)
  w 0xb9402be0;         (* arm_LDR W0 SP (Immediate_Offset (word 40)) *)
  w 0xaa005884;         (* arm_ORR X4 X4 (Shiftedreg X0 LSL 22) *)
  w 0xb94033e0;         (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  w 0xaa00d084;         (* arm_ORR X4 X4 (Shiftedreg X0 LSL 52) *)
  w 0xb94033e0;         (* arm_LDR W0 SP (Immediate_Offset (word 48)) *)
  w 0xd34cfc05;         (* arm_LSR X5 X0 12 *)
  w 0xb9403be0;         (* arm_LDR W0 SP (Immediate_Offset (word 56)) *)
  w 0xaa0048a5;         (* arm_ORR X5 X5 (Shiftedreg X0 LSL 18) *)
  w 0xb94043e0;         (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  w 0xaa00c0a5;         (* arm_ORR X5 X5 (Shiftedreg X0 LSL 48) *)
  w 0xb94043e0;         (* arm_LDR W0 SP (Immediate_Offset (word 64)) *)
  w 0xd350fc06;         (* arm_LSR X6 X0 16 *)
  w 0xb9404be0;         (* arm_LDR W0 SP (Immediate_Offset (word 72)) *)
  w 0x93407c00;         (* arm_SBFM X0 X0 0 31 *)
  w 0x937ffc01;         (* arm_ASR X1 X0 63 *)
  w 0xd372c40c;         (* arm_LSL X12 X0 14 *)
  w 0x93c0c820;         (* arm_EXTR X0 X1 X0 50 *)
  w 0xab0c00c6;         (* arm_ADDS X6 X6 X12 *)
  w 0x92804bec;         (* arm_MOVN X12 (word 607) 0 *)
  w 0xab0c0042;         (* arm_ADDS X2 X2 X12 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0xba0c00a5;         (* arm_ADCS X5 X5 X12 *)
  w 0xd28001ec;         (* arm_MOV X12 (rvalue (word 15)) *)
  w 0x9a0c00c6;         (* arm_ADC X6 X6 X12 *)
  w 0x93c5fccc;         (* arm_EXTR X12 X6 X5 63 *)
  w 0x9240f8a5;         (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  w 0xaa1f03e6;         (* arm_MOV X6 XZR *)
  w 0xd280026f;         (* arm_MOV X15 (rvalue (word 19)) *)
  w 0x9b0f7d8d;         (* arm_MUL X13 X12 X15 *)
  w 0x9bcf7d8e;         (* arm_UMULH X14 X12 X15 *)
  w 0xab0d0042;         (* arm_ADDS X2 X2 X13 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x93c5fccc;         (* arm_EXTR X12 X6 X5 63 *)
  w 0x9240f8a5;         (* arm_AND X5 X5 (rvalue (word 9223372036854775807)) *)
  w 0xaa1f03e6;         (* arm_MOV X6 XZR *)
  w 0xd280026f;         (* arm_MOV X15 (rvalue (word 19)) *)
  w 0x9b0f7d8d;         (* arm_MUL X13 X12 X15 *)
  w 0x9bcf7d8e;         (* arm_UMULH X14 X12 X15 *)
  w 0xab0d0042;         (* arm_ADDS X2 X2 X13 *)
  w 0xba0e0063;         (* arm_ADCS X3 X3 X14 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9280024c;         (* arm_MOVN X12 (word 18) 0 *)
  w 0xeb0c004c;         (* arm_SUBS X12 X2 X12 *)
  w 0x9280000d;         (* arm_MOVN X13 (word 0) 0 *)
  w 0xfa0d006d;         (* arm_SBCS X13 X3 X13 *)
  w 0x9280000e;         (* arm_MOVN X14 (word 0) 0 *)
  w 0xfa0e008e;         (* arm_SBCS X14 X4 X14 *)
  w 0x92f0000f;         (* arm_MOVN X15 (word 32768) 48 *)
  w 0xfa0f00af;         (* arm_SBCS X15 X5 X15 *)
  w 0x9a822182;         (* arm_CSEL X2 X12 X2 Condition_CS *)
  w 0x9a8321a3;         (* arm_CSEL X3 X13 X3 Condition_CS *)
  w 0x9a8421c4;         (* arm_CSEL X4 X14 X4 Condition_CS *)
  w 0x9a8521e5;         (* arm_CSEL X5 X15 X5 Condition_CS *)
  w 0xa9000e82;         (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  w 0xa9011684;         (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&16))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94843ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&128))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa94e03ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba014a5;         (* arm_UMADDL X5 W5 W0 X5 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xd2800263;         (* arm_MOV X3 (rvalue (word 19)) *)
  w 0xf241015f;         (* arm_TST X10 (rvalue (word 9223372036854775808)) *)
  w 0x9a9f5063;         (* arm_CSEL X3 X3 XZR Condition_PL *)
  w 0xeb0300e7;         (* arm_SUBS X7 X7 X3 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0x9240f94a;         (* arm_AND X10 X10 (rvalue (word 9223372036854775807)) *)
  w 0xa90022e7;         (* arm_STP X7 X8 X23 (Immediate_Offset (iword (&0))) *)
  w 0xa9012ae9;         (* arm_STP X9 X10 X23 (Immediate_Offset (iword (&16))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0x9ba57c67;         (* arm_UMULL X7 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e08;         (* arm_UMULL X8 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f80e7;         (* arm_ADDS X7 X7 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f0108;         (* arm_ADC X8 X8 X15 *)
  w 0xab1080e7;         (* arm_ADDS X7 X7 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a100108;         (* arm_ADC X8 X8 X16 *)
  w 0x9b067c89;         (* arm_MUL X9 X4 X6 *)
  w 0x9bc67c8a;         (* arm_UMULH X10 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab080129;         (* arm_ADDS X9 X9 X8 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0900e8;         (* arm_ADDS X8 X7 X9 *)
  w 0xba0a0129;         (* arm_ADCS X9 X9 X10 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0801e8;         (* arm_ADCS X8 X15 X8 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0x9a10014a;         (* arm_ADC X10 X10 X16 *)
  w 0xa94b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9ba57c6b;         (* arm_UMULL X11 W3 W5 *)
  w 0xd360fc60;         (* arm_LSR X0 X3 32 *)
  w 0x9ba57c0f;         (* arm_UMULL X15 W0 W5 *)
  w 0xd360fcb0;         (* arm_LSR X16 X5 32 *)
  w 0x9ba07e0c;         (* arm_UMULL X12 W16 W0 *)
  w 0x9bb07c70;         (* arm_UMULL X16 W3 W16 *)
  w 0xab0f816b;         (* arm_ADDS X11 X11 (Shiftedreg X15 LSL 32) *)
  w 0xd360fdef;         (* arm_LSR X15 X15 32 *)
  w 0x9a0f018c;         (* arm_ADC X12 X12 X15 *)
  w 0xab10816b;         (* arm_ADDS X11 X11 (Shiftedreg X16 LSL 32) *)
  w 0xd360fe10;         (* arm_LSR X16 X16 32 *)
  w 0x9a10018c;         (* arm_ADC X12 X12 X16 *)
  w 0x9b067c8d;         (* arm_MUL X13 X4 X6 *)
  w 0x9bc67c8e;         (* arm_UMULH X14 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xab0c01ad;         (* arm_ADDS X13 X13 X12 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xeb0600a3;         (* arm_SUBS X3 X5 X6 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda902210;         (* arm_CINV X16 X16 Condition_CC *)
  w 0x9b037c8f;         (* arm_MUL X15 X4 X3 *)
  w 0x9bc37c83;         (* arm_UMULH X3 X4 X3 *)
  w 0xab0d016c;         (* arm_ADDS X12 X11 X13 *)
  w 0xba0e01ad;         (* arm_ADCS X13 X13 X14 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xba0d006d;         (* arm_ADCS X13 X3 X13 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xa94b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0f0063;         (* arm_SUBS X3 X3 X15 *)
  w 0xfa100084;         (* arm_SBCS X4 X4 X16 *)
  w 0xda9f23f0;         (* arm_CSETM X16 Condition_CC *)
  w 0xa94e03ef;         (* arm_LDP X15 X0 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0501e5;         (* arm_SUBS X5 X15 X5 *)
  w 0xfa060006;         (* arm_SBCS X6 X0 X6 *)
  w 0xda9f23e0;         (* arm_CSETM X0 Condition_CC *)
  w 0xca100063;         (* arm_EOR X3 X3 X16 *)
  w 0xeb100063;         (* arm_SUBS X3 X3 X16 *)
  w 0xca100084;         (* arm_EOR X4 X4 X16 *)
  w 0xda100084;         (* arm_SBC X4 X4 X16 *)
  w 0xca0000a5;         (* arm_EOR X5 X5 X0 *)
  w 0xeb0000a5;         (* arm_SUBS X5 X5 X0 *)
  w 0xca0000c6;         (* arm_EOR X6 X6 X0 *)
  w 0xda0000c6;         (* arm_SBC X6 X6 X0 *)
  w 0xca100010;         (* arm_EOR X16 X0 X16 *)
  w 0xab09016b;         (* arm_ADDS X11 X11 X9 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x9b057c62;         (* arm_MUL X2 X3 X5 *)
  w 0x9bc57c60;         (* arm_UMULH X0 X3 X5 *)
  w 0x9b067c8f;         (* arm_MUL X15 X4 X6 *)
  w 0x9bc67c81;         (* arm_UMULH X1 X4 X6 *)
  w 0xeb030084;         (* arm_SUBS X4 X4 X3 *)
  w 0xda842484;         (* arm_CNEG X4 X4 Condition_CC *)
  w 0xda9f23e9;         (* arm_CSETM X9 Condition_CC *)
  w 0xab0001ef;         (* arm_ADDS X15 X15 X0 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xeb0600a6;         (* arm_SUBS X6 X5 X6 *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xda892129;         (* arm_CINV X9 X9 Condition_CC *)
  w 0x9b067c85;         (* arm_MUL X5 X4 X6 *)
  w 0x9bc67c86;         (* arm_UMULH X6 X4 X6 *)
  w 0xab0f0040;         (* arm_ADDS X0 X2 X15 *)
  w 0xba0101ef;         (* arm_ADCS X15 X15 X1 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900a5;         (* arm_EOR X5 X5 X9 *)
  w 0xba0000a0;         (* arm_ADCS X0 X5 X0 *)
  w 0xca0900c6;         (* arm_EOR X6 X6 X9 *)
  w 0xba0f00cf;         (* arm_ADCS X15 X6 X15 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0xab070169;         (* arm_ADDS X9 X11 X7 *)
  w 0xba08018a;         (* arm_ADCS X10 X12 X8 *)
  w 0xba0b01ab;         (* arm_ADCS X11 X13 X11 *)
  w 0xba0c01cc;         (* arm_ADCS X12 X14 X12 *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100042;         (* arm_EOR X2 X2 X16 *)
  w 0xba090049;         (* arm_ADCS X9 X2 X9 *)
  w 0xca100000;         (* arm_EOR X0 X0 X16 *)
  w 0xba0a000a;         (* arm_ADCS X10 X0 X10 *)
  w 0xca1001ef;         (* arm_EOR X15 X15 X16 *)
  w 0xba0b01eb;         (* arm_ADCS X11 X15 X11 *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba0c002c;         (* arm_ADCS X12 X1 X12 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1001ce;         (* arm_ADC X14 X14 X16 *)
  w 0xd28004c3;         (* arm_MOV X3 (rvalue (word 38)) *)
  w 0x9ba37d64;         (* arm_UMULL X4 W11 W3 *)
  w 0x8b274084;         (* arm_ADD X4 X4 (Extendedreg W7 UXTW) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x9ba31d6b;         (* arm_UMADDL X11 W11 W3 X7 *)
  w 0xaa0403e7;         (* arm_MOV X7 X4 *)
  w 0x9ba37d84;         (* arm_UMULL X4 W12 W3 *)
  w 0x8b284084;         (* arm_ADD X4 X4 (Extendedreg W8 UXTW) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd360fd8c;         (* arm_LSR X12 X12 32 *)
  w 0x9ba3218c;         (* arm_UMADDL X12 W12 W3 X8 *)
  w 0xaa0403e8;         (* arm_MOV X8 X4 *)
  w 0x9ba37da4;         (* arm_UMULL X4 W13 W3 *)
  w 0x8b294084;         (* arm_ADD X4 X4 (Extendedreg W9 UXTW) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd360fdad;         (* arm_LSR X13 X13 32 *)
  w 0x9ba325ad;         (* arm_UMADDL X13 W13 W3 X9 *)
  w 0xaa0403e9;         (* arm_MOV X9 X4 *)
  w 0x9ba37dc4;         (* arm_UMULL X4 W14 W3 *)
  w 0x8b2a4084;         (* arm_ADD X4 X4 (Extendedreg W10 UXTW) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0xd360fdce;         (* arm_LSR X14 X14 32 *)
  w 0x9ba329ce;         (* arm_UMADDL X14 W14 W3 X10 *)
  w 0xaa0403ea;         (* arm_MOV X10 X4 *)
  w 0xd35ffdc0;         (* arm_LSR X0 X14 31 *)
  w 0xd2800265;         (* arm_MOV X5 (rvalue (word 19)) *)
  w 0x9ba014a5;         (* arm_UMADDL X5 W5 W0 X5 *)
  w 0x8b0500e7;         (* arm_ADD X7 X7 X5 *)
  w 0xab0b80e7;         (* arm_ADDS X7 X7 (Shiftedreg X11 LSL 32) *)
  w 0x93cb8183;         (* arm_EXTR X3 X12 X11 32 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x93cc81a3;         (* arm_EXTR X3 X13 X12 32 *)
  w 0xba030129;         (* arm_ADCS X9 X9 X3 *)
  w 0x93cd81c3;         (* arm_EXTR X3 X14 X13 32 *)
  w 0xd3410005;         (* arm_LSL X5 X0 63 *)
  w 0xca05014a;         (* arm_EOR X10 X10 X5 *)
  w 0x9a03014a;         (* arm_ADC X10 X10 X3 *)
  w 0xd2800263;         (* arm_MOV X3 (rvalue (word 19)) *)
  w 0xf241015f;         (* arm_TST X10 (rvalue (word 9223372036854775808)) *)
  w 0x9a9f5063;         (* arm_CSEL X3 X3 XZR Condition_PL *)
  w 0xeb0300e7;         (* arm_SUBS X7 X7 X3 *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xda1f014a;         (* arm_SBC X10 X10 XZR *)
  w 0x9240f94a;         (* arm_AND X10 X10 (rvalue (word 9223372036854775807)) *)
  w 0xa90222e7;         (* arm_STP X7 X8 X23 (Immediate_Offset (iword (&32))) *)
  w 0xa9032ae9;         (* arm_STP X9 X10 X23 (Immediate_Offset (iword (&48))) *)
  w 0x910703ff;         (* arm_ADD SP SP (rvalue (word 448)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let edwards25519_scalarmulbase_constant_data = last const_data_list;;

let EDWARDS25519_SCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE edwards25519_scalarmulbase_mc;;

(* ------------------------------------------------------------------------- *)
(* Actually proving that the tables are correct.                             *)
(* ------------------------------------------------------------------------- *)

let edwards25519_exprojective = define
 `edwards25519_exprojective P (X,Y,Z,W) <=>
        exprojective (integer_mod_ring p_25519) P (&X,&Y,&Z,&W)`;;

let edwards25519_exprojective2 = define
 `edwards25519_exprojective2 P (X,Y,Z,W) <=>
        X < 2 * p_25519 /\ Y < 2 * p_25519 /\
        Z < 2 * p_25519 /\ W < 2 * p_25519 /\
        edwards25519_exprojective P
         (X MOD p_25519,Y MOD p_25519,Z MOD p_25519, W MOD p_25519)`;;

let edwards25519_epprojective = define
 `edwards25519_epprojective (x,y) (YMX,XPY,KXY) <=>
        x < &p_25519 /\ y < &p_25519 /\
        &YMX = (y - x) rem &p_25519 /\
        &XPY = (x + y) rem &p_25519 /\
        &KXY = (&2 * &d_25519 * x * y) rem &p_25519`;;

let EDWARDS25519_EXPROJECTIVE_IMP_EXPROJECTIVE2 = prove
 (`!P X Y Z W.
        edwards25519_exprojective P (X,Y,Z,W)
        ==> edwards25519_exprojective2 P (X,Y,Z,W)`,
  REWRITE_TAC[edwards25519_exprojective; edwards25519_exprojective2] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FORALL_PAIR_THM;
           FIELD_INTEGER_MOD_RING; PRIME_P25519] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[p_25519] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[INT_REM_LT; INT_POS] THEN INT_ARITH_TAC);;

let EDWARDS25519_EXPROJECTIVE_BOUND = prove
 (`!x y X Y Z W.
        edwards25519_exprojective (x,y) (X,Y,Z,W)
        ==> x < &p_25519 /\ y < &p_25519 /\
            X < p_25519 /\ Y < p_25519 /\ Z < p_25519 /\ W < p_25519`,
  REWRITE_TAC[edwards25519_exprojective; exprojective] THEN
  REWRITE_TAC[p_25519; IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let GE25519_POW_1 = prove
 (`group_pow edwards25519_group E_25519 1 =
    (&15112221349535400772501151409588531511454012693041857206046113283949847762202,
     &46316835694926478169428394003475163141307993866256225615783033603165251855960)`,
  REWRITE_TAC[E_25519] THEN
  MATCH_MP_TAC GROUP_POW_1 THEN
  REWRITE_TAC[GSYM E_25519; GENERATOR_IN_GROUP_CARRIER_EDWARDS25519]);;

let GE25519_GROUPER =
  let pth = prove
   (`group_pow edwards25519_group E_25519 m = x /\
     group_pow edwards25519_group E_25519 n = y
     ==> group_pow edwards25519_group E_25519 (m + n) =
         group_mul edwards25519_group x y`,
    MESON_TAC[GROUP_POW_ADD; GROUP_POW; GENERATOR_IN_GROUP_CARRIER_EDWARDS25519]) in
  fun th1 th2 ->
    CONV_RULE
     (BINOP2_CONV (RAND_CONV NUM_ADD_CONV) ECGROUP_MUL_CONV)
     (MATCH_MP pth (CONJ th1 th2));;

let BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab edwards25519_scalarmulbase_constant_data <=>
   read (memory :> bytes(tab,48576)) s =
   num_of_bytelist edwards25519_scalarmulbase_constant_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` edwards25519_scalarmulbase_constant_data)]);;

let EDWARDS25519BASE_TABLE_LEMMA = prove
 (`read (memory :> bytes(wpc,48576)) s =
   num_of_bytelist edwards25519_scalarmulbase_constant_data
   ==> edwards25519_exprojective
        (group_pow edwards25519_group E_25519 0)
        (bignum_from_memory(wpc,4) s,
         bignum_from_memory(word_add wpc (word 0x20),4) s,
         1,
         bignum_from_memory(word_add wpc (word 0x40),4) s) /\
       edwards25519_exprojective
        (group_pow edwards25519_group E_25519 (2 EXP 251))
        (bignum_from_memory(word_add wpc (word 0x60),4) s,
         bignum_from_memory(word_add wpc (word 0x80),4) s,
         1,
         bignum_from_memory(word_add wpc (word 0xa0),4) s) /\
       !i. i < 63
           ==> !j. j < 8
                   ==> edwards25519_epprojective
                        (group_pow edwards25519_group E_25519
                           (2 EXP (4 * i) * (j + 1)))
         (bignum_from_memory(word_add wpc (word(0xc0 + 768 * i + 96 * j)),4) s,
          bignum_from_memory(word_add wpc (word(0xc0 + 768 * i + 96 * j + 32)),4) s,
          bignum_from_memory(word_add wpc (word(0xc0 + 768 * i + 96 * j + 64)),4) s) /\
         ~(bignum_from_memory(word_add wpc (word(0xc0 + 768 * i + 96 * j + 64)),4) s =
           0)`,
  let GE25519_POWERS =
   end_itlist CONJ
     (funpow 62 (fun l -> let x = W GE25519_GROUPER (hd l) in
                        funpow 7 (fun l -> GE25519_GROUPER x (hd l)::l) (x::l))
                (funpow 7 (fun l -> GE25519_GROUPER GE25519_POW_1 (hd l)::l)
                          [GE25519_POW_1])) in
  REWRITE_TAC[GSYM BYTES_LOADED_DATA; edwards25519_scalarmulbase_constant_data] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN STRIP_TAC THEN
  CONV_TAC(funpow 2 RAND_CONV (BINDER_CONV (RAND_CONV EXPAND_CASES_CONV))) THEN
  CONV_TAC(funpow 2 RAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[GE25519_POWERS; ECGROUP_POW_CONV
   `group_pow edwards25519_group E_25519 0`] THEN
  REWRITE_TAC[p_25519; edwards25519_exprojective; edwards25519_epprojective;
              exprojective; d_25519] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Common lemmas and tactics for the component proofs.                       *)
(* ------------------------------------------------------------------------- *)

let lemma0 = prove
 (`!x0 x1:int64.
        &(val(if val x0 <= val x1 then word_sub x1 x0
         else word_neg(word_sub x1 x0))):real = abs(&(val x1) - &(val x0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[WORD_NEG_SUB; REAL_ARITH
   `abs(x - y):real = if y <= x then x - y else y - x`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_OF_NUM_CLAUSES; NOT_LE]) THEN
  ASM_SIMP_TAC[VAL_WORD_SUB_CASES; LT_IMP_LE; REAL_OF_NUM_SUB]);;

let lemma1 = prove
 (`!(x0:num) x1 (y0:num) y1.
       (if y0 <= y1
        then if x1 <= x0 then word 0 else word 18446744073709551615
        else word_not
         (if x1 <= x0 then word 0 else word 18446744073709551615)):int64 =
   word_neg(word(bitval(y0 <= y1 <=> x0 < x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let lemma2 = prove
 (`!p x0 x1 y0 y1:real.
    (x0 + p * x1) * (y0 + p * y1) =
    x0 * y0 + p pow 2 * x1 * y1 +
    p * (x0 * y0 + x1 * y1 +
         --(&1) pow bitval(y1 <= y0 <=> x1 < x0) *
         abs(x1 - x0) * abs(y0 - y1))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`y1:real <= y0`; `x1:real < x0`] THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN ASM_REAL_ARITH_TAC);;

let VAL_WORD_MADDL_0 = prove
 (`!x y. val(word(0 + val(x:int32) * val(y:int32)):int64) = val x * val y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; VAL_WORD_EQ_EQ] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  MATCH_MP_TAC LT_MULT2 THEN REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND]);;

let DIVMOD_32_32 = prove
 (`!n. (2 EXP 32 * n) MOD 2 EXP 64 = 2 EXP 32 * n MOD 2 EXP 32`,
  REWRITE_TAC[GSYM MOD_MULT2] THEN ARITH_TAC);;

let DIVMOD_63_64 = prove
 (`!n. (2 EXP 63 * n) MOD 2 EXP 64 = 2 EXP 63 * n MOD 2`,
  REWRITE_TAC[GSYM MOD_MULT2] THEN ARITH_TAC);;

let VAL_WORD_SPLIT32 = prove
 (`!x. 2 EXP 32 * val(word_zx(word_ushr x 32):int32) + val(word_zx x:int32) =
       val(x:int64)`,
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM MOD_MULT_MOD; GSYM EXP_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[VAL_BOUND_64]);;

let p25519redlemma32 = prove
 (`!h l. h < 2 EXP 256 /\ l < 2 EXP 256
         ==> let q = (38 * h DIV 2 EXP 224 + l DIV 2 EXP 224) DIV 2 EXP 31 in
             q <= 77 /\
             q < 2 EXP 64 /\
             (q + 1) * p_25519 <= (38 * h + l) + p_25519 /\
             38 * h + l < (q + 1) * p_25519 + p_25519`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[p_25519] THEN ARITH_TAC);;

let endp25519redlemma = prove
 (`(&z == &2 pow 255 + x) (mod (&2 pow 256)) /\
   --(&p_25519) <= x /\ x < &p_25519 /\ z < 2 EXP 256
   ==> x rem &p_25519 =
       if z < 2 EXP 255 then &z - &19  else &z - &2 pow 255`,
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&z:int < &2 pow 255 <=> x:int < &0` SUBST1_TAC THENL
   [ALL_TAC;
   COND_CASES_TAC THEN MATCH_MP_TAC INT_REM_UNIQ THENL
    [EXISTS_TAC `--(&1):int`; EXISTS_TAC `&0:int`]] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] INT_CONG_IMP_EQ)) THEN
  REWRITE_TAC[p_25519] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p_25519]) THEN ASM_INT_ARITH_TAC);;

let KARATSUBA12_TAC =
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[lemma2; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
  ACCUMULATOR_POP_ASSUM_LIST(fun thl ->
    MP_TAC(end_itlist CONJ(rev thl)) THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_LE; GSYM NOT_LE] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    REWRITE_TAC(filter(is_ratconst o rand o concl) (DECARRY_RULE thl)) THEN
    REAL_INTEGER_TAC);;

let lvs =
 ["resx",[`X23`;`0`];
  "resy",[`X23`;`32`];
  "scalar",[`SP`;`0`];
  "tabent",[`SP`;`32`];
  "ymx_2",[`SP`;`32`];
  "xpy_2",[`SP`;`64`];
  "kxy_2",[`SP`;`96`];
  "acc",[`SP`;`128`];
  "x_1",[`SP`;`128`];
  "y_1",[`SP`;`160`];
  "z_1",[`SP`;`192`];
  "w_1",[`SP`;`224`];
  "x_3",[`SP`;`128`];
  "y_3",[`SP`;`160`];
  "z_3",[`SP`;`192`];
  "w_3",[`SP`;`224`];
  "tmpspace",[`SP`;`256`];
  "t0",[`SP`;`256`];
  "t1",[`SP`;`288`];
  "t2",[`SP`;`320`];
  "t3",[`SP`;`352`];
  "t4",[`SP`;`384`];
  "t5",[`SP`;`416`]];;

(* ------------------------------------------------------------------------- *)
(* We will use this in macros and subroutines, with specific variables.      *)
(* ------------------------------------------------------------------------- *)

let edwards25519_scalarmulbase_mc' =
  SPECL [`pc:num`; `tables:num`] edwards25519_scalarmulbase_mc;;

let EDWARDS25519_SCALARMULBASE_EXEC' =
  ARM_MK_EXEC_RULE edwards25519_scalarmulbase_mc';;

(* ------------------------------------------------------------------------- *)
(* Instances of mul_p25519.                                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_P25519_TAC =
  ARM_MACRO_SIM_ABBREV_TAC EDWARDS25519_SCALARMULBASE_EXEC'
    edwards25519_scalarmulbase_mc' 180 lvs
   `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
      ==>
      aligned 16 (read SP t) /\
      nonoverlapping (word pc,0x2c44) (word_add (read p3 t) (word n3),8 * 4)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) (edwards25519_scalarmulbase_mc pc tables) /\
                read PC s = pcin /\
                read SP s = read SP t /\
                read X23 s = read X23 t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s = m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s = n)
           (\s. read PC s = pcout /\
                read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s =
                (m * n) MOD p_25519)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                     X13; X14; X15; X16] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Retrofitted insertion for the 32-bit fiddling (1 of 2) ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [9;11;12;14] (1--14) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [VAL_WORD_MADDL_0; VAL_WORD_USHR; VAL_WORD_SHL;
    DIVMOD_32_32; DIMINDEX_64]) THEN
  SUBGOAL_THEN
   `&2 pow 64 * &(val(sum_s14:int64)) + &(val(sum_s12:int64)):real =
    &(val(x_0:int64)) * &(val(y_0:int64))`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM o C SPEC VAL_WORD_SPLIT32)
     [`x_0:int64`; `y_0:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_DIV]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    SPEC_TAC(`sum_s12:int64`,`mullo_s3:int64`) THEN
    SPEC_TAC(`sum_s14:int64`,`mulhi_s3:int64`) THEN
    SPEC_TAC(`s14:armstate`,`s4:armstate`) THEN REPEAT STRIP_TAC] THEN

  (*** First nested block multiplying the lower halves ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [5;10;11;15;17;18;19;22;24;25] (5--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN

  MAP_EVERY ABBREV_TAC
   [`q0 = bignum_of_wordlist[mullo_s3;sum_s22]`;
    `q1 = bignum_of_wordlist[sum_s24;sum_s25]`] THEN
  SUBGOAL_THEN
   `2 EXP 128 * q1 + q0 =
    bignum_of_wordlist [x_0;x_1] * bignum_of_wordlist[y_0;y_1]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q0"; "q1"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** Retrofitted insertion for the 32-bit fiddling (2 of 2) ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [34;36;37;39] (26--39) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [VAL_WORD_MADDL_0; VAL_WORD_USHR; VAL_WORD_SHL;
    DIVMOD_32_32; DIMINDEX_64]) THEN
  SUBGOAL_THEN
   `&2 pow 64 * &(val(sum_s39:int64)) + &(val(sum_s37:int64)):real =
    &(val(x_2:int64)) * &(val(y_2:int64))`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM o C SPEC VAL_WORD_SPLIT32)
     [`x_2:int64`; `y_2:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_DIV]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    SPEC_TAC(`sum_s37:int64`,`mullo_s28:int64`) THEN
    SPEC_TAC(`sum_s39:int64`,`mulhi_s28:int64`) THEN
    SPEC_TAC(`s39:armstate`,`s29:armstate`) THEN REPEAT STRIP_TAC] THEN

  (*** Second nested block multiplying the upper halves ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [30;35;36;40;42;43;44;47;49;50] (30--50) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN

  ABBREV_TAC
   `q23 = bignum_of_wordlist[mullo_s28;sum_s47; sum_s49;sum_s50]` THEN
  SUBGOAL_THEN
   `q23 = bignum_of_wordlist [x_2;x_3] * bignum_of_wordlist[y_2;y_3]`
  ASSUME_TAC THENL
   [EXPAND_TAC "q23" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** The sign-magnitude difference computation ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
    [53;54; 57;58; 61;63; 65;67] (51--68) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN

  MAP_EVERY ABBREV_TAC
  [`sgn <=> ~(carry_s58 <=> carry_s54)`;
   `xd = bignum_of_wordlist[sum_s61;sum_s63]`;
   `yd = bignum_of_wordlist[sum_s65;sum_s67]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_2;x_3]) -
     &(bignum_of_wordlist[x_0;x_1])) *
    (&(bignum_of_wordlist[y_0;y_1]) -
     &(bignum_of_wordlist[y_2;y_3])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s54 * &xd) *
      (--(&1) pow bitval carry_s58 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s54 <=>
       bignum_of_wordlist[x_2;x_3] < bignum_of_wordlist[x_0;x_1]) /\
      (carry_s58 <=>
       bignum_of_wordlist[y_0;y_1] < bignum_of_wordlist[y_2;y_3])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `128` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[bitval] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_ARITH `x - y:real = --(&1) pow 1 * z <=> y - x = z`] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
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

  (*** Clean up the overall sign ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WORD_XOR_MASKS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** The augmented H' = H + L_top ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (69--72) (69--72) THEN
  MAP_EVERY ABBREV_TAC
   [`q2 = bignum_of_wordlist[sum_s69;sum_s70]`;
    `q3 = bignum_of_wordlist[sum_s71;sum_s72]`] THEN
  SUBGOAL_THEN
   `2 EXP 128 * q3 + q2 =
    bignum_of_wordlist [x_2;x_3] * bignum_of_wordlist[y_2;y_3] + q1`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q1"; "q2"; "q3"] THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
    REPEAT(CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]; ALL_TAC]) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV) [SYM th]) THEN
    MAP_EVERY EXPAND_TAC ["q23"] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Third nested block multiplying the absolute differences ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [73;75;80;81;85;87;88;89;92;94;95] (73--95) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist[mullo_s73; sum_s92; sum_s94; sum_s95])`
  SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** The rest of the basic 4x4->8 multiply computation and its proof ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [96;97;98;99;100;101;104;106;108;110;111;112] (96--112) THEN
  MAP_EVERY ABBREV_TAC
   [`l = bignum_of_wordlist[mullo_s3; sum_s22; sum_s104; sum_s106]`;
    `h = bignum_of_wordlist[sum_s108; sum_s110; sum_s111; sum_s112]`] THEN
  SUBGOAL_THEN `2 EXP 256 * h + l = m * n` (SUBST1_TAC o SYM) THENL
   [DISCARD_STATE_TAC "s112" THEN MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    SUBGOAL_THEN
     `&m * &n:real =
      (&1 + &2 pow 128) * (&q0 + &2 pow 128 * &q2 + &2 pow 256 * &q3) +
      &2 pow 128 *
      (&(bignum_of_wordlist [x_2; x_3]) -
       &(bignum_of_wordlist [x_0; x_1])) *
      (&(bignum_of_wordlist [y_0; y_1]) -
       &(bignum_of_wordlist [y_2; y_3]))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`2 EXP 128 * q1 + q0 =
         bignum_of_wordlist[x_0; x_1] * bignum_of_wordlist[y_0; y_1]`;
        `2 EXP 128 * q3 + q2 =
         bignum_of_wordlist[x_2; x_3] * bignum_of_wordlist[y_2; y_3] +
         q1`] THEN
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY EXPAND_TAC ["h"; "l"; "q0"; "q2"; "q3"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The initial modular reduction of the high part ***)

  SUBGOAL_THEN
    `(2 EXP 256 * h + l) MOD p_25519 = (38 * h + l) MOD p_25519`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_LMOD] THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPECL [`h:num`; `l:num`] p25519redlemma32) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    LET_TAC THEN STRIP_TAC] THEN

  (*** The somewhat fiddly reduction with 32-bit operations etc. ***)

  ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (113--137) THEN

  MAP_EVERY (fun t -> REABBREV_TAC t THEN POP_ASSUM MP_TAC)
   [`u0 = read X7 s137`;
    `u1 = read X8 s137`;
    `u2 = read X9 s137`;
    `u3 = read X10 s137`;
    `u4 = read X11 s137`;
    `u5 = read X12 s137`;
    `u6 = read X13 s137`;
    `u7 = read X14 s137`] THEN
  REWRITE_TAC[GSYM IMP_CONJ_ALT] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [word_add; modular; ADD_CLAUSES; VAL_WORD; VAL_WORD_ZX_GEN;
    VAL_WORD_USHR; DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN
  SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
   `n < 2 EXP 64 ==> n MOD 2 EXP 32 * 38 < 2 EXP 64`] THEN
  STRIP_TAC THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [142;144;146;150] (138--150) THEN
  SUBGOAL_THEN `word_ushr u7 31:int64 = word q` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_USHR] THEN
    ASM_SIMP_TAC[DIMINDEX_64; MOD_LT] THEN SUBST1_TAC(SYM(ASSUME
     `word(val(sum_s106:int64) DIV 2 EXP 32 +
           val(sum_s112:int64) DIV 2 EXP 32 * 38):int64 = u7`)) THEN
    MAP_EVERY EXPAND_TAC ["q"; "l"; "h"] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[VAL_WORD; ARITH_RULE `a + b * 38 = 38 * b + a`] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[DIMINDEX_64] THEN
    REWRITE_TAC[GSYM VAL_WORD_USHR] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(val(word_add (u0:int64)
       (word(19 + 19 * val((word_zx:int64->int32)(word q)))))):real =
    &(val u0) + &19 * (&q + &1)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD; VAL_WORD; VAL_WORD_ZX_GEN;
                DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
    ASM_SIMP_TAC[ARITH_RULE `q <= 77 ==> q < 2 EXP MIN 64 32`; MOD_LT] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[ARITH_RULE `19 + 19 * q = 19 * (q + 1)`] THEN
    MATCH_MP_TAC MOD_LT THEN SUBST1_TAC(SYM(ASSUME
     `word(val(sum_s108:int64) MOD 2 EXP 32 * 38 +
           val(mullo_s3:int64) MOD 2 EXP 32):int64 = u0`)) THEN
    MATCH_MP_TAC(ARITH_RULE
     `w <= 2 EXP 63 /\ q <= 77 ==> w + 19 * (q + 1) < 2 EXP 64`) THEN
    CONJ_TAC THENL [MATCH_MP_TAC VAL_WORD_LE; FIRST_ASSUM ACCEPT_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  REWRITE_TAC[REAL_VAL_WORD_XOR; WORD_AND_POW2_BITVAL;
              REWRITE_RULE[DIMINDEX_64; NUM_REDUCE_CONV `64 - 1`]
                (ISPEC `x:int64` WORD_SHL_LSB)] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIVMOD_63_64] THEN
  SIMP_TAC[MOD_LT; BITVAL_BOUND_ALT; GSYM REAL_OF_NUM_CLAUSES] THEN
  ASM_SIMP_TAC[GSYM VAL_MOD_2; VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `r = bignum_of_wordlist[sum_s142; sum_s144; sum_s146; sum_s150]` THEN

  SUBGOAL_THEN
   `(&r:int == &2 pow 255 + &(38 * h + l) - (&q + &1) * &p_25519)
    (mod (&2 pow 256))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `38 * h + l =
      bignum_of_wordlist[u0;u1;u2;u3] +
      2 EXP 32 * bignum_of_wordlist[u4;u5;u6;u7]`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
      REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (can (term_match [] `word x = n`) o concl))) THEN
      REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
      SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
        `m < 2 EXP 64 /\ n < 2 EXP 64
         ==> m DIV 2 EXP 32 + n DIV 2 EXP 32 * 38 < 2 EXP 64`;
        ARITH_RULE `m MOD 2 EXP 32 * 38 + n MOD 2 EXP 32 < 2 EXP 64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `2 EXP 32 * bignum_of_wordlist [u4; u5; u6; u7] =
      bignum_of_wordlist
       [word_shl u4 32;
        word_subword ((word_join:int64->int64->int128) u5 u4) (32,64);
        word_subword ((word_join:int64->int64->int128) u6 u5) (32,64);
        word_subword ((word_join:int64->int64->int128) u7 u6) (32,64);
        word_ushr u7 32]`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
      ALL_TAC] THEN
    SIMP_TAC[REAL_INT_CONGRUENCE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th;
                int_mul_th; int_pow_th] THEN
    EXPAND_TAC "r" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REWRITE_TAC[REAL_OF_NUM_MOD; p_25519] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The final optional correction ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (154--157) (151--160) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`255`;
    `(if r < 2 EXP 255 then &r - &19 else &r - &2 pow 255):real`] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s160" THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REPLICATE_TAC 2
   (CONJ_TAC THENL [REWRITE_TAC[p_25519] THEN ARITH_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `r < 2 EXP 255 <=> r DIV 2 EXP 192 < 2 EXP 63`] THEN
    EXPAND_TAC "r" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 63 - 1`)] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
    ABBREV_TAC `bb <=> val(sum_s150:int64) < 2 EXP 63` THEN
    SUBGOAL_THEN
     `ival(word_and sum_s150 (word 9223372036854775808):int64) < &0 <=> ~bb`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM MSB_IVAL; BIT_WORD_AND] THEN
      REWRITE_TAC[MSB_VAL] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      EXPAND_TAC "bb" THEN ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[REAL_OF_NUM_MOD; p_25519] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
        endp25519redlemma)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INT_ARITH `--p:int <= x - y <=> y <= x + p`] THEN
      REWRITE_TAC[INT_ARITH `x - y:int < p <=> x < y + p`] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      EXPAND_TAC "r" THEN BOUNDER_TAC[];
      REWRITE_TAC[INT_ARITH `x - q * p:int = --q * p + x`] THEN
      REWRITE_TAC[INT_REM_MUL_ADD] THEN
      REWRITE_TAC[int_eq; int_of_num_th; INT_OF_NUM_REM] THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[int_of_num_th; int_sub_th; int_pow_th]]]);;

(* ------------------------------------------------------------------------- *)
(* Instances of mul_4.                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MUL_4_TAC =
  ARM_MACRO_SIM_ABBREV_TAC EDWARDS25519_SCALARMULBASE_EXEC'
    edwards25519_scalarmulbase_mc' 172 lvs
   `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
      ==>
      aligned 16 (read SP t) /\
      nonoverlapping (word pc,0x2c44) (word_add (read p3 t) (word n3),8 * 4)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) (edwards25519_scalarmulbase_mc pc tables) /\
                read PC s = pcin /\
                read SP s = read SP t /\
                read X23 s = read X23 t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s = m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s = n)
           (\s. read PC s = pcout /\
                read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s
                < 2 * p_25519 /\
                (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s ==
                 m * n) (mod p_25519))
           (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                       X11; X12; X13; X14; X15; X16] ,,
            MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Retrofitted insertion for the 32-bit fiddling (1 of 2) ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [9;11;12;14] (1--14) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [VAL_WORD_MADDL_0; VAL_WORD_USHR; VAL_WORD_SHL;
    DIVMOD_32_32; DIMINDEX_64]) THEN
  SUBGOAL_THEN
   `&2 pow 64 * &(val(sum_s14:int64)) + &(val(sum_s12:int64)):real =
    &(val(x_0:int64)) * &(val(y_0:int64))`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM o C SPEC VAL_WORD_SPLIT32)
     [`x_0:int64`; `y_0:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_DIV]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    SPEC_TAC(`sum_s12:int64`,`mullo_s3:int64`) THEN
    SPEC_TAC(`sum_s14:int64`,`mulhi_s3:int64`) THEN
    SPEC_TAC(`s14:armstate`,`s4:armstate`) THEN REPEAT STRIP_TAC] THEN

  (*** First nested block multiplying the lower halves ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [5;10;11;15;17;18;19;22;24;25] (5--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN

  MAP_EVERY ABBREV_TAC
   [`q0 = bignum_of_wordlist[mullo_s3;sum_s22]`;
    `q1 = bignum_of_wordlist[sum_s24;sum_s25]`] THEN
  SUBGOAL_THEN
   `2 EXP 128 * q1 + q0 =
    bignum_of_wordlist [x_0;x_1] * bignum_of_wordlist[y_0;y_1]`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q0"; "q1"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** Retrofitted insertion for the 32-bit fiddling (2 of 2) ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [34;36;37;39] (26--39) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [VAL_WORD_MADDL_0; VAL_WORD_USHR; VAL_WORD_SHL;
    DIVMOD_32_32; DIMINDEX_64]) THEN
  SUBGOAL_THEN
   `&2 pow 64 * &(val(sum_s39:int64)) + &(val(sum_s37:int64)):real =
    &(val(x_2:int64)) * &(val(y_2:int64))`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM o C SPEC VAL_WORD_SPLIT32)
     [`x_2:int64`; `y_2:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_DIV]) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
    SPEC_TAC(`sum_s37:int64`,`mullo_s28:int64`) THEN
    SPEC_TAC(`sum_s39:int64`,`mulhi_s28:int64`) THEN
    SPEC_TAC(`s39:armstate`,`s29:armstate`) THEN REPEAT STRIP_TAC] THEN

  (*** Second nested block multiplying the upper halves ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [30;35;36;40;42;43;44;47;49;50] (30--50) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN

  ABBREV_TAC
   `q23 = bignum_of_wordlist[mullo_s28;sum_s47; sum_s49;sum_s50]` THEN
  SUBGOAL_THEN
   `q23 = bignum_of_wordlist [x_2;x_3] * bignum_of_wordlist[y_2;y_3]`
  ASSUME_TAC THENL
   [EXPAND_TAC "q23" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** The sign-magnitude difference computation ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
    [53;54; 57;58; 61;63; 65;67] (51--68) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN

  MAP_EVERY ABBREV_TAC
  [`sgn <=> ~(carry_s58 <=> carry_s54)`;
   `xd = bignum_of_wordlist[sum_s61;sum_s63]`;
   `yd = bignum_of_wordlist[sum_s65;sum_s67]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_2;x_3]) -
     &(bignum_of_wordlist[x_0;x_1])) *
    (&(bignum_of_wordlist[y_0;y_1]) -
     &(bignum_of_wordlist[y_2;y_3])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s54 * &xd) *
      (--(&1) pow bitval carry_s58 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s54 <=>
       bignum_of_wordlist[x_2;x_3] < bignum_of_wordlist[x_0;x_1]) /\
      (carry_s58 <=>
       bignum_of_wordlist[y_0;y_1] < bignum_of_wordlist[y_2;y_3])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `128` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      REWRITE_TAC[REAL_BITVAL_NOT; REAL_VAL_WORD_MASK; DIMINDEX_64] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    BINOP_TAC THEN REWRITE_TAC[bitval] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_ARITH `x - y:real = --(&1) pow 1 * z <=> y - x = z`] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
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

  (*** Clean up the overall sign ***)

  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WORD_XOR_MASKS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** The augmented H' = H + L_top ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (69--72) (69--72) THEN
  MAP_EVERY ABBREV_TAC
   [`q2 = bignum_of_wordlist[sum_s69;sum_s70]`;
    `q3 = bignum_of_wordlist[sum_s71;sum_s72]`] THEN
  SUBGOAL_THEN
   `2 EXP 128 * q3 + q2 =
    bignum_of_wordlist [x_2;x_3] * bignum_of_wordlist[y_2;y_3] + q1`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q1"; "q2"; "q3"] THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
    REPEAT(CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[]; ALL_TAC]) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV) [SYM th]) THEN
    MAP_EVERY EXPAND_TAC ["q23"] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Third nested block multiplying the absolute differences ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [73;75;80;81;85;87;88;89;92;94;95] (73--95) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[lemma0; lemma1]) THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist[mullo_s73; sum_s92; sum_s94; sum_s95])`
  SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    KARATSUBA12_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN

  (*** The rest of the basic 4x4->8 multiply computation and its proof ***)

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
   [96;97;98;99;100;101;104;106;108;110;111;112] (96--112) THEN
  MAP_EVERY ABBREV_TAC
   [`l = bignum_of_wordlist[mullo_s3; sum_s22; sum_s104; sum_s106]`;
    `h = bignum_of_wordlist[sum_s108; sum_s110; sum_s111; sum_s112]`] THEN
  SUBGOAL_THEN `2 EXP 256 * h + l = m * n` (SUBST1_TAC o SYM) THENL
   [DISCARD_STATE_TAC "s112" THEN MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    SUBGOAL_THEN
     `&m * &n:real =
      (&1 + &2 pow 128) * (&q0 + &2 pow 128 * &q2 + &2 pow 256 * &q3) +
      &2 pow 128 *
      (&(bignum_of_wordlist [x_2; x_3]) -
       &(bignum_of_wordlist [x_0; x_1])) *
      (&(bignum_of_wordlist [y_0; y_1]) -
       &(bignum_of_wordlist [y_2; y_3]))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`2 EXP 128 * q1 + q0 =
         bignum_of_wordlist[x_0; x_1] * bignum_of_wordlist[y_0; y_1]`;
        `2 EXP 128 * q3 + q2 =
         bignum_of_wordlist[x_2; x_3] * bignum_of_wordlist[y_2; y_3] +
         q1`] THEN
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY EXPAND_TAC ["h"; "l"; "q0"; "q2"; "q3"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The initial modular reduction of the high part ***)

  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN
    `(2 EXP 256 * h + l) MOD p_25519 = (38 * h + l) MOD p_25519`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_LMOD] THEN
    REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** Instantiate the quotient approximation lemma ***)

  MP_TAC(SPECL [`h:num`; `l:num`] p25519redlemma32) THEN ANTS_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    LET_TAC THEN STRIP_TAC] THEN

  (*** The somewhat fiddly reduction with 32-bit operations etc. ***)

  ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (113--137) THEN

  MAP_EVERY (fun t -> REABBREV_TAC t THEN POP_ASSUM MP_TAC)
   [`u0 = read X7 s137`;
    `u1 = read X8 s137`;
    `u2 = read X9 s137`;
    `u3 = read X10 s137`;
    `u4 = read X11 s137`;
    `u5 = read X12 s137`;
    `u6 = read X13 s137`;
    `u7 = read X14 s137`] THEN
  REWRITE_TAC[GSYM IMP_CONJ_ALT] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [word_add; modular; ADD_CLAUSES; VAL_WORD; VAL_WORD_ZX_GEN;
    VAL_WORD_USHR; DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_MIN_CONV) THEN
  SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
   `n < 2 EXP 64 ==> n MOD 2 EXP 32 * 38 < 2 EXP 64`] THEN
  STRIP_TAC THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [142;144;146;150] (138--152) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN

  SUBGOAL_THEN `word_ushr u7 31:int64 = word q` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_USHR] THEN
    ASM_SIMP_TAC[DIMINDEX_64; MOD_LT] THEN SUBST1_TAC(SYM(ASSUME
     `word(val(sum_s106:int64) DIV 2 EXP 32 +
           val(sum_s112:int64) DIV 2 EXP 32 * 38):int64 = u7`)) THEN
    MAP_EVERY EXPAND_TAC ["q"; "l"; "h"] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[VAL_WORD; ARITH_RULE `a + b * 38 = 38 * b + a`] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[DIMINDEX_64] THEN
    REWRITE_TAC[GSYM VAL_WORD_USHR] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(val(word_add (u0:int64)
       (word(0 + 19 * val((word_zx:int64->int32)(word q)))))):real =
    &(val u0) + &19 * &q`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD; VAL_WORD; VAL_WORD_ZX_GEN;
                DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN; ADD_CLAUSES] THEN
    ASM_SIMP_TAC[ARITH_RULE `q <= 77 ==> q < 2 EXP MIN 64 32`; MOD_LT] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    MATCH_MP_TAC MOD_LT THEN SUBST1_TAC(SYM(ASSUME
     `word(val(sum_s108:int64) MOD 2 EXP 32 * 38 +
           val(mullo_s3:int64) MOD 2 EXP 32):int64 = u0`)) THEN
    MATCH_MP_TAC(ARITH_RULE
     `w <= 2 EXP 63 /\ q <= 77 ==> w + 19 * q < 2 EXP 64`) THEN
    CONJ_TAC THENL [MATCH_MP_TAC VAL_WORD_LE; FIRST_ASSUM ACCEPT_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  REWRITE_TAC[REAL_VAL_WORD_XOR; WORD_AND_POW2_BITVAL;
              REWRITE_RULE[DIMINDEX_64; NUM_REDUCE_CONV `64 - 1`]
                (ISPEC `x:int64` WORD_SHL_LSB)] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIVMOD_63_64] THEN
  SIMP_TAC[MOD_LT; BITVAL_BOUND_ALT; GSYM REAL_OF_NUM_CLAUSES] THEN
  ASM_SIMP_TAC[GSYM VAL_MOD_2; VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  STRIP_TAC THEN

  REWRITE_TAC[GSYM CONG; REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC(MESON[]
   `!q. (ca - q * p == ca) (mod p) /\
        (&0 <= ca - q * p /\ ca - q * p < p2) /\
        (&0 <= ca - q * p /\ ca - q * p < p2 ==> x = ca - q * p)
        ==> x:int < p2 /\ (x == ca) (mod p)`) THEN
  EXISTS_TAC `&q:int` THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(q + 1) * p_25519 <= (38 * h + l) + p_25519`;
      `38 * h + l < (q + 1) * p_25519 + p_25519`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `(&2:int) pow 256` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INT_ARITH
     `y:int < p ==> &0 <= y /\ &0 <= p /\ p < e /\ &0 <= x /\ x < e
         ==> abs(x - y) < e`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES; p_25519] THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN
   `38 * h + l =
    bignum_of_wordlist[u0;u1;u2;u3] +
    2 EXP 32 * bignum_of_wordlist[u4;u5;u6;u7]`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "l"] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (can (term_match [] `word x = n`) o concl))) THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[MOD_LT; VAL_BOUND_64; ARITH_RULE
      `m < 2 EXP 64 /\ n < 2 EXP 64
       ==> m DIV 2 EXP 32 + n DIV 2 EXP 32 * 38 < 2 EXP 64`;
      ARITH_RULE `m MOD 2 EXP 32 * 38 + n MOD 2 EXP 32 < 2 EXP 64`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 32 * bignum_of_wordlist [u4; u5; u6; u7] =
    bignum_of_wordlist
     [word_shl u4 32;
      word_subword ((word_join:int64->int64->int128) u5 u4) (32,64);
      word_subword ((word_join:int64->int64->int128) u6 u5) (32,64);
      word_subword ((word_join:int64->int64->int128) u7 u6) (32,64);
      word_ushr u7 32]`
  SUBST1_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SIMP_TAC[REAL_INT_CONGRUENCE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th;
              int_mul_th; int_pow_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[REAL_OF_NUM_MOD; p_25519] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of add_twice4 (slightly sharper disjunctive hypothesis).        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ADD_TWICE4_TAC =
  ARM_MACRO_SIM_ABBREV_TAC EDWARDS25519_SCALARMULBASE_EXEC'
    edwards25519_scalarmulbase_mc' 16 lvs
   `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
      ==>
      aligned 16 (read SP t) /\
      nonoverlapping (word pc,0x2c44) (word_add (read p3 t) (word n3),8 * 4)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) (edwards25519_scalarmulbase_mc pc tables) /\
                read PC s = pcin /\
                read SP s = read SP t /\
                read X23 s = read X23 t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s = m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s = n)
           (\s. read PC s = pcout /\
                (m < 2 * p_25519 \/ n < 2 * p_25519
                 ==> (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s ==
                      m + n) (mod p_25519)))
        (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--8) (1--8) THEN
  SUBGOAL_THEN `carry_s8 <=> 2 EXP 256 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (11--14) (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC(MESON[INT_OF_NUM_LT]
   `!x':int. (x' == a) (mod p) /\ x = x'
             ==> (x:int == a) (mod p)`) THEN
  EXISTS_TAC
   `if 2 EXP 256 <= m + n then (&m + &n) - &2 * &p_25519:int else &m + &n` THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th; int_mul_th] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 256` o MATCH_MP (ARITH_RULE
     `m < p \/ n < p
      ==> !e:num. p < e /\ m < e /\ n < e ==> m + n < e + p`)) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[p_25519] THEN
      CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_25519] THEN
      CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC];
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_EXP_CONV `2 EXP 256`)]) THEN
  ABBREV_TAC `bb <=> 2 EXP 256 <= m + n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of double_twice4.                                               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_DOUBLE_TWICE4_TAC =
  ARM_MACRO_SIM_ABBREV_TAC EDWARDS25519_SCALARMULBASE_EXEC'
    edwards25519_scalarmulbase_mc' 14 lvs
   `!(t:armstate) pcin pcout p3 n3 p1 n1.
      !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = n
      ==>
      aligned 16 (read SP t) /\
      nonoverlapping (word pc,0x2c44) (word_add (read p3 t) (word n3),8 * 4)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) (edwards25519_scalarmulbase_mc pc tables) /\
                read PC s = pcin /\
                read SP s = read SP t /\
                read X23 s = read X23 t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s = n)
           (\s. read PC s = pcout /\
                (n < 2 * p_25519
                 ==> (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s ==
                      2 * n) (mod p_25519)))
        (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--6) (1--6) THEN
  SUBGOAL_THEN `carry_s6 <=> 2 EXP 256 <= 2 * n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `256` THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (9--12) (7--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD] THEN
  MATCH_MP_TAC(MESON[INT_OF_NUM_LT]
   `!x':int. (x' == a) (mod p) /\ x = x'
             ==> (x:int == a) (mod p)`) THEN
  EXISTS_TAC
   `if 2 EXP 256 <= 2 * n then (&2 * &n) - &2 * &p_25519:int else &2 * &n` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    COND_CASES_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th; int_mul_th] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_25519] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM NOT_LE; SYM(NUM_EXP_CONV `2 EXP 256`)]) THEN
  ABBREV_TAC `bb <=> 2 EXP 256 <= 2 * n` THEN EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of sub_twice4 (slightly sharper hypothesis distinctions).       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_SUB_TWICE4_TAC =
  ARM_MACRO_SIM_ABBREV_TAC EDWARDS25519_SCALARMULBASE_EXEC'
    edwards25519_scalarmulbase_mc' 16 lvs
   `!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
      !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
      ==>
      !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
      ==>
      aligned 16 (read SP t) /\
      nonoverlapping (word pc,0x2c44) (word_add (read p3 t) (word n3),8 * 4)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) (edwards25519_scalarmulbase_mc pc tables) /\
                read PC s = pcin /\
                read SP s = read SP t /\
                read X23 s = read X23 t /\
                read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s = m /\
                read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s = n)
           (\s. read PC s = pcout /\
                (m < 2 * p_25519 /\ n < 2 * p_25519
                 ==> read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s
                     < 2 * p_25519) /\
                (n < 2 * p_25519
                 ==> (&(read(memory :> bytes
                         (word_add (read p3 t) (word n3),8 * 4)) s):int ==
                      &m - &n) (mod (&p_25519))))
        (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8] ,,
         MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
         MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--8) (1--8) THEN
  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (11--14) (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[INT_OF_NUM_LT]
   `!x':int. (x' == &m - &n) (mod p) /\
             (m < p2 /\ n < p2 ==> x' < &p2) /\
             (n < p2 ==> &x = x')
             ==> (m < p2 /\ n < p2 ==> x < p2) /\
                 (n:num < p2 ==> (&x:int == &m - &n) (mod p))`) THEN
  EXISTS_TAC `if m < n then &m - &n + &2 * &p_25519:int else &m - &n` THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
  REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th; int_mul_th] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_25519] THEN
      CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
      SUBGOAL_THEN `m < 2 EXP 256` MP_TAC THENL
       [EXPAND_TAC "m" THEN BOUNDER_TAC[];
        REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_25519] THEN REAL_ARITH_TAC]];
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> m:num < n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; p_25519; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Instances of modular inverse inlining                                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MODINV_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (edwards25519_scalarmulbase_mc',EDWARDS25519_SCALARMULBASE_EXEC,0x196c,
    (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC TRIM_LIST_CONV)
    `TRIM_LIST (12,16) bignum_inv_p25519_mc`,
    CORE_INV_P25519_CORRECT)
   [`read X0 s`; `read X1 s`;
    `read (memory :> bytes(read X1 s,8 * 4)) s`;
    `pc + 0x196c`; `stackpointer:int64`];;

(* ------------------------------------------------------------------------- *)
(* Overall point operation proof.                                            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS25519_SCALARMULBASE_CORRECT = time prove
 (`!tables res scalar n pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0xac)) /\
    ALL (nonoverlapping (stackpointer,448))
        [(word pc,0x2c44); (word tables,48576); (res,64); (scalar,32)] /\
    nonoverlapping (res,64) (word pc,0x2c44)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards25519_scalarmulbase_mc pc tables) /\
              read PC s = word(pc + 0x10) /\
              bytes_loaded s (word tables)
                edwards25519_scalarmulbase_constant_data /\
              read SP s = stackpointer /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read PC s = word (pc + 0x2c30) /\
              bignum_pair_from_memory(res,4) s =
              paired (modular_encode (256,p_25519))
                     (group_pow edwards25519_group E_25519 n))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19; Q20;
                      Q21; Q22; Q23; Q24; Q25; Q31] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,64);
                      memory :> bytes(stackpointer,448)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`tables:num`; `res:int64`; `scalar:int64`; `n_input:num`;
    `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN

  REWRITE_TAC[ALIGNED_BYTES_LOADED_APPEND_CLAUSE] THEN
  REWRITE_TAC[fst EDWARDS25519_SCALARMULBASE_EXEC] THEN
  REWRITE_TAC[BYTES_LOADED_DATA] THEN

  (*** The modified forms of the inputs ***)

  ABBREV_TAC `flip <=> n_input < n_25519 * n_input DIV 2 EXP 252` THEN
  ABBREV_TAC
   `nn = if flip
         then n_25519 * n_input DIV 2 EXP 252 - n_input
         else n_input - n_25519 * n_input DIV 2 EXP 252` THEN
  ABBREV_TAC `nn' = nn MOD 2 EXP 251` THEN

  SUBGOAL_THEN
   `group_pow edwards25519_group E_25519 n_input =
    (if flip then group_inv edwards25519_group else I)
    (group_pow edwards25519_group E_25519 nn)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nn"; "flip"] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[I_THM; GSYM GROUP_NPOW] THEN
    SIMP_TAC[GSYM GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_EDWARDS25519;
             GROUP_ZPOW_EQ; GROUP_ELEMENT_ORDER_EDWARDS25519_E25519] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
    TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_IMP_LE)) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN

  BIGNUM_TERMRANGE_TAC `4` `n_input:num` THEN
  SUBGOAL_THEN `nn < 2 EXP 252` ASSUME_TAC THEN
  UNDISCH_TAC `n_input < 2 EXP (64 * 4)` THENL
   [MAP_EVERY EXPAND_TAC ["nn"; "flip"] THEN
    REWRITE_TAC[n_25519] THEN ARITH_TAC;
    DISCH_THEN(K ALL_TAC)] THEN

  (*** Setup of the main loop ***)

  ENSURES_WHILE_UP_TAC `63` `pc + 0x144` `pc + 0x191c`
   `\i s.
      read (memory :> bytes(word tables,48576)) s =
      num_of_bytelist edwards25519_scalarmulbase_constant_data /\
      read SP s = stackpointer /\
      read X23 s = res /\
      read X19 s = word(tables + 0xc0 + 768 * i) /\
      read X20 s = word (4 * i) /\
      val(read X21 s) <= 1 /\
      (i >= 63 ==> val(read X21 s) < 1) /\
      bignum_from_memory (stackpointer,4) s =
      2 EXP 255 * bitval flip + nn' /\
      edwards25519_exprojective2
       (group_zpow edwards25519_group E_25519
         (&nn - &2 pow (4 * i) *
                (&(nn' DIV 2 EXP (4 * i)) + &(val(read X21 s)))))
       (bignum_from_memory(word_add stackpointer (word 128),4) s,
        bignum_from_memory(word_add stackpointer (word 160),4) s,
        bignum_from_memory(word_add stackpointer (word 192),4) s,
        bignum_from_memory(word_add stackpointer (word 224),4) s)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initial setup and modification of the inputs ***)

    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0` THEN

    FIRST_ASSUM(MP_TAC o MATCH_MP EDWARDS25519BASE_TABLE_LEMMA) THEN

    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [WORD_ADD] THEN
    ABBREV_TAC `wpc:int64 = word tables` THEN

    SUBGOAL_THEN
     `!c n. nonoverlapping_modulo (2 EXP 64) c (tables,n) <=>
            nonoverlapping_modulo (2 EXP 64) c (val(wpc:int64),n)`
    MP_TAC THENL
     [EXPAND_TAC "wpc" THEN
      REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_CLAUSES];
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN

    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(K ALL_TAC) THEN
    BIGNUM_LDIGITIZE_TAC "x0_"
      `bignum_from_memory(wpc,4) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y0_"
      `bignum_from_memory(word_add wpc (word 32),4) s0` THEN
    BIGNUM_LDIGITIZE_TAC "t0_"
      `bignum_from_memory(word_add wpc (word 64),4) s0` THEN
    BIGNUM_LDIGITIZE_TAC "x1_"
      `bignum_from_memory(word_add wpc (word 96),4) s0` THEN
    BIGNUM_LDIGITIZE_TAC "y1_"
      `bignum_from_memory(word_add wpc (word 128),4) s0` THEN
    BIGNUM_LDIGITIZE_TAC "t1_"
      `bignum_from_memory(word_add wpc (word 160),4) s0` THEN

    ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
     [13;14;17;18;20;21;22;23;27;29;31;33] (1--41) THEN
    SUBGOAL_THEN
     `&(val(word_shl(word_ushr n_3 60) 60)):real =
      &2 pow 60 * &(val(word_ushr (n_3:int64) 60))`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_SHL; VAL_WORD_USHR] THEN
      MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[DIMINDEX_64] THEN
      MP_TAC(SPEC `n_3:int64` VAL_BOUND_64) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `carry_s23 <=> flip` SUBST_ALL_TAC THENL
     [EXPAND_TAC "flip" THEN
      SUBGOAL_THEN `n_input DIV 2 EXP 252 = val(word_ushr (n_3:int64) 60)`
      SUBST1_TAC THENL
       [EXPAND_TAC "n_input" THEN
        CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        REWRITE_TAC[VAL_WORD_USHR];
        ALL_TAC] THEN
      MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      EXPAND_TAC "n_input" THEN REWRITE_TAC[n_25519] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist[sum_s27;sum_s29;sum_s31;sum_s33] = nn`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
        UNDISCH_TAC `nn < 2 EXP 252` THEN ARITH_TAC;
        REWRITE_TAC[REAL_CONGRUENCE; EXP_EQ_0; ARITH_EQ]] THEN
      EXPAND_TAC "nn" THEN REWRITE_TAC[WORD_UNMASK_64; COND_SWAP] THEN
      EXPAND_TAC "flip" THEN ONCE_REWRITE_TAC[COND_RAND] THEN
      REWRITE_TAC[MESON[NOT_LT; LT_IMP_LE; GSYM REAL_OF_NUM_SUB]
       `(if x < y then &(y - x):real else &(x - y)) =
        (if x < y then &y - &x else &x - &y)`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `n_input DIV 2 EXP 252 = val(word_ushr (n_3:int64) 60)`
      SUBST1_TAC THENL
       [EXPAND_TAC "n_input" THEN
        CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
        REWRITE_TAC[VAL_WORD_USHR];
        ALL_TAC] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      REWRITE_TAC[WORD_UNMASK_64; WORD_XOR_MASK; COND_SWAP] THEN
      COND_CASES_TAC THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN EXPAND_TAC "n_input" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; n_25519] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o CONJUNCTS) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

    FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (42--77) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `word tables:int64 = wpc` (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    REPLICATE_TAC 4
     (CONJ_TAC THENL
      [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC WORD_RULE;
       ALL_TAC]) THEN
    REWRITE_TAC[COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC(map (SYM o NUM_REDUCE_CONV) [`2 EXP 63`; `2 EXP 59`]) THEN
    REWRITE_TAC[VAL_WORD_AND_POW2; BIT_WORD_OR_ALT] THEN
    REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[WORD_RULE
     `word_and (word_or x y) z = word_or (word_and x z) (word_and y z)`] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[WORD_OR_0] THEN
    (CONJ_TAC THENL
      [ALL_TAC;
       SUBGOAL_THEN
         `&nn:int = &nn' + &2 pow 251 * &(bitval(bit 59 (sum_s33:int64)))`
       SUBST1_TAC THENL
        [REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN EXPAND_TAC "nn'" THEN
         MATCH_MP_TAC(ARITH_RULE
          `n DIV 2 EXP 251 = d ==> n = n MOD 2 EXP 251 + 2 EXP 251 * d`) THEN
         EXPAND_TAC "nn" THEN
         CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
         REWRITE_TAC[BIT_VAL; BITVAL_ODD] THEN CONV_TAC SYM_CONV THEN
         MATCH_MP_TAC MOD_LT THEN
         UNDISCH_TAC `nn < 2 EXP 252` THEN
         REWRITE_TAC[ARITH_RULE `nn < 2 EXP 252 <=> nn DIV 2 EXP 251 < 2`] THEN
         EXPAND_TAC "nn" THEN
         CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
         REWRITE_TAC[];
         REWRITE_TAC[DIV_1; BITVAL_EQ_0; COND_SWAP]] THEN
       CONV_TAC(LAND_CONV(RAND_CONV INT_POLY_CONV)) THEN
       COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
       CONV_TAC INT_REDUCE_CONV THEN
       GEN_REWRITE_TAC (funpow 3 RAND_CONV o LAND_CONV o TOP_DEPTH_CONV)
        [bignum_of_wordlist] THEN
       CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
       MATCH_MP_TAC EDWARDS25519_EXPROJECTIVE_IMP_EXPROJECTIVE2 THEN
       ASM_REWRITE_TAC[GROUP_NPOW; GSYM(NUM_REDUCE_CONV `2 EXP 251`)]]) THEN
    EXPAND_TAC "nn'" THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 255`)] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x + 2 EXP 251 * n DIV 2 EXP 251 = n + y
      ==> x = y + n MOD 2 EXP 251`) THEN
    EXPAND_TAC "nn" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(3,1)] THEN
    REWRITE_TAC[GSYM ADD_ASSOC; EQ_ADD_LCANCEL] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
    UNDISCH_TAC `nn < 2 EXP 252` THEN
    REWRITE_TAC[ARITH_RULE
     `nn < 2 EXP 252 <=> nn DIV 2 EXP 192 < 2 EXP 60`] THEN
    EXPAND_TAC "nn" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    CONV_TAC WORD_BLAST;

    (*** The main loop invariant for adding the next table entry ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `xn:num`
     `bignum_from_memory (word_add stackpointer (word 128),4)` THEN
    GHOST_INTRO_TAC `yn:num`
     `bignum_from_memory (word_add stackpointer (word 160),4)` THEN
    GHOST_INTRO_TAC `zn:num`
     `bignum_from_memory (word_add stackpointer (word 192),4)` THEN
    GHOST_INTRO_TAC `wn:num`
     `bignum_from_memory(word_add stackpointer (word 224),4)` THEN
    GHOST_INTRO_TAC `nbias:num` `\s. val(read X21 s)` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NUM_AS_BITVAL]) THEN
    DISCH_THEN(X_CHOOSE_THEN `bias:bool` SUBST_ALL_TAC) THEN
    REWRITE_TAC[VAL_EQ_BITVAL] THEN

    REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
      MATCH_MP EDWARDS25519BASE_TABLE_LEMMA) THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[SUB_ADD] THEN
    REWRITE_TAC[GSYM WORD_ADD; ARITH_RULE
      `tables + off + 768 * i + jre =
       (tables + off + 768 * i) + jre`] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [WORD_ADD] THEN
    ABBREV_TAC `tab:int64 = word(tables + 0xc0 + 768 * i)` THEN
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [WORD_ADD_0] THEN

    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
    ABBREV_TAC `tab_0 = read (memory :> bytes64 tab) s0` THEN
    MAP_EVERY (fun i ->
        ABBREV_TAC(mk_eq(mk_var("tab_"^string_of_int i,`:int64`),
              vsubst [mk_small_numeral(8*i),`n:num`]
                     `read (memory :> bytes64 (word_add tab (word n))) s0`)))
        (1--95) THEN
    STRIP_TAC THEN
    ABBREV_TAC `nn'' = 2 EXP 255 * bitval flip + nn'` THEN
    SUBGOAL_THEN
     `read(memory :> bytes64(word_add stackpointer
       (word(8 * val(word_ushr (word (4 * i):int64) 6))))) s0 =
      word(nn'' DIV (2 EXP (64 * (4 * i) DIV 64)) MOD 2 EXP (64 * 1))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
        (RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV) [SYM th]) THEN
      REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_DIV; BIGNUM_FROM_MEMORY_MOD] THEN
      ASM_SIMP_TAC[ARITH_RULE
       `i < 63 ==> MIN (4 - (4 * i) DIV 64) 1 = 1`] THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_SING; WORD_VAL] THEN
      AP_THM_TAC THEN REPLICATE_TAC 6 AP_TERM_TAC THEN
      REWRITE_TAC[VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VAL_WORD_EQ THEN
      REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM BOUNDER_TAC[];
      ALL_TAC] THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--5) THEN
    ABBREV_TAC `bf = (nn' DIV (2 EXP (4 * i))) MOD 16` THEN
    SUBGOAL_THEN
     `word_and
       (word_jushr
        (word ((nn'' DIV 2 EXP (64 * (4 * i) DIV 64)) MOD 2 EXP 64))
       (word (4 * i)))
      (word 15):int64 = word bf` SUBST_ALL_TAC THEN
    UNDISCH_THEN `2 EXP 255 * bitval flip + nn' = nn''` (SUBST_ALL_TAC o SYM)
    THENL
     [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_AND_MASK_WORD;
                  ARITH_RULE `15 = 2 EXP 4 - 1`] THEN
      REWRITE_TAC[word_jushr; VAL_WORD_USHR; DIMINDEX_64; MOD_64_CLAUSES] THEN
      EXPAND_TAC "bf" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      REWRITE_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `16 = 2 EXP 4`] THEN
      CONV_TAC(ONCE_DEPTH_CONV NUM_MIN_CONV) THEN
      REWRITE_TAC[DIV_MOD; MOD_MOD_EXP_MIN; GSYM EXP_ADD; DIV_DIV] THEN
      REWRITE_TAC[ADD_ASSOC; ARITH_RULE `64 * i DIV 64 + i MOD 64 = i`] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `MIN (64 * (4 * i) DIV 64 + 64) (4 * i + 4) = 4 * i + 4`
      SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `MIN a b = b <=> b <= a`] THEN
        REWRITE_TAC[ARITH_RULE
         `x <= 64 * y DIV 64 + z <=> x + y MOD 64 <= y + z`] THEN
        REWRITE_TAC[ARITH_RULE `64 = 4 * 16`; MOD_MULT2] THEN
        UNDISCH_TAC `i < 63` THEN ARITH_TAC;
        REWRITE_TAC[GSYM CONG] THEN
        REWRITE_TAC[NUMBER_RULE
         `(x + n == n) (mod p) <=> (p:num) divides x`] THEN
        REWRITE_TAC[bitval] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0] THEN
        MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
        UNDISCH_TAC `i < 63` THEN ARITH_TAC];
    ALL_TAC] THEN

    SUBGOAL_THEN
     `word_add (word bf) (word(bitval bias)):int64 =
      word(bf + bitval bias)`
    SUBST_ALL_TAC THENL [REWRITE_TAC[WORD_ADD]; ALL_TAC] THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (6--11) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0]) THEN
    ABBREV_TAC `bias' <=> bf + bitval bias >= 9` THEN

    SUBGOAL_THEN
     `(if val(word(bf + bitval bias):int64) < 9
       then word 0:int64 else word 1):int64 = word(bitval bias')`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "bias'" THEN
      REWRITE_TAC[GE; GSYM NOT_LE; COND_SWAP; GSYM WORD_BITVAL] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VAL_WORD_EQ THEN
      EXPAND_TAC "bf" THEN REWRITE_TAC[bitval; DIMINDEX_64] THEN ARITH_TAC;
      RULE_ASSUM_TAC(REWRITE_RULE
       [COND_SWAP; VAL_WORD_BITVAL; BITVAL_EQ_0])] THEN
    ABBREV_TAC
     `ix = if bias' then 16 - (bf + bitval bias) else bf + bitval bias` THEN
    SUBGOAL_THEN
     `(if bias'
       then word_sub (word 16) (word (bf + bitval bias))
       else word (bf + bitval bias)):int64 = word ix`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "ix" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[WORD_SUB] THEN
      MATCH_MP_TAC(MESON[] `p ==> x = if p then x else y`) THEN
      EXPAND_TAC "bf" THEN REWRITE_TAC[bitval] THEN ARITH_TAC;
      ALL_TAC] THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (12--183) THEN
    REABBREV_TAC `ymx_0 = read X0 s183` THEN
    REABBREV_TAC `ymx_1 = read X1 s183` THEN
    REABBREV_TAC `ymx_2 = read X2 s183` THEN
    REABBREV_TAC `ymx_3 = read X3 s183` THEN
    REABBREV_TAC `xpy_0 = read X4 s183` THEN
    REABBREV_TAC `xpy_1 = read X5 s183` THEN
    REABBREV_TAC `xpy_2 = read X6 s183` THEN
    REABBREV_TAC `xpy_3 = read X7 s183` THEN
    REABBREV_TAC `kxy_0 = read X8 s183` THEN
    REABBREV_TAC `kxy_1 = read X9 s183` THEN
    REABBREV_TAC `kxy_2 = read X10 s183` THEN
    REABBREV_TAC `kxy_3 = read X11 s183` THEN
    SUBGOAL_THEN `ix <= 8` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ix"; "bias'"] THEN ARITH_TAC; ALL_TAC] THEN

    SUBGOAL_THEN
     `edwards25519_epprojective
        (group_pow edwards25519_group E_25519 (2 EXP (4 * i) * ix))
        (bignum_of_wordlist [ymx_0; ymx_1; ymx_2; ymx_3],
         bignum_of_wordlist [xpy_0; xpy_1; xpy_2; xpy_3],
         bignum_of_wordlist [kxy_0; kxy_1; kxy_2; kxy_3]) /\
      (1 <= ix ==> ~(bignum_of_wordlist [kxy_0; kxy_1; kxy_2; kxy_3] = 0))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ix <= 8` THEN
      REWRITE_TAC[ARITH_RULE `ix <= 8 <=> ix < 9`] THEN
      MAP_EVERY EXPAND_TAC
       ["ymx_0";"ymx_1";"ymx_2";"ymx_3";
        "xpy_0";"xpy_1";"xpy_2";"xpy_3";
        "kxy_0";"kxy_1";"kxy_2";"kxy_3"] THEN
      SPEC_TAC(`ix:num`,`ix:num`) THEN
      CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MULT_CLAUSES; group_pow] THEN
      REWRITE_TAC[EDWARDS25519_GROUP; edwards_0; bignum_of_wordlist] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
      REWRITE_TAC[edwards25519_epprojective; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN

    FIRST_X_ASSUM(MP_TAC o check(can
     (term_match [] `read X19 s = y`) o concl)) THEN
    EXPAND_TAC "tab" THEN
    GEN_REWRITE_TAC(LAND_CONV o ONCE_DEPTH_CONV) [GSYM WORD_ADD] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
     (not o (=) [] o intersect
       (`tab:int64`::map (fun i -> mk_var("tab_"^string_of_int i,`:int64`))
                         (1--95)) o
      frees o concl))) THEN
    DISCH_TAC THEN

    ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC
     [198; 200; 201; 203] (184--211) THEN

    SUBGOAL_THEN
     `edwards25519_epprojective
        (group_zpow edwards25519_group E_25519
          (&2 pow (4 * i) *
          ((&bf + &(bitval(bias))) - &16 * &(bitval bias'))))
        (bignum_from_memory (word_add stackpointer (word 32),4) s211,
         bignum_from_memory (word_add stackpointer (word 64),4) s211,
         bignum_from_memory (word_add stackpointer (word 96),4) s211)`
    MP_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
      ASM_REWRITE_TAC[WORD_SUB_0; WORD_EQ_0; VAL_WORD_BITVAL] THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i <= 8 ==> i < 2 EXP 64`] THEN
      REWRITE_TAC[BITVAL_EQ_0; COND_SWAP] THEN
      REWRITE_TAC[TAUT `(if p then T else ~q) <=> q ==> p`] THEN
      UNDISCH_TAC
       `(if bias' then 16 - (bf + bitval bias)
         else bf + bitval bias) = ix` THEN
      ASM_CASES_TAC `bias':bool` THEN
      ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; BITVAL_CLAUSES; MULT_CLAUSES;
                   INT_SUB_RZERO; GROUP_NPOW] THEN
      SUBGOAL_THEN `bf + bitval bias <= 16` MP_TAC THENL
       [EXPAND_TAC "bf" THEN REWRITE_TAC[bitval] THEN ARITH_TAC;
        SIMP_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_SUB] THEN
        DISCH_TAC] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH
       `a - b:int = c ==> b - a = --c`)) THEN
      UNDISCH_TAC
       `edwards25519_epprojective
         (group_pow edwards25519_group E_25519 (2 EXP (4 * i) * ix))
         (bignum_of_wordlist [ymx_0; ymx_1; ymx_2; ymx_3],
          bignum_of_wordlist [xpy_0; xpy_1; xpy_2; xpy_3],
          bignum_of_wordlist [kxy_0; kxy_1; kxy_2; kxy_3])` THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; INT_NEG_0; INT_MUL_RZERO; GROUP_NPOW] THENL
       [REWRITE_TAC[group_pow; EDWARDS25519_GROUP; edwards_0] THEN
        REWRITE_TAC[edwards25519_epprojective; INTEGER_MOD_RING_CLAUSES] THEN
        REWRITE_TAC[p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_CLAUSES; GROUP_ZPOW_POW] THEN
      SPEC_TAC(`group_pow edwards25519_group E_25519 (2 EXP (4 * i) * ix)`,
               `tp:int#int`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; EDWARDS25519_GROUP; edwards_neg] THEN
      REWRITE_TAC[edwards25519_epprojective; INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG] THEN
      MAP_EVERY X_GEN_TAC [`tx:int`; `ty:int`] THEN
      REWRITE_TAC[INT_ARITH `--x + y:int = y - x /\ y - -- x = x + y`] THEN
      SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o last o CONJUNCTS) THEN
      REWRITE_TAC[INT_LT_REM_EQ; p_25519] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[GSYM p_25519] THEN UNDISCH_TAC
       `1 <= ix ==> ~(bignum_of_wordlist[kxy_0; kxy_1; kxy_2; kxy_3] = 0)` THEN
      ASM_SIMP_TAC[LE_1; INT_REM_LNEG; GSYM INT_OF_NUM_EQ; INT_ABS_NUM] THEN
      DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
      EXISTS_TAC `(&2:int) pow 256` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INT_ARITH
         `y rem p = x
          ==> &0 <= p /\ p < e /\ &0 <= y rem p /\
              y rem p < p /\ &0 <= z /\ z < e
              ==> abs(z - (p - x)) < e`)) THEN
        REWRITE_TAC[INT_LT_REM_EQ; p_25519; INT_REM_POS_EQ] THEN
        CONV_TAC INT_REDUCE_CONV THEN BOUNDER_TAC[];
        REWRITE_TAC[REAL_INT_CONGRUENCE]] THEN
      REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[int_sub_th; int_of_num_th; int_pow_th] THEN
      REWRITE_TAC[p_25519; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

    DISCARD_MATCHING_ASSUMPTIONS [`edwards25519_epprojective a b`] THEN
    MAP_EVERY ABBREV_TAC
     [`ymx = bignum_from_memory (word_add stackpointer (word 32),4) s211`;
      `xpy = bignum_from_memory (word_add stackpointer (word 64),4) s211`;
      `kxy = bignum_from_memory (word_add stackpointer (word 96),4) s211`]
    THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN

    LOCAL_DOUBLE_TWICE4_TAC 0 ["t0"; "z_1"] THEN
    LOCAL_SUB_TWICE4_TAC 0 ["t1"; "y_1"; "x_1"] THEN
    LOCAL_ADD_TWICE4_TAC 0 ["t2"; "y_1"; "x_1"] THEN
    LOCAL_MUL_4_TAC 0 ["t3"; "w_1"; "kxy_2"] THEN
    LOCAL_MUL_4_TAC 0 ["t1"; "t1"; "ymx_2"] THEN
    LOCAL_MUL_4_TAC 0 ["t2"; "t2"; "xpy_2"] THEN
    LOCAL_SUB_TWICE4_TAC 0 ["t4"; "t0"; "t3"] THEN
    LOCAL_ADD_TWICE4_TAC 0 ["t0"; "t0"; "t3"] THEN
    LOCAL_SUB_TWICE4_TAC 0 ["t5"; "t2"; "t1"] THEN
    LOCAL_ADD_TWICE4_TAC 0 ["t1"; "t2"; "t1"] THEN
    LOCAL_MUL_4_TAC 0 ["z_3"; "t4"; "t0"] THEN
    LOCAL_MUL_4_TAC 0 ["x_3"; "t5"; "t4"] THEN
    LOCAL_MUL_4_TAC 0 ["y_3"; "t0"; "t1"] THEN
    LOCAL_MUL_4_TAC 0 ["w_3"; "t5"; "t1"] THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [226] THEN

    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VAL_WORD_BITVAL; BITVAL_BOUND] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; BITVAL_EQ_0] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 63 ==> (i + 1 >= 63 <=> i = 62)`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN EXPAND_TAC "bias'" THEN
      MATCH_MP_TAC(ARITH_RULE `x < 8 /\ y <= 1 ==> ~(x + y >= 9)`) THEN
      REWRITE_TAC[BITVAL_BOUND] THEN EXPAND_TAC "bf" THEN
      MATCH_MP_TAC(MESON[LET_TRANS; MOD_LE] `x < b ==> x MOD n < b`) THEN
      SUBST1_TAC(SYM(ASSUME `nn MOD 2 EXP 251 = nn'`)) THEN ARITH_TAC;
      ALL_TAC] THEN

    DISCARD_STATE_TAC "s226" THEN
    DISCARD_MATCHING_ASSUMPTIONS
     [`aligned a b`; `nonoverlapping_modulo a b c`] THEN

    SUBGOAL_THEN
     `(&nn:int) -
      &2 pow (4 * (i + 1)) *
      (&(nn' DIV 2 EXP (4 * (i + 1))) + &(bitval bias')) =
      (&nn - &2 pow (4 * i) * (&(nn' DIV 2 EXP (4 * i)) + &(bitval bias))) +
      (&2 pow (4 * i) * ((&bf + &(bitval bias)) - &16 * &(bitval bias')))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 * (i + 1) = 4 * i + 4`] THEN
      REWRITE_TAC[EXP_ADD; INT_POW_ADD] THEN
      REWRITE_TAC[INT_ARITH `n - x:int = (n - y) + p * (a - b) <=>
                             p * b + y = p * a + x`] THEN
      EXPAND_TAC "bf" THEN REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM DIV_DIV] THEN
      REWRITE_TAC[GSYM LEFT_ADD_DISTRIB; GSYM MULT_ASSOC] THEN
      AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN

    FIRST_X_ASSUM(MP_TAC o check(can
       (term_match [] `edwards25519_epprojective p q`) o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [edwards25519_exprojective2]) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW;
             GENERATOR_IN_GROUP_CARRIER_EDWARDS25519] THEN
    MP_TAC(MATCH_MP GROUP_ZPOW GENERATOR_IN_GROUP_CARRIER_EDWARDS25519) THEN
    DISCH_THEN(fun th ->
     MAP_EVERY (MP_TAC o C SPEC th)
     [`&nn - &2 pow (4 * i) * (&(nn' DIV 2 EXP (4 * i)) + &(bitval bias)):int`;
      `&2 pow (4 * i) * ((&bf + &(bitval bias)) - &16 * &(bitval bias')):int`]
     ) THEN
    SPEC_TAC(`group_zpow edwards25519_group E_25519
               (&2 pow (4 * i) * ((&bf + &(bitval bias)) - &16 * &(bitval
              bias')))`,`P2:int#int`) THEN
    SPEC_TAC(`group_zpow edwards25519_group E_25519
               (&nn - &2 pow (4 * i) *
               (&(nn' DIV 2 EXP (4 * i)) + &(bitval bias)))`,`P1:int#int`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
     (not o (=) [] o intersect [`n_input:num`; `i:num`; `bf:num`; `ix:num`]) o
      frees o concl)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check ((=) [] o frees o concl))) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN

    MAP_EVERY X_GEN_TAC [`x1:int`; `y1:int`; `x2:int`; `y2:int`] THEN
    REWRITE_TAC[edwards25519_epprojective] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP EDWARDS25519_EXPROJECTIVE_BOUND) THEN

    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
    REPEAT(ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMPLE_ARITH_TAC; STRIP_TAC]) THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[edwards25519_exprojective2] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN

    RULE_ASSUM_TAC(REWRITE_RULE
     [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
    RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_POW_REM; GSYM INT_MUL_REM]) THEN

    MP_TAC(ISPECL
     [`integer_mod_ring p_25519`; `&e_25519:int`; `&d_25519:int`;
      `x1:int`; `y1:int`;
      `&xn rem &p_25519`; `&yn rem &p_25519`;
      `&zn rem &p_25519`; `&wn rem &p_25519`;
      `x2:int`; `y2:int`;
      `x2:int`; `y2:int`; `&1:int`; `(x2 * y2) rem &p_25519`]
     EDWARDS_EXPROJADD4) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EDWARDS_NONSINGULAR_25519] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN])) THEN
      SIMP_TAC[EDWARDS25519_GROUP] THEN
      REWRITE_TAC[edwards_curve] THEN STRIP_TAC THEN STRIP_TAC THEN
      REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P25519] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [edwards25519_exprojective]) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[exprojective] THEN
      REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER;
                  INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_25519; e_25519; d_25519] THEN
      REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_25519] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC(MESON[RING_DIV_1]
       `x IN ring_carrier f /\ y = ring_1 f ==> ring_div f x y = x`) THEN
      ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; p_25519] THEN
      REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN
      REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN

    REWRITE_TAC[edwards25519_exprojective; EDWARDS25519_GROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[edwards_exprojadd4; edwards_exprojadd; edwards25519;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `&e_25519 = (-- &1) rem &p_25519` SUBST_ALL_TAC THENL
     [REWRITE_TAC[e_25519; p_25519] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;

    (*** The trivial loop-back subgoal ***)

    REPEAT STRIP_TAC THEN
    ARM_SIM_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--2) THEN
    ASM_SIMP_TAC[VAL_WORD_LT; ARITH_RULE `i < 63 ==> 4 * i < 252`];

    ALL_TAC] THEN

  (*** Clean up ready for the final translation part ***)

  REWRITE_TAC[GE; LE_REFL; ARITH_RULE `a < 1 <=> a = 0`] THEN
  GHOST_INTRO_TAC `zerobias:num` `\s. val(read X21 s)` THEN
  ASM_CASES_TAC `zerobias = 0` THEN ASM_REWRITE_TAC[ENSURES_TRIVIAL] THEN
  EXPAND_TAC "nn'" THEN
  REWRITE_TAC[ARITH_RULE `(n MOD 2 EXP 251) DIV 2 EXP (4 * 63) = 0`] THEN
  REWRITE_TAC[INT_ADD_RID; INT_MUL_RZERO; INT_SUB_RZERO; GROUP_NPOW] THEN
  GHOST_INTRO_TAC `X:num`
   `bignum_from_memory (word_add stackpointer (word 128),4)` THEN
  GHOST_INTRO_TAC `Y:num`
   `bignum_from_memory (word_add stackpointer (word 160),4)` THEN
  GHOST_INTRO_TAC `Z:num`
   `bignum_from_memory (word_add stackpointer (word 192),4)` THEN
  GHOST_INTRO_TAC `W:num`
   `bignum_from_memory (word_add stackpointer (word 224),4)` THEN

  (*** The optional negation based on "flip" ***)

  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN

  BIGNUM_LDIGITIZE_TAC "x_"
   `read (memory :> bytes (word_add stackpointer (word 128),8 * 4)) s0` THEN

  ABBREV_TAC `ntop = (nn DIV 2 EXP 192) MOD 2 EXP 59` THEN
  SUBGOAL_THEN `ntop < 2 EXP 59` ASSUME_TAC THENL
   [EXPAND_TAC "ntop" THEN ARITH_TAC; ALL_TAC] THEN

  SUBGOAL_THEN
   `read (memory :> bytes64 (word_add stackpointer (word 24))) s0 =
    word(2 EXP 63 * bitval flip + ntop)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `word(read (memory :> bytes(stackpointer,8 * 4)) s0 DIV 2 EXP 192):int64`
    THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[ARITH_RULE `192 = 64 * 3`; BIGNUM_FROM_MEMORY_DIV] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_SING; WORD_VAL];
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN EXPAND_TAC "nn'" THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 255 = 2 EXP 192 * 2 EXP 63`] THEN
      SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; GSYM MULT_ASSOC] THEN
      AP_TERM_TAC THEN EXPAND_TAC "ntop" THEN REWRITE_TAC[DIV_MOD] THEN
      ARITH_TAC];
    ALL_TAC] THEN

  ARM_ACCSTEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC [6;8;9;10] (1--18) THEN

  ABBREV_TAC
   `X' =
    read (memory :> bytes(word_add stackpointer (word 128),8 * 4)) s18` THEN

  SUBGOAL_THEN
   `&X':int = if flip then &2 * &p_25519 - &X else &X`
  ASSUME_TAC THENL
   [EXPAND_TAC "X'" THEN CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 63`); WORD_AND_POW2] THEN
    SIMP_TAC[BIT_WORD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIMINDEX_64] THEN
    EXPAND_TAC "ntop" THEN
    REWRITE_TAC[ARITH_RULE `n MOD 2 EXP 59 DIV 2 EXP 63 = 0`] THEN
    REWRITE_TAC[ADD_CLAUSES; ODD_BITVAL; ARITH_LT; ARITH_LE] THEN
    ASM_CASES_TAC `flip:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_CONG_IMP_EQ THEN
    EXISTS_TAC `(&2:int) pow 256` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `x < p2 /\ &0 <= x' /\ x' < n /\ &0 <= x /\ p2 < n
        ==> abs(x' - (p2 - x):int) < n`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[edwards25519_exprojective2]) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_CLAUSES; LE_0] THEN
      REWRITE_TAC[p_25519] THEN BOUNDER_TAC[];
      REWRITE_TAC[REAL_INT_CONGRUENCE; GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]] THEN
    EXPAND_TAC "X" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_25519] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The inlining of modular inverse ***)

  ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (19--20) THEN
  LOCAL_MODINV_TAC 21 THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP(MESON[PRIME_COPRIME_EQ; PRIME_P25519]
   `(bnx = if p_25519 divides n then 0 else inverse_mod p_25519 n)
    ==> coprime(p_25519,n) ==> bnx = inverse_mod p_25519 n`)) THEN
  ABBREV_TAC
   `w_3 =
    read(memory :> bytes(word_add stackpointer (word 224),8 * 4)) s21` THEN

  (*** Final multiplications ***)

  LOCAL_MUL_P25519_TAC 0 ["resx"; "x_3"; "w_3"] THEN
  LOCAL_MUL_P25519_TAC 0 ["resy"; "y_3"; "w_3"] THEN

  (*** Finishing mathematics ***)

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[WORD_RULE `word(8 * 4) = word 32`] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [edwards25519_exprojective2]) THEN
  SPEC_TAC(`group_pow edwards25519_group E_25519 nn`,`pin:int#int`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; edwards25519_exprojective] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN

  ASM_CASES_TAC `Z MOD p_25519 = 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[exprojective; INTEGER_MOD_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `w_3 < p_25519 /\ (Z * w_3 == 1) (mod p_25519)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN MATCH_MP_TAC(TAUT
      `p /\ (q ==> r) /\ (p /\ q ==> s) ==> (p ==> q) ==> r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_P25519; DIVIDES_MOD];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INVERSE_MOD_BOUND] THEN
      REWRITE_TAC[p_25519] THEN CONV_TAC NUM_REDUCE_CONV;
      MESON_TAC[INVERSE_MOD_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (integer_mod_ring p_25519) (&Z rem &p_25519) = &w_3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_CLAUSES; LE_0; INT_OF_NUM_REM] THEN
    CONV_TAC MOD_DOWN_CONV THEN ASM_REWRITE_TAC[GSYM CONG] THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; p_25519];
    ALL_TAC] THEN
    SUBGOAL_THEN `~(&p_25519:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ; p_25519] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `flip:bool` THEN
  ASM_REWRITE_TAC[paired; modular_encode; I_THM; EDWARDS25519_GROUP;
                  edwards_neg; PAIR_EQ; INTEGER_MOD_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM;
                  exprojective] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS_EQ; ring_div] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE);;

let EDWARDS25519_SCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!tables res scalar n pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0xac)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 496),496))
        [(word pc,0x2c44); (word tables,48576); (res,64); (scalar,32)] /\
    nonoverlapping (res,64) (word pc,0x2c44)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards25519_scalarmulbase_mc pc tables) /\
              read PC s = word pc /\
              bytes_loaded s (word tables)
                edwards25519_scalarmulbase_constant_data /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read PC s = returnaddress /\
              bignum_pair_from_memory(res,4) s =
              paired (modular_encode (256,p_25519))
                     (group_pow edwards25519_group E_25519 n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,64);
                      memory :> bytes(word_sub stackpointer (word 496),496)])`,
  REWRITE_TAC[BYTES_LOADED_DATA; fst EDWARDS25519_SCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC EDWARDS25519_SCALARMULBASE_EXEC
    (REWRITE_RULE[BYTES_LOADED_DATA; fst EDWARDS25519_SCALARMULBASE_EXEC]
     EDWARDS25519_SCALARMULBASE_CORRECT)
    `[X19; X20; X21; X22; X23; X24]` 496);;


(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let LOCAL_MODINV_SAFETY_TAC (assump_name:string) (n:int) =
  REMOVE_THEN assump_name (fun safety_th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (edwards25519_scalarmulbase_mc',
          EDWARDS25519_SCALARMULBASE_EXEC,0x196c,
          (GEN_REWRITE_CONV RAND_CONV [bignum_inv_p25519_mc] THENC TRIM_LIST_CONV)
          `TRIM_LIST (12,16) bignum_inv_p25519_mc`,
          safety_th)
        [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
          `pc + 0x196c`; `stackpointer:int64`] n
    THENL [
      EXISTS_E2_TAC(ref
        [`scalar:int64`;`res:int64`;`pc:num`;`stackpointer:int64`;`tables:num`;
         (* inside the loop... *)
         `i:num`;
         `f_ev_loop:int64->int64->num->num->int64->num->(uarch_event)list`]);

      LABEL_TAC assump_name safety_th
    ]
  );;

let full_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`48576`]
    ~keep_maychanges:true
    (assoc "edwards25519_scalarmulbase" subroutine_signatures)
    EDWARDS25519_SCALARMULBASE_CORRECT
    EDWARDS25519_SCALARMULBASE_EXEC;;

let EDWARDS25519_SCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e tables res scalar pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word (pc + 172)) /\
           ALL (nonoverlapping (stackpointer,448))
           [word pc,11332; word tables,48576; res,64; scalar,32] /\
           nonoverlapping (res,64) (word pc,11332)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    (edwards25519_scalarmulbase_mc pc tables) /\
                    read PC s = word (pc + 16) /\
                    bytes_loaded s (word tables)
                    edwards25519_scalarmulbase_constant_data /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 11312) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                         [scalar,32; res,64; stackpointer,448;
                          word tables,48576]
                         [res,64; stackpointer,448]))
               (MAYCHANGE
                [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                           Q20; Q21; Q22; Q23; Q24; Q25; Q31] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE
                [memory :> bytes (res,64); memory :> bytes (stackpointer,448)])`,

  ASSERT_CONCL_TAC full_spec THEN

  (* Prepare the safety theorem of subroutine to be used! This is necessary to
     keep introduction of metavariable in the right order. *)
  ASSUME_CALLEE_SAFETY_TAILED_TAC CORE_INV_P25519_SAFE "H_INV" THEN

  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_epil scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 63 (\i.
            f_ev_loop scalar res tables pc stackpointer i))
          (f_ev_prol scalar res tables pc stackpointer))
    :(uarch_event)list` THEN

  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  REWRITE_TAC[fst EDWARDS25519_SCALARMULBASE_EXEC] THEN
  REWRITE_TAC[BYTES_LOADED_DATA] THEN

  ENSURES_EVENTS_WHILE_UP2_TAC `63` `pc + 0x144` `pc + 0x1924`(*+2 insn *)
   `\i s.
      read (memory :> bytes (word tables,48576)) s =
        num_of_bytelist edwards25519_scalarmulbase_constant_data /\
      read SP s = stackpointer /\
      read X23 s = res /\
      read X19 s = word(tables + 0xc0 + 768 * i) /\
      read X20 s = word (4 * i)` THEN
  REPEAT CONJ_TAC THENL [
    ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--41) THEN
    FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (42--77) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [WORD_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[ARITH]; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The main loop invariant for adding the next table entry ***)

    REPEAT STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (1--183) THEN
    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (184--211) THEN
    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (212--
      (211 + 14(*DOUBLE_TWICE4*) + 16(*SUB_TWICE4*) + 16(*ADD_TWICE4*) +
       172(*MUL_4*) + 172(*MUL_4*) + 172(*MUL_4*) + 16(*SUB_TWICE4*) +
       16(*ADD_TWICE4*) + 16(*SUB_TWICE4*) + 16(*ADD_TWICE4*) +
       172(*MUL_4*) + 172(*MUL_4*) + 172(*MUL_4*) + 172(*MUL_4*))) THEN

    ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (226--228) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [
      REWRITE_TAC[GSYM WORD_ADD] THEN
      MAP_EVERY VAL_INT64_TAC [`4 * i + 4`] THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN
      SIMPLE_ARITH_TAC; ALL_TAC
    ] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
      `val (word_ushr (word (4 * i):int64) 6) = (4 * i) DIV 64`
      SUBST_ALL_TAC THENL [
      REWRITE_TAC[VAL_WORD_USHR] THEN
      IMP_REWRITE_TAC[VAL_WORD;MOD_LT;DIMINDEX_64] THEN
      SIMPLE_ARITH_TAC;
      ALL_TAC
    ] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC] THEN

  (*** Clean up ready for the final translation part ***)

  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (3--20) THEN
  LOCAL_MODINV_SAFETY_TAC "H_INV" 21 THEN
  ARM_STEPS_TAC EDWARDS25519_SCALARMULBASE_EXEC (22--(21+180*2)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN

  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_subr_spec,public_vars = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`48576`]
    ~keep_maychanges:true
    (assoc "edwards25519_scalarmulbase" subroutine_signatures)
    EDWARDS25519_SCALARMULBASE_SUBROUTINE_CORRECT
    EDWARDS25519_SCALARMULBASE_EXEC;;

let EDWARDS25519_SCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e tables res scalar pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word (pc + 172)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 496),496))
           [word pc,11332; word tables,48576; res,64; scalar,32] /\
           nonoverlapping (res,64) (word pc,11332)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc)
                    (edwards25519_scalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                    edwards25519_scalarmulbase_constant_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events scalar res tables pc
                         (word_sub stackpointer (word 496))
                         returnaddress /\
                         memaccess_inbounds e2
                         [scalar,32; res,64;
                          word_sub stackpointer (word 496),496;
                          word tables,48576]
                         [res,64; word_sub stackpointer (word 496),496]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (res,64);
                 memory :> bytes (word_sub stackpointer (word 496),496)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[BYTES_LOADED_DATA; fst EDWARDS25519_SCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC EDWARDS25519_SCALARMULBASE_EXEC
    (REWRITE_RULE[BYTES_LOADED_DATA; fst EDWARDS25519_SCALARMULBASE_EXEC]
     EDWARDS25519_SCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24]` 496 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
