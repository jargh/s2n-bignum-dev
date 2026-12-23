(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication n * P + m * B on edwards448, B the basepoint *)
(* of RFC 8032. NOT CONSTANT-TIME. Interleaved wNAF: width 4 for the input   *)
(* point P with a table of P, 3 P, 5 P, 7 P computed at run time, width 8    *)
(* for B with a precomputed table of B, 3 B, ..., 127 B in (x, y, d * x * y) *)
(* form, extended coordinates and the radix-2^28 NEON field arithmetic of    *)
(* edwards448_scalarmulbase; the point operations are local subroutines.     *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/edwards448_scalarmulbase_r28.ml";;
needs "arm/proofs/utils/p384_scalarmuldouble_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, and the data table from the .rodata section.                    *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf
        "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME.o";;
 ****)

let edwards448_scalarmuldouble_VARIABLE_TIME_mc,
    edwards448_scalarmuldouble_VARIABLE_TIME_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "edwards448_scalarmuldouble_VARIABLE_TIME_table"
      | "_edwards448_scalarmuldouble_VARIABLE_TIME_table"
        -> "edwards448_scalarmuldouble_VARIABLE_TIME_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "edwards448_scalarmuldouble_VARIABLE_TIME_mc"
    "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9b653f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &160))) *)
  w 0xa9015bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90263f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9036bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90473fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9057bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  w 0x6d0627e8;         (* arm_STP D8 D9 SP (Immediate_Offset (iword (&96))) *)
  w 0x6d072fea;         (* arm_STP D10 D11 SP (Immediate_Offset (iword (&112))) *)
  w 0x6d0837ec;         (* arm_STP D12 D13 SP (Immediate_Offset (iword (&128))) *)
  w 0x6d093fee;         (* arm_STP D14 D15 SP (Immediate_Offset (iword (&144))) *)
  w 0xd13fc3ff;         (* arm_SUB SP SP (rvalue (word 4080)) *)
  w 0xf90227e0;         (* arm_STR X0 SP (Immediate_Offset (word 1096)) *)
  w 0xf90203e2;         (* arm_STR X2 SP (Immediate_Offset (word 1024)) *)
  w 0x912fc3e4;         (* arm_ADD X4 SP (rvalue (word 3056)) *)
  w 0xa9401825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9412027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9422829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xf9401821;         (* arm_LDR X1 X1 (Immediate_Offset (word 48)) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9012087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9022889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c81;         (* arm_STP X1 XZR X4 (Immediate_Offset (iword (&48))) *)
  w 0x9130c3e4;         (* arm_ADD X4 SP (rvalue (word 3120)) *)
  w 0xa9401865;         (* arm_LDP X5 X6 X3 (Immediate_Offset (iword (&0))) *)
  w 0xa9412067;         (* arm_LDP X7 X8 X3 (Immediate_Offset (iword (&16))) *)
  w 0xa9422869;         (* arm_LDP X9 X10 X3 (Immediate_Offset (iword (&32))) *)
  w 0xf9401863;         (* arm_LDR X3 X3 (Immediate_Offset (word 48)) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9012087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9022889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c83;         (* arm_STP X3 XZR X4 (Immediate_Offset (iword (&48))) *)
  w 0x912183e0;         (* arm_ADD X0 SP (rvalue (word 2144)) *)
  w 0x912fc3e1;         (* arm_ADD X1 SP (rvalue (word 3056)) *)
  w 0xd2800082;         (* arm_MOV X2 (rvalue (word 4)) *)
  w 0x9400053b;         (* arm_BL (word 5356) *)
  w 0x9128a3e0;         (* arm_ADD X0 SP (rvalue (word 2600)) *)
  w 0x9130c3e1;         (* arm_ADD X1 SP (rvalue (word 3120)) *)
  w 0xd2800102;         (* arm_MOV X2 (rvalue (word 8)) *)
  w 0x94000537;         (* arm_BL (word 5340) *)
  ADRP (mk_var("edwards448_scalarmuldouble_VARIABLE_TIME_table_data",`:num`),0,156,2);
  ADD_rri64 (mk_var("edwards448_scalarmuldouble_VARIABLE_TIME_table_data",`:num`),0,2,2);
  w 0xf90207e2;         (* arm_STR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x910803e0;         (* arm_ADD X0 SP (rvalue (word 512)) *)
  w 0xf94203e4;         (* arm_LDR X4 SP (Immediate_Offset (word 1024)) *)
  w 0xa9401885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9412087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9422889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xf940188b;         (* arm_LDR X11 X4 (Immediate_Offset (word 48)) *)
  w 0x9240dcac;         (* arm_AND X12 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0c5;         (* arm_EXTR X5 X6 X5 56 *)
  w 0x9240dca5;         (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c6c0e6;         (* arm_EXTR X6 X7 X6 48 *)
  w 0x9240dcc6;         (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c7a107;         (* arm_EXTR X7 X8 X7 40 *)
  w 0x9240dce7;         (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c88128;         (* arm_EXTR X8 X9 X8 32 *)
  w 0x9240dd08;         (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  w 0x93c96149;         (* arm_EXTR X9 X10 X9 24 *)
  w 0x9240dd29;         (* arm_AND X9 X9 (rvalue (word 72057594037927935)) *)
  w 0x93ca416a;         (* arm_EXTR X10 X11 X10 16 *)
  w 0x9240dd4a;         (* arm_AND X10 X10 (rvalue (word 72057594037927935)) *)
  w 0xd348fd6b;         (* arm_LSR X11 X11 8 *)
  w 0x92406d8d;         (* arm_AND X13 X12 (rvalue (word 268435455)) *)
  w 0xd35cfd8c;         (* arm_LSR X12 X12 28 *)
  w 0xaa0c81ac;         (* arm_ORR X12 X13 (Shiftedreg X12 LSL 32) *)
  w 0x92406cad;         (* arm_AND X13 X5 (rvalue (word 268435455)) *)
  w 0xd35cfca5;         (* arm_LSR X5 X5 28 *)
  w 0xaa0581a5;         (* arm_ORR X5 X13 (Shiftedreg X5 LSL 32) *)
  w 0x92406ccd;         (* arm_AND X13 X6 (rvalue (word 268435455)) *)
  w 0xd35cfcc6;         (* arm_LSR X6 X6 28 *)
  w 0xaa0681a6;         (* arm_ORR X6 X13 (Shiftedreg X6 LSL 32) *)
  w 0x92406ced;         (* arm_AND X13 X7 (rvalue (word 268435455)) *)
  w 0xd35cfce7;         (* arm_LSR X7 X7 28 *)
  w 0xaa0781a7;         (* arm_ORR X7 X13 (Shiftedreg X7 LSL 32) *)
  w 0x92406d0d;         (* arm_AND X13 X8 (rvalue (word 268435455)) *)
  w 0xd35cfd08;         (* arm_LSR X8 X8 28 *)
  w 0xaa0881a8;         (* arm_ORR X8 X13 (Shiftedreg X8 LSL 32) *)
  w 0x92406d2d;         (* arm_AND X13 X9 (rvalue (word 268435455)) *)
  w 0xd35cfd29;         (* arm_LSR X9 X9 28 *)
  w 0xaa0981a9;         (* arm_ORR X9 X13 (Shiftedreg X9 LSL 32) *)
  w 0x92406d4d;         (* arm_AND X13 X10 (rvalue (word 268435455)) *)
  w 0xd35cfd4a;         (* arm_LSR X10 X10 28 *)
  w 0xaa0a81aa;         (* arm_ORR X10 X13 (Shiftedreg X10 LSL 32) *)
  w 0x92406d6d;         (* arm_AND X13 X11 (rvalue (word 268435455)) *)
  w 0xd35cfd6b;         (* arm_LSR X11 X11 28 *)
  w 0xaa0b81ab;         (* arm_ORR X11 X13 (Shiftedreg X11 LSL 32) *)
  w 0xa900140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9439885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&56))) *)
  w 0xa944a087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&72))) *)
  w 0xa945a889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&88))) *)
  w 0xf9403484;         (* arm_LDR X4 X4 (Immediate_Offset (word 104)) *)
  w 0x9240dcab;         (* arm_AND X11 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0c5;         (* arm_EXTR X5 X6 X5 56 *)
  w 0x9240dca5;         (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c6c0e6;         (* arm_EXTR X6 X7 X6 48 *)
  w 0x9240dcc6;         (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c7a107;         (* arm_EXTR X7 X8 X7 40 *)
  w 0x9240dce7;         (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c88128;         (* arm_EXTR X8 X9 X8 32 *)
  w 0x9240dd08;         (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  w 0x93c96149;         (* arm_EXTR X9 X10 X9 24 *)
  w 0x9240dd29;         (* arm_AND X9 X9 (rvalue (word 72057594037927935)) *)
  w 0x93ca408a;         (* arm_EXTR X10 X4 X10 16 *)
  w 0x9240dd4a;         (* arm_AND X10 X10 (rvalue (word 72057594037927935)) *)
  w 0xd348fc84;         (* arm_LSR X4 X4 8 *)
  w 0x92406d6c;         (* arm_AND X12 X11 (rvalue (word 268435455)) *)
  w 0xd35cfd6b;         (* arm_LSR X11 X11 28 *)
  w 0xaa0b818b;         (* arm_ORR X11 X12 (Shiftedreg X11 LSL 32) *)
  w 0x92406cac;         (* arm_AND X12 X5 (rvalue (word 268435455)) *)
  w 0xd35cfca5;         (* arm_LSR X5 X5 28 *)
  w 0xaa058185;         (* arm_ORR X5 X12 (Shiftedreg X5 LSL 32) *)
  w 0x92406ccc;         (* arm_AND X12 X6 (rvalue (word 268435455)) *)
  w 0xd35cfcc6;         (* arm_LSR X6 X6 28 *)
  w 0xaa068186;         (* arm_ORR X6 X12 (Shiftedreg X6 LSL 32) *)
  w 0x92406cec;         (* arm_AND X12 X7 (rvalue (word 268435455)) *)
  w 0xd35cfce7;         (* arm_LSR X7 X7 28 *)
  w 0xaa078187;         (* arm_ORR X7 X12 (Shiftedreg X7 LSL 32) *)
  w 0x92406d0c;         (* arm_AND X12 X8 (rvalue (word 268435455)) *)
  w 0xd35cfd08;         (* arm_LSR X8 X8 28 *)
  w 0xaa088188;         (* arm_ORR X8 X12 (Shiftedreg X8 LSL 32) *)
  w 0x92406d2c;         (* arm_AND X12 X9 (rvalue (word 268435455)) *)
  w 0xd35cfd29;         (* arm_LSR X9 X9 28 *)
  w 0xaa098189;         (* arm_ORR X9 X12 (Shiftedreg X9 LSL 32) *)
  w 0x92406d4c;         (* arm_AND X12 X10 (rvalue (word 268435455)) *)
  w 0xd35cfd4a;         (* arm_LSR X10 X10 28 *)
  w 0xaa0a818a;         (* arm_ORR X10 X12 (Shiftedreg X10 LSL 32) *)
  w 0x92406c8c;         (* arm_AND X12 X4 (rvalue (word 268435455)) *)
  w 0xd35cfc84;         (* arm_LSR X4 X4 28 *)
  w 0xaa048184;         (* arm_ORR X4 X12 (Shiftedreg X4 LSL 32) *)
  w 0xa904140b;         (* arm_STP X11 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9051c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9062408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa907100a;         (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&112))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0x91000001;         (* arm_ADD X1 X0 (rvalue (word 0)) *)
  w 0x91010002;         (* arm_ADD X2 X0 (rvalue (word 64)) *)
  w 0x94001724;         (* arm_BL (word 23696) *)
  w 0xa95017e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa90c1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa95117e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa90d1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa95217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90e1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90f1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&240))) *)
  w 0xf94207e2;         (* arm_LDR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x91400c42;         (* arm_ADD X2 X2 (rvalue (word 12288)) *)
  w 0x91030001;         (* arm_ADD X1 X0 (rvalue (word 192)) *)
  w 0x94001718;         (* arm_BL (word 23648) *)
  w 0x912fc3e4;         (* arm_ADD X4 SP (rvalue (word 3056)) *)
  w 0xa9401805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9411805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9421805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9431805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&48))) *)
  w 0xa9441805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&64))) *)
  w 0xa9451805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&80))) *)
  w 0xa9461805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&96))) *)
  w 0xa9471805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&112))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9081885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&128))) *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9091885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&144))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90a1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&160))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90b1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&176))) *)
  w 0xa9481805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&192))) *)
  w 0xa9491805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&240))) *)
  w 0x940004bb;         (* arm_BL (word 4844) *)
  w 0xf94207e2;         (* arm_LDR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x91400c42;         (* arm_ADD X2 X2 (rvalue (word 12288)) *)
  w 0x91030001;         (* arm_ADD X1 X0 (rvalue (word 192)) *)
  w 0x940016f2;         (* arm_BL (word 23496) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9101404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9111404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9121404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9131404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9141404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9151404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9161404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9171404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa95017e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9181404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95117e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9191404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91a1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa91b1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa91c1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa91d1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa91e1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa91f1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&496))) *)
  w 0xf94203e4;         (* arm_LDR X4 SP (Immediate_Offset (word 1024)) *)
  w 0xa9401885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9412087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9422889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xf940188b;         (* arm_LDR X11 X4 (Immediate_Offset (word 48)) *)
  w 0x9240dcac;         (* arm_AND X12 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0c5;         (* arm_EXTR X5 X6 X5 56 *)
  w 0x9240dca5;         (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c6c0e6;         (* arm_EXTR X6 X7 X6 48 *)
  w 0x9240dcc6;         (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c7a107;         (* arm_EXTR X7 X8 X7 40 *)
  w 0x9240dce7;         (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c88128;         (* arm_EXTR X8 X9 X8 32 *)
  w 0x9240dd08;         (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  w 0x93c96149;         (* arm_EXTR X9 X10 X9 24 *)
  w 0x9240dd29;         (* arm_AND X9 X9 (rvalue (word 72057594037927935)) *)
  w 0x93ca416a;         (* arm_EXTR X10 X11 X10 16 *)
  w 0x9240dd4a;         (* arm_AND X10 X10 (rvalue (word 72057594037927935)) *)
  w 0xd348fd6b;         (* arm_LSR X11 X11 8 *)
  w 0x92406d8d;         (* arm_AND X13 X12 (rvalue (word 268435455)) *)
  w 0xd35cfd8c;         (* arm_LSR X12 X12 28 *)
  w 0xaa0c81ac;         (* arm_ORR X12 X13 (Shiftedreg X12 LSL 32) *)
  w 0x92406cad;         (* arm_AND X13 X5 (rvalue (word 268435455)) *)
  w 0xd35cfca5;         (* arm_LSR X5 X5 28 *)
  w 0xaa0581a5;         (* arm_ORR X5 X13 (Shiftedreg X5 LSL 32) *)
  w 0x92406ccd;         (* arm_AND X13 X6 (rvalue (word 268435455)) *)
  w 0xd35cfcc6;         (* arm_LSR X6 X6 28 *)
  w 0xaa0681a6;         (* arm_ORR X6 X13 (Shiftedreg X6 LSL 32) *)
  w 0x92406ced;         (* arm_AND X13 X7 (rvalue (word 268435455)) *)
  w 0xd35cfce7;         (* arm_LSR X7 X7 28 *)
  w 0xaa0781a7;         (* arm_ORR X7 X13 (Shiftedreg X7 LSL 32) *)
  w 0x92406d0d;         (* arm_AND X13 X8 (rvalue (word 268435455)) *)
  w 0xd35cfd08;         (* arm_LSR X8 X8 28 *)
  w 0xaa0881a8;         (* arm_ORR X8 X13 (Shiftedreg X8 LSL 32) *)
  w 0x92406d2d;         (* arm_AND X13 X9 (rvalue (word 268435455)) *)
  w 0xd35cfd29;         (* arm_LSR X9 X9 28 *)
  w 0xaa0981a9;         (* arm_ORR X9 X13 (Shiftedreg X9 LSL 32) *)
  w 0x92406d4d;         (* arm_AND X13 X10 (rvalue (word 268435455)) *)
  w 0xd35cfd4a;         (* arm_LSR X10 X10 28 *)
  w 0xaa0a81aa;         (* arm_ORR X10 X13 (Shiftedreg X10 LSL 32) *)
  w 0x92406d6d;         (* arm_AND X13 X11 (rvalue (word 268435455)) *)
  w 0xd35cfd6b;         (* arm_LSR X11 X11 28 *)
  w 0xaa0b81ab;         (* arm_ORR X11 X13 (Shiftedreg X11 LSL 32) *)
  w 0xa900140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9439885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&56))) *)
  w 0xa944a087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&72))) *)
  w 0xa945a889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&88))) *)
  w 0xf9403484;         (* arm_LDR X4 X4 (Immediate_Offset (word 104)) *)
  w 0x9240dcab;         (* arm_AND X11 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0c5;         (* arm_EXTR X5 X6 X5 56 *)
  w 0x9240dca5;         (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c6c0e6;         (* arm_EXTR X6 X7 X6 48 *)
  w 0x9240dcc6;         (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c7a107;         (* arm_EXTR X7 X8 X7 40 *)
  w 0x9240dce7;         (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c88128;         (* arm_EXTR X8 X9 X8 32 *)
  w 0x9240dd08;         (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  w 0x93c96149;         (* arm_EXTR X9 X10 X9 24 *)
  w 0x9240dd29;         (* arm_AND X9 X9 (rvalue (word 72057594037927935)) *)
  w 0x93ca408a;         (* arm_EXTR X10 X4 X10 16 *)
  w 0x9240dd4a;         (* arm_AND X10 X10 (rvalue (word 72057594037927935)) *)
  w 0xd348fc84;         (* arm_LSR X4 X4 8 *)
  w 0x92406d6c;         (* arm_AND X12 X11 (rvalue (word 268435455)) *)
  w 0xd35cfd6b;         (* arm_LSR X11 X11 28 *)
  w 0xaa0b818b;         (* arm_ORR X11 X12 (Shiftedreg X11 LSL 32) *)
  w 0x92406cac;         (* arm_AND X12 X5 (rvalue (word 268435455)) *)
  w 0xd35cfca5;         (* arm_LSR X5 X5 28 *)
  w 0xaa058185;         (* arm_ORR X5 X12 (Shiftedreg X5 LSL 32) *)
  w 0x92406ccc;         (* arm_AND X12 X6 (rvalue (word 268435455)) *)
  w 0xd35cfcc6;         (* arm_LSR X6 X6 28 *)
  w 0xaa068186;         (* arm_ORR X6 X12 (Shiftedreg X6 LSL 32) *)
  w 0x92406cec;         (* arm_AND X12 X7 (rvalue (word 268435455)) *)
  w 0xd35cfce7;         (* arm_LSR X7 X7 28 *)
  w 0xaa078187;         (* arm_ORR X7 X12 (Shiftedreg X7 LSL 32) *)
  w 0x92406d0c;         (* arm_AND X12 X8 (rvalue (word 268435455)) *)
  w 0xd35cfd08;         (* arm_LSR X8 X8 28 *)
  w 0xaa088188;         (* arm_ORR X8 X12 (Shiftedreg X8 LSL 32) *)
  w 0x92406d2c;         (* arm_AND X12 X9 (rvalue (word 268435455)) *)
  w 0xd35cfd29;         (* arm_LSR X9 X9 28 *)
  w 0xaa098189;         (* arm_ORR X9 X12 (Shiftedreg X9 LSL 32) *)
  w 0x92406d4c;         (* arm_AND X12 X10 (rvalue (word 268435455)) *)
  w 0xd35cfd4a;         (* arm_LSR X10 X10 28 *)
  w 0xaa0a818a;         (* arm_ORR X10 X12 (Shiftedreg X10 LSL 32) *)
  w 0x92406c8c;         (* arm_AND X12 X4 (rvalue (word 268435455)) *)
  w 0xd35cfc84;         (* arm_LSR X4 X4 28 *)
  w 0xaa048184;         (* arm_ORR X4 X12 (Shiftedreg X4 LSL 32) *)
  w 0xa904140b;         (* arm_STP X11 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9051c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9062408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa907100a;         (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&112))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0x91000001;         (* arm_ADD X1 X0 (rvalue (word 0)) *)
  w 0x91010002;         (* arm_ADD X2 X0 (rvalue (word 64)) *)
  w 0x9400166d;         (* arm_BL (word 22964) *)
  w 0xa95017e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&256))) *)
  w 0xa90c1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa95117e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0xa90d1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa95217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90e1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90f1404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&240))) *)
  w 0x94000937;         (* arm_BL (word 9436) *)
  w 0xf94207e2;         (* arm_LDR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x91400c42;         (* arm_ADD X2 X2 (rvalue (word 12288)) *)
  w 0x91030001;         (* arm_ADD X1 X0 (rvalue (word 192)) *)
  w 0x94001660;         (* arm_BL (word 22912) *)
  w 0x912fc3e4;         (* arm_ADD X4 SP (rvalue (word 3056)) *)
  w 0x91040084;         (* arm_ADD X4 X4 (rvalue (word 256)) *)
  w 0xa9401805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9411805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9421805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9431805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&48))) *)
  w 0xa9441805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&64))) *)
  w 0xa9451805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&80))) *)
  w 0xa9461805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&96))) *)
  w 0xa9471805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&112))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9081885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&128))) *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9091885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&144))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90a1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&160))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90b1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&176))) *)
  w 0xa9481805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&192))) *)
  w 0xa9491805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&240))) *)
  w 0x94000910;         (* arm_BL (word 9280) *)
  w 0xf94207e2;         (* arm_LDR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x91400c42;         (* arm_ADD X2 X2 (rvalue (word 12288)) *)
  w 0x91030001;         (* arm_ADD X1 X0 (rvalue (word 192)) *)
  w 0x94001639;         (* arm_BL (word 22756) *)
  w 0x912fc3e4;         (* arm_ADD X4 SP (rvalue (word 3056)) *)
  w 0x91080084;         (* arm_ADD X4 X4 (rvalue (word 512)) *)
  w 0xa9401805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9411805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9421805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9431805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&48))) *)
  w 0xa9441805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&64))) *)
  w 0xa9451805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&80))) *)
  w 0xa9461805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&96))) *)
  w 0xa9471805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&112))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9081885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&128))) *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9091885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&144))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90a1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&160))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90b1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&176))) *)
  w 0xa9481805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&192))) *)
  w 0xa9491805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&240))) *)
  w 0x940008e9;         (* arm_BL (word 9124) *)
  w 0xf94207e2;         (* arm_LDR X2 SP (Immediate_Offset (word 1032)) *)
  w 0x91400c42;         (* arm_ADD X2 X2 (rvalue (word 12288)) *)
  w 0x91030001;         (* arm_ADD X1 X0 (rvalue (word 192)) *)
  w 0x94001612;         (* arm_BL (word 22600) *)
  w 0x912fc3e4;         (* arm_ADD X4 SP (rvalue (word 3056)) *)
  w 0x910c0084;         (* arm_ADD X4 X4 (rvalue (word 768)) *)
  w 0xa9401805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9411805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9421805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9431805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&48))) *)
  w 0xa9441805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&64))) *)
  w 0xa9451805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&80))) *)
  w 0xa9461805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&96))) *)
  w 0xa9471805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&112))) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9081885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&128))) *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9091885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&144))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa90a1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&160))) *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0xa90b1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&176))) *)
  w 0xa9481805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&192))) *)
  w 0xa9491805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&240))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9007c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9017c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9027c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9047c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9057c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9067c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9077c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90c7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&192))) *)
  w 0xa90d7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&208))) *)
  w 0xa90e7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&224))) *)
  w 0xa90f7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&240))) *)
  w 0xd2803801;         (* arm_MOV X1 (rvalue (word 448)) *)
  w 0xf9020be1;         (* arm_STR X1 SP (Immediate_Offset (word 1040)) *)
  w 0x940003a1;         (* arm_BL (word 3716) *)
  w 0xf9420be1;         (* arm_LDR X1 SP (Immediate_Offset (word 1040)) *)
  w 0x912183e2;         (* arm_ADD X2 SP (rvalue (word 2144)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xb4000123;         (* arm_CBZ X3 (word 36) *)
  w 0xeb1f007f;         (* arm_CMP X3 XZR *)
  w 0xda835464;         (* arm_CNEG X4 X3 Condition_MI *)
  w 0xda9f53e2;         (* arm_CSETM X2 Condition_MI *)
  w 0xd341fc84;         (* arm_LSR X4 X4 1 *)
  w 0x912fc3e1;         (* arm_ADD X1 SP (rvalue (word 3056)) *)
  w 0x8b042021;         (* arm_ADD X1 X1 (Shiftedreg X4 LSL 8) *)
  w 0x9400172a;         (* arm_BL (word 23720) *)
  w 0x940008a3;         (* arm_BL (word 8844) *)
  w 0xf9420be1;         (* arm_LDR X1 SP (Immediate_Offset (word 1040)) *)
  w 0x9128a3e2;         (* arm_ADD X2 SP (rvalue (word 2600)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xb4000143;         (* arm_CBZ X3 (word 40) *)
  w 0xeb1f007f;         (* arm_CMP X3 XZR *)
  w 0xda835464;         (* arm_CNEG X4 X3 Condition_MI *)
  w 0xda9f53e2;         (* arm_CSETM X2 Condition_MI *)
  w 0xd341fc84;         (* arm_LSR X4 X4 1 *)
  w 0xf94207e1;         (* arm_LDR X1 SP (Immediate_Offset (word 1032)) *)
  w 0x8b040484;         (* arm_ADD X4 X4 (Shiftedreg X4 LSL 1) *)
  w 0x8b041821;         (* arm_ADD X1 X1 (Shiftedreg X4 LSL 6) *)
  w 0x94001767;         (* arm_BL (word 23964) *)
  w 0x94000fcb;         (* arm_BL (word 16172) *)
  w 0xf9420be1;         (* arm_LDR X1 SP (Immediate_Offset (word 1040)) *)
  w 0xf1000421;         (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  w 0xf9020be1;         (* arm_STR X1 SP (Immediate_Offset (word 1040)) *)
  w 0x54fffc62;         (* arm_BCS (word 2097036) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9411c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9422408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9432c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0x92407c8c;         (* arm_AND X12 X4 (rvalue (word 4294967295)) *)
  w 0xd360fc84;         (* arm_LSR X4 X4 32 *)
  w 0x8b047184;         (* arm_ADD X4 X12 (Shiftedreg X4 LSL 28) *)
  w 0x92407cac;         (* arm_AND X12 X5 (rvalue (word 4294967295)) *)
  w 0xd360fca5;         (* arm_LSR X5 X5 32 *)
  w 0x8b057185;         (* arm_ADD X5 X12 (Shiftedreg X5 LSL 28) *)
  w 0x92407ccc;         (* arm_AND X12 X6 (rvalue (word 4294967295)) *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0x8b067186;         (* arm_ADD X6 X12 (Shiftedreg X6 LSL 28) *)
  w 0x92407cec;         (* arm_AND X12 X7 (rvalue (word 4294967295)) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0x8b077187;         (* arm_ADD X7 X12 (Shiftedreg X7 LSL 28) *)
  w 0x92407d0c;         (* arm_AND X12 X8 (rvalue (word 4294967295)) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0x8b087188;         (* arm_ADD X8 X12 (Shiftedreg X8 LSL 28) *)
  w 0x92407d2c;         (* arm_AND X12 X9 (rvalue (word 4294967295)) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0x8b097189;         (* arm_ADD X9 X12 (Shiftedreg X9 LSL 28) *)
  w 0x92407d4c;         (* arm_AND X12 X10 (rvalue (word 4294967295)) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0x8b0a718a;         (* arm_ADD X10 X12 (Shiftedreg X10 LSL 28) *)
  w 0x92407d6c;         (* arm_AND X12 X11 (rvalue (word 4294967295)) *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x8b0b718b;         (* arm_ADD X11 X12 (Shiftedreg X11 LSL 28) *)
  w 0xa9001404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9462408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9472c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
  w 0x92407c8c;         (* arm_AND X12 X4 (rvalue (word 4294967295)) *)
  w 0xd360fc84;         (* arm_LSR X4 X4 32 *)
  w 0x8b047184;         (* arm_ADD X4 X12 (Shiftedreg X4 LSL 28) *)
  w 0x92407cac;         (* arm_AND X12 X5 (rvalue (word 4294967295)) *)
  w 0xd360fca5;         (* arm_LSR X5 X5 32 *)
  w 0x8b057185;         (* arm_ADD X5 X12 (Shiftedreg X5 LSL 28) *)
  w 0x92407ccc;         (* arm_AND X12 X6 (rvalue (word 4294967295)) *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0x8b067186;         (* arm_ADD X6 X12 (Shiftedreg X6 LSL 28) *)
  w 0x92407cec;         (* arm_AND X12 X7 (rvalue (word 4294967295)) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0x8b077187;         (* arm_ADD X7 X12 (Shiftedreg X7 LSL 28) *)
  w 0x92407d0c;         (* arm_AND X12 X8 (rvalue (word 4294967295)) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0x8b087188;         (* arm_ADD X8 X12 (Shiftedreg X8 LSL 28) *)
  w 0x92407d2c;         (* arm_AND X12 X9 (rvalue (word 4294967295)) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0x8b097189;         (* arm_ADD X9 X12 (Shiftedreg X9 LSL 28) *)
  w 0x92407d4c;         (* arm_AND X12 X10 (rvalue (word 4294967295)) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0x8b0a718a;         (* arm_ADD X10 X12 (Shiftedreg X10 LSL 28) *)
  w 0x92407d6c;         (* arm_AND X12 X11 (rvalue (word 4294967295)) *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x8b0b718b;         (* arm_ADD X11 X12 (Shiftedreg X11 LSL 28) *)
  w 0xa9041404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9051c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9062408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9072c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9491c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa94a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa94b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&176))) *)
  w 0x92407c8c;         (* arm_AND X12 X4 (rvalue (word 4294967295)) *)
  w 0xd360fc84;         (* arm_LSR X4 X4 32 *)
  w 0x8b047184;         (* arm_ADD X4 X12 (Shiftedreg X4 LSL 28) *)
  w 0x92407cac;         (* arm_AND X12 X5 (rvalue (word 4294967295)) *)
  w 0xd360fca5;         (* arm_LSR X5 X5 32 *)
  w 0x8b057185;         (* arm_ADD X5 X12 (Shiftedreg X5 LSL 28) *)
  w 0x92407ccc;         (* arm_AND X12 X6 (rvalue (word 4294967295)) *)
  w 0xd360fcc6;         (* arm_LSR X6 X6 32 *)
  w 0x8b067186;         (* arm_ADD X6 X12 (Shiftedreg X6 LSL 28) *)
  w 0x92407cec;         (* arm_AND X12 X7 (rvalue (word 4294967295)) *)
  w 0xd360fce7;         (* arm_LSR X7 X7 32 *)
  w 0x8b077187;         (* arm_ADD X7 X12 (Shiftedreg X7 LSL 28) *)
  w 0x92407d0c;         (* arm_AND X12 X8 (rvalue (word 4294967295)) *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0x8b087188;         (* arm_ADD X8 X12 (Shiftedreg X8 LSL 28) *)
  w 0x92407d2c;         (* arm_AND X12 X9 (rvalue (word 4294967295)) *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0x8b097189;         (* arm_ADD X9 X12 (Shiftedreg X9 LSL 28) *)
  w 0x92407d4c;         (* arm_AND X12 X10 (rvalue (word 4294967295)) *)
  w 0xd360fd4a;         (* arm_LSR X10 X10 32 *)
  w 0x8b0a718a;         (* arm_ADD X10 X12 (Shiftedreg X10 LSL 28) *)
  w 0x92407d6c;         (* arm_AND X12 X11 (rvalue (word 4294967295)) *)
  w 0xd360fd6b;         (* arm_LSR X11 X11 32 *)
  w 0x8b0b718b;         (* arm_ADD X11 X12 (Shiftedreg X11 LSL 28) *)
  w 0xa9081404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9091c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b2c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9491c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa94a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa94b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&176))) *)
  w 0xd378fd6c;         (* arm_LSR X12 X11 56 *)
  w 0xd2c0002d;         (* arm_MOVZ X13 (word 1) 32 *)
  w 0xab05e084;         (* arm_ADDS X4 X4 (Shiftedreg X5 LSL 56) *)
  w 0xd348fca5;         (* arm_LSR X5 X5 8 *)
  w 0xd3503cce;         (* arm_LSL X14 X6 48 *)
  w 0xba0e00a5;         (* arm_ADCS X5 X5 X14 *)
  w 0xd350fcc6;         (* arm_LSR X6 X6 16 *)
  w 0xd3585cee;         (* arm_LSL X14 X7 40 *)
  w 0xba0e00c6;         (* arm_ADCS X6 X6 X14 *)
  w 0xd358fce7;         (* arm_LSR X7 X7 24 *)
  w 0xd3607d0e;         (* arm_LSL X14 X8 32 *)
  w 0xba0e00e7;         (* arm_ADCS X7 X7 X14 *)
  w 0xd360fd08;         (* arm_LSR X8 X8 32 *)
  w 0xd3689d2e;         (* arm_LSL X14 X9 24 *)
  w 0xba0e0108;         (* arm_ADCS X8 X8 X14 *)
  w 0xd368fd29;         (* arm_LSR X9 X9 40 *)
  w 0xd370bd4e;         (* arm_LSL X14 X10 16 *)
  w 0xba0e0129;         (* arm_ADCS X9 X9 X14 *)
  w 0xd370fd4a;         (* arm_LSR X10 X10 48 *)
  w 0xd378dd6b;         (* arm_LSL X11 X11 8 *)
  w 0xba0b014a;         (* arm_ADCS X10 X10 X11 *)
  w 0x9a1f018b;         (* arm_ADC X11 X12 XZR *)
  w 0xd3607d6c;         (* arm_LSL X12 X11 32 *)
  w 0xab0b0084;         (* arm_ADDS X4 X4 X11 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba0c00e7;         (* arm_ADCS X7 X7 X12 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a9f21ab;         (* arm_CSEL X11 X13 XZR Condition_CS *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0x9a0b00e7;         (* arm_ADC X7 X7 X11 *)
  w 0x911183eb;         (* arm_ADD X11 SP (rvalue (word 1120)) *)
  w 0xa9001564;         (* arm_STP X4 X5 X11 (Immediate_Offset (iword (&0))) *)
  w 0xa9011d66;         (* arm_STP X6 X7 X11 (Immediate_Offset (iword (&16))) *)
  w 0xa9022568;         (* arm_STP X8 X9 X11 (Immediate_Offset (iword (&32))) *)
  w 0xf900196a;         (* arm_STR X10 X11 (Immediate_Offset (word 48)) *)
  w 0x911183e0;         (* arm_ADD X0 SP (rvalue (word 1120)) *)
  w 0x911183e1;         (* arm_ADD X1 SP (rvalue (word 1120)) *)
  w 0x94001715;         (* arm_BL (word 23636) *)
  w 0x910803e0;         (* arm_ADD X0 SP (rvalue (word 512)) *)
  w 0x911183e4;         (* arm_ADD X4 SP (rvalue (word 1120)) *)
  w 0xa9401885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9412087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9422889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xf9401884;         (* arm_LDR X4 X4 (Immediate_Offset (word 48)) *)
  w 0x9240dcab;         (* arm_AND X11 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0c5;         (* arm_EXTR X5 X6 X5 56 *)
  w 0x9240dca5;         (* arm_AND X5 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c6c0e6;         (* arm_EXTR X6 X7 X6 48 *)
  w 0x9240dcc6;         (* arm_AND X6 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c7a107;         (* arm_EXTR X7 X8 X7 40 *)
  w 0x9240dce7;         (* arm_AND X7 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c88128;         (* arm_EXTR X8 X9 X8 32 *)
  w 0x9240dd08;         (* arm_AND X8 X8 (rvalue (word 72057594037927935)) *)
  w 0x93c96149;         (* arm_EXTR X9 X10 X9 24 *)
  w 0x9240dd29;         (* arm_AND X9 X9 (rvalue (word 72057594037927935)) *)
  w 0x93ca408a;         (* arm_EXTR X10 X4 X10 16 *)
  w 0x9240dd4a;         (* arm_AND X10 X10 (rvalue (word 72057594037927935)) *)
  w 0xd348fc84;         (* arm_LSR X4 X4 8 *)
  w 0xa90817eb;         (* arm_STP X11 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b13ea;         (* arm_STP X10 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9411c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9422408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9432c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa94837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b080095;         (* arm_ADD X21 X4 X8 *)
  w 0x8b0900b6;         (* arm_ADD X22 X5 X9 *)
  w 0x8b0a00d7;         (* arm_ADD X23 X6 X10 *)
  w 0x8b0b00f8;         (* arm_ADD X24 X7 X11 *)
  w 0x8b100199;         (* arm_ADD X25 X12 X16 *)
  w 0x8b1101ba;         (* arm_ADD X26 X13 X17 *)
  w 0x8b1301db;         (* arm_ADD X27 X14 X19 *)
  w 0x8b1401fc;         (* arm_ADD X28 X15 X20 *)
  w 0xa9005bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90163f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9026bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90373fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7c9d;         (* arm_MUL X29 X4 X12 *)
  w 0x9bcc7c84;         (* arm_UMULH X4 X4 X12 *)
  w 0x9b0f7cac;         (* arm_MUL X12 X5 X15 *)
  w 0x9bcf7ca5;         (* arm_UMULH X5 X5 X15 *)
  w 0xeb0c03ac;         (* arm_SUBS X12 X29 X12 *)
  w 0xda050085;         (* arm_SBC X5 X4 X5 *)
  w 0x9b0e7ccf;         (* arm_MUL X15 X6 X14 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xeb0f018c;         (* arm_SUBS X12 X12 X15 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0x9b0d7ce6;         (* arm_MUL X6 X7 X13 *)
  w 0x9bcd7ce7;         (* arm_UMULH X7 X7 X13 *)
  w 0xeb060186;         (* arm_SUBS X6 X12 X6 *)
  w 0xda0700a5;         (* arm_SBC X5 X5 X7 *)
  w 0x9b1c7ec7;         (* arm_MUL X7 X22 X28 *)
  w 0x9bdc7ecc;         (* arm_UMULH X12 X22 X28 *)
  w 0x9b1b7eed;         (* arm_MUL X13 X23 X27 *)
  w 0x9bdb7eee;         (* arm_UMULH X14 X23 X27 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a0e018c;         (* arm_ADC X12 X12 X14 *)
  w 0x9b1a7f0d;         (* arm_MUL X13 X24 X26 *)
  w 0x9bda7f0e;         (* arm_UMULH X14 X24 X26 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a0e018c;         (* arm_ADC X12 X12 X14 *)
  w 0xab0700c6;         (* arm_ADDS X6 X6 X7 *)
  w 0x9a0c00a5;         (* arm_ADC X5 X5 X12 *)
  w 0xeb1d00e7;         (* arm_SUBS X7 X7 X29 *)
  w 0xda040184;         (* arm_SBC X4 X12 X4 *)
  w 0x9b197eac;         (* arm_MUL X12 X21 X25 *)
  w 0x9bd97ead;         (* arm_UMULH X13 X21 X25 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b107d0c;         (* arm_MUL X12 X8 X16 *)
  w 0x9bd07d08;         (* arm_UMULH X8 X8 X16 *)
  w 0xab0c00c6;         (* arm_ADDS X6 X6 X12 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x9b147d28;         (* arm_MUL X8 X9 X20 *)
  w 0x9bd47d29;         (* arm_UMULH X9 X9 X20 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b137d48;         (* arm_MUL X8 X10 X19 *)
  w 0x9bd37d49;         (* arm_UMULH X9 X10 X19 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b117d68;         (* arm_MUL X8 X11 X17 *)
  w 0x9bd17d69;         (* arm_UMULH X9 X11 X17 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9240dcc8;         (* arm_AND X8 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c6e0a5;         (* arm_EXTR X5 X5 X6 56 *)
  w 0x9240dce6;         (* arm_AND X6 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c7e084;         (* arm_EXTR X4 X4 X7 56 *)
  w 0xa9402407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9412c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b0d7d2e;         (* arm_MUL X14 X9 X13 *)
  w 0x9bcd7d29;         (* arm_UMULH X9 X9 X13 *)
  w 0xeb0e014d;         (* arm_SUBS X13 X10 X14 *)
  w 0xda0900e9;         (* arm_SBC X9 X7 X9 *)
  w 0x9b0c7d6e;         (* arm_MUL X14 X11 X12 *)
  w 0x9bcc7d6b;         (* arm_UMULH X11 X11 X12 *)
  w 0xeb0e01ac;         (* arm_SUBS X12 X13 X14 *)
  w 0xda0b0129;         (* arm_SBC X9 X9 X11 *)
  w 0xa94137eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9433fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0x9b0e7daf;         (* arm_MUL X15 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0f020e;         (* arm_ADDS X14 X16 X15 *)
  w 0x9a0d016b;         (* arm_ADC X11 X11 X13 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0xeb0a01ca;         (* arm_SUBS X10 X14 X10 *)
  w 0xda070167;         (* arm_SBC X7 X11 X7 *)
  w 0xa94037eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9423fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10014a;         (* arm_ADDS X10 X10 X16 *)
  w 0x9a0b00e7;         (* arm_ADC X7 X7 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0x9a0d00e7;         (* arm_ADC X7 X7 X13 *)
  w 0xa942340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa943340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa94b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b0f7d90;         (* arm_MUL X16 X12 X15 *)
  w 0x9bcf7d8c;         (* arm_UMULH X12 X12 X15 *)
  w 0xab10014a;         (* arm_ADDS X10 X10 X16 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x9b0e7dac;         (* arm_MUL X12 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0c014a;         (* arm_ADDS X10 X10 X12 *)
  w 0x9a0d00e7;         (* arm_ADC X7 X7 X13 *)
  w 0xab050165;         (* arm_ADDS X5 X11 X5 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x9240dcab;         (* arm_AND X11 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e125;         (* arm_EXTR X5 X9 X5 56 *)
  w 0xab040144;         (* arm_ADDS X4 X10 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc89;         (* arm_AND X9 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa9402807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9414410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9b0c7cf3;         (* arm_MUL X19 X7 X12 *)
  w 0x9bcc7ce7;         (* arm_UMULH X7 X7 X12 *)
  w 0x9b0f7d4c;         (* arm_MUL X12 X10 X15 *)
  w 0x9bcf7d4a;         (* arm_UMULH X10 X10 X15 *)
  w 0xab0c026c;         (* arm_ADDS X12 X19 X12 *)
  w 0x9a0a00e7;         (* arm_ADC X7 X7 X10 *)
  w 0x9b0e7e0a;         (* arm_MUL X10 X16 X14 *)
  w 0x9bce7e0e;         (* arm_UMULH X14 X16 X14 *)
  w 0xab0a018a;         (* arm_ADDS X10 X12 X10 *)
  w 0x9a0e00e7;         (* arm_ADC X7 X7 X14 *)
  w 0x9b0d7e2c;         (* arm_MUL X12 X17 X13 *)
  w 0x9bcd7e2d;         (* arm_UMULH X13 X17 X13 *)
  w 0xeb0c014c;         (* arm_SUBS X12 X10 X12 *)
  w 0xda0d00ed;         (* arm_SBC X13 X7 X13 *)
  w 0xa9413fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b117df3;         (* arm_MUL X19 X15 X17 *)
  w 0x9bd17def;         (* arm_UMULH X15 X15 X17 *)
  w 0xab13018c;         (* arm_ADDS X12 X12 X19 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0xeb0a026a;         (* arm_SUBS X10 X19 X10 *)
  w 0xda0701e7;         (* arm_SBC X7 X15 X7 *)
  w 0xa94047ef;         (* arm_LDP X15 X17 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b107df5;         (* arm_MUL X21 X15 X16 *)
  w 0x9bd07def;         (* arm_UMULH X15 X15 X16 *)
  w 0xab15014a;         (* arm_ADDS X10 X10 X21 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0x9b147e2f;         (* arm_MUL X15 X17 X20 *)
  w 0x9bd47e30;         (* arm_UMULH X16 X17 X20 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0x9a1000e7;         (* arm_ADC X7 X7 X16 *)
  w 0x9b137dcf;         (* arm_MUL X15 X14 X19 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0x9a0e00e7;         (* arm_ADC X7 X7 X14 *)
  w 0xa9423c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9435815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9b107dd7;         (* arm_MUL X23 X14 X16 *)
  w 0x9bd07dce;         (* arm_UMULH X14 X14 X16 *)
  w 0xab17018c;         (* arm_ADDS X12 X12 X23 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0x9b147dee;         (* arm_MUL X14 X15 X20 *)
  w 0x9bd47def;         (* arm_UMULH X15 X15 X20 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0x9b137eae;         (* arm_MUL X14 X21 X19 *)
  w 0x9bd37eaf;         (* arm_UMULH X15 X21 X19 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0x9b117ece;         (* arm_MUL X14 X22 X17 *)
  w 0x9bd17ecf;         (* arm_UMULH X15 X22 X17 *)
  w 0xab0e014a;         (* arm_ADDS X10 X10 X14 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0xab050185;         (* arm_ADDS X5 X12 X5 *)
  w 0x9a1f01ac;         (* arm_ADC X12 X13 XZR *)
  w 0x9240dcad;         (* arm_AND X13 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e185;         (* arm_EXTR X5 X12 X5 56 *)
  w 0xab040144;         (* arm_ADDS X4 X10 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc8a;         (* arm_AND X10 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa9403007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9414410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa94853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0f7cf5;         (* arm_MUL X21 X7 X15 *)
  w 0x9bcf7ce7;         (* arm_UMULH X7 X7 X15 *)
  w 0x9b0e7d8f;         (* arm_MUL X15 X12 X14 *)
  w 0x9bce7d8c;         (* arm_UMULH X12 X12 X14 *)
  w 0xab0f02ae;         (* arm_ADDS X14 X21 X15 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x9b147e0c;         (* arm_MUL X12 X16 X20 *)
  w 0x9bd47e0f;         (* arm_UMULH X15 X16 X20 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0x9b137e2e;         (* arm_MUL X14 X17 X19 *)
  w 0x9bd37e2f;         (* arm_UMULH X15 X17 X19 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0xa9403fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94153f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9425bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b117dd7;         (* arm_MUL X23 X14 X17 *)
  w 0x9bd17dce;         (* arm_UMULH X14 X14 X17 *)
  w 0x9b107df1;         (* arm_MUL X17 X15 X16 *)
  w 0x9bd07def;         (* arm_UMULH X15 X15 X16 *)
  w 0xab1102f0;         (* arm_ADDS X16 X23 X17 *)
  w 0x9a0f01ce;         (* arm_ADC X14 X14 X15 *)
  w 0x9b167e6f;         (* arm_MUL X15 X19 X22 *)
  w 0x9bd67e71;         (* arm_UMULH X17 X19 X22 *)
  w 0xab0f020f;         (* arm_ADDS X15 X16 X15 *)
  w 0x9a1101ce;         (* arm_ADC X14 X14 X17 *)
  w 0x9b157e90;         (* arm_MUL X16 X20 X21 *)
  w 0x9bd57e91;         (* arm_UMULH X17 X20 X21 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0x9a1101ce;         (* arm_ADC X14 X14 X17 *)
  w 0xeb0c01ef;         (* arm_SUBS X15 X15 X12 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xa9424410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9435815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa94a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b147e19;         (* arm_MUL X25 X16 X20 *)
  w 0x9bd47e10;         (* arm_UMULH X16 X16 X20 *)
  w 0xab19018c;         (* arm_ADDS X12 X12 X25 *)
  w 0x9a1000e7;         (* arm_ADC X7 X7 X16 *)
  w 0x9b137e30;         (* arm_MUL X16 X17 X19 *)
  w 0x9bd37e31;         (* arm_UMULH X17 X17 X19 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0x9b187eb0;         (* arm_MUL X16 X21 X24 *)
  w 0x9bd87eb1;         (* arm_UMULH X17 X21 X24 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0x9b177ed0;         (* arm_MUL X16 X22 X23 *)
  w 0x9bd77ed1;         (* arm_UMULH X17 X22 X23 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0xab050185;         (* arm_ADDS X5 X12 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dcac;         (* arm_AND X12 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0e5;         (* arm_EXTR X5 X7 X5 56 *)
  w 0xa90d33ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&208))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90f33ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa90c13e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90e17e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9462408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9472c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa94837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b080095;         (* arm_ADD X21 X4 X8 *)
  w 0x8b0900b6;         (* arm_ADD X22 X5 X9 *)
  w 0x8b0a00d7;         (* arm_ADD X23 X6 X10 *)
  w 0x8b0b00f8;         (* arm_ADD X24 X7 X11 *)
  w 0x8b100199;         (* arm_ADD X25 X12 X16 *)
  w 0x8b1101ba;         (* arm_ADD X26 X13 X17 *)
  w 0x8b1301db;         (* arm_ADD X27 X14 X19 *)
  w 0x8b1401fc;         (* arm_ADD X28 X15 X20 *)
  w 0xa9005bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90163f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9026bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90373fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7c9d;         (* arm_MUL X29 X4 X12 *)
  w 0x9bcc7c84;         (* arm_UMULH X4 X4 X12 *)
  w 0x9b0f7cac;         (* arm_MUL X12 X5 X15 *)
  w 0x9bcf7ca5;         (* arm_UMULH X5 X5 X15 *)
  w 0xeb0c03ac;         (* arm_SUBS X12 X29 X12 *)
  w 0xda050085;         (* arm_SBC X5 X4 X5 *)
  w 0x9b0e7ccf;         (* arm_MUL X15 X6 X14 *)
  w 0x9bce7cc6;         (* arm_UMULH X6 X6 X14 *)
  w 0xeb0f018c;         (* arm_SUBS X12 X12 X15 *)
  w 0xda0600a5;         (* arm_SBC X5 X5 X6 *)
  w 0x9b0d7ce6;         (* arm_MUL X6 X7 X13 *)
  w 0x9bcd7ce7;         (* arm_UMULH X7 X7 X13 *)
  w 0xeb060186;         (* arm_SUBS X6 X12 X6 *)
  w 0xda0700a5;         (* arm_SBC X5 X5 X7 *)
  w 0x9b1c7ec7;         (* arm_MUL X7 X22 X28 *)
  w 0x9bdc7ecc;         (* arm_UMULH X12 X22 X28 *)
  w 0x9b1b7eed;         (* arm_MUL X13 X23 X27 *)
  w 0x9bdb7eee;         (* arm_UMULH X14 X23 X27 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a0e018c;         (* arm_ADC X12 X12 X14 *)
  w 0x9b1a7f0d;         (* arm_MUL X13 X24 X26 *)
  w 0x9bda7f0e;         (* arm_UMULH X14 X24 X26 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a0e018c;         (* arm_ADC X12 X12 X14 *)
  w 0xab0700c6;         (* arm_ADDS X6 X6 X7 *)
  w 0x9a0c00a5;         (* arm_ADC X5 X5 X12 *)
  w 0xeb1d00e7;         (* arm_SUBS X7 X7 X29 *)
  w 0xda040184;         (* arm_SBC X4 X12 X4 *)
  w 0x9b197eac;         (* arm_MUL X12 X21 X25 *)
  w 0x9bd97ead;         (* arm_UMULH X13 X21 X25 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b107d0c;         (* arm_MUL X12 X8 X16 *)
  w 0x9bd07d08;         (* arm_UMULH X8 X8 X16 *)
  w 0xab0c00c6;         (* arm_ADDS X6 X6 X12 *)
  w 0x9a0800a5;         (* arm_ADC X5 X5 X8 *)
  w 0x9b147d28;         (* arm_MUL X8 X9 X20 *)
  w 0x9bd47d29;         (* arm_UMULH X9 X9 X20 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b137d48;         (* arm_MUL X8 X10 X19 *)
  w 0x9bd37d49;         (* arm_UMULH X9 X10 X19 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b117d68;         (* arm_MUL X8 X11 X17 *)
  w 0x9bd17d69;         (* arm_UMULH X9 X11 X17 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9240dcc8;         (* arm_AND X8 X6 (rvalue (word 72057594037927935)) *)
  w 0x93c6e0a5;         (* arm_EXTR X5 X5 X6 56 *)
  w 0x9240dce6;         (* arm_AND X6 X7 (rvalue (word 72057594037927935)) *)
  w 0x93c7e084;         (* arm_EXTR X4 X4 X7 56 *)
  w 0xa9442407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9452c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b0d7d2e;         (* arm_MUL X14 X9 X13 *)
  w 0x9bcd7d29;         (* arm_UMULH X9 X9 X13 *)
  w 0xeb0e014d;         (* arm_SUBS X13 X10 X14 *)
  w 0xda0900e9;         (* arm_SBC X9 X7 X9 *)
  w 0x9b0c7d6e;         (* arm_MUL X14 X11 X12 *)
  w 0x9bcc7d6b;         (* arm_UMULH X11 X11 X12 *)
  w 0xeb0e01ac;         (* arm_SUBS X12 X13 X14 *)
  w 0xda0b0129;         (* arm_SBC X9 X9 X11 *)
  w 0xa94137eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9433fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0x9b0e7daf;         (* arm_MUL X15 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0f020e;         (* arm_ADDS X14 X16 X15 *)
  w 0x9a0d016b;         (* arm_ADC X11 X11 X13 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0xeb0a01ca;         (* arm_SUBS X10 X14 X10 *)
  w 0xda070167;         (* arm_SBC X7 X11 X7 *)
  w 0xa94037eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9423fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10014a;         (* arm_ADDS X10 X10 X16 *)
  w 0x9a0b00e7;         (* arm_ADC X7 X7 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b014a;         (* arm_ADDS X10 X10 X11 *)
  w 0x9a0d00e7;         (* arm_ADC X7 X7 X13 *)
  w 0xa946340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa947340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa94b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b0f7d90;         (* arm_MUL X16 X12 X15 *)
  w 0x9bcf7d8c;         (* arm_UMULH X12 X12 X15 *)
  w 0xab10014a;         (* arm_ADDS X10 X10 X16 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x9b0e7dac;         (* arm_MUL X12 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0c014a;         (* arm_ADDS X10 X10 X12 *)
  w 0x9a0d00e7;         (* arm_ADC X7 X7 X13 *)
  w 0xab050165;         (* arm_ADDS X5 X11 X5 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x9240dcab;         (* arm_AND X11 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e125;         (* arm_EXTR X5 X9 X5 56 *)
  w 0xab040144;         (* arm_ADDS X4 X10 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc89;         (* arm_AND X9 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa9442807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9454410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7cf3;         (* arm_MUL X19 X7 X12 *)
  w 0x9bcc7ce7;         (* arm_UMULH X7 X7 X12 *)
  w 0x9b0f7d4c;         (* arm_MUL X12 X10 X15 *)
  w 0x9bcf7d4a;         (* arm_UMULH X10 X10 X15 *)
  w 0xab0c026c;         (* arm_ADDS X12 X19 X12 *)
  w 0x9a0a00e7;         (* arm_ADC X7 X7 X10 *)
  w 0x9b0e7e0a;         (* arm_MUL X10 X16 X14 *)
  w 0x9bce7e0e;         (* arm_UMULH X14 X16 X14 *)
  w 0xab0a018a;         (* arm_ADDS X10 X12 X10 *)
  w 0x9a0e00e7;         (* arm_ADC X7 X7 X14 *)
  w 0x9b0d7e2c;         (* arm_MUL X12 X17 X13 *)
  w 0x9bcd7e2d;         (* arm_UMULH X13 X17 X13 *)
  w 0xeb0c014c;         (* arm_SUBS X12 X10 X12 *)
  w 0xda0d00ed;         (* arm_SBC X13 X7 X13 *)
  w 0xa9413fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b117df3;         (* arm_MUL X19 X15 X17 *)
  w 0x9bd17def;         (* arm_UMULH X15 X15 X17 *)
  w 0xab13018c;         (* arm_ADDS X12 X12 X19 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0xeb0a026a;         (* arm_SUBS X10 X19 X10 *)
  w 0xda0701e7;         (* arm_SBC X7 X15 X7 *)
  w 0xa94047ef;         (* arm_LDP X15 X17 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94253f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b107df5;         (* arm_MUL X21 X15 X16 *)
  w 0x9bd07def;         (* arm_UMULH X15 X15 X16 *)
  w 0xab15014a;         (* arm_ADDS X10 X10 X21 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0x9b147e2f;         (* arm_MUL X15 X17 X20 *)
  w 0x9bd47e30;         (* arm_UMULH X16 X17 X20 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0x9a1000e7;         (* arm_ADC X7 X7 X16 *)
  w 0x9b137dcf;         (* arm_MUL X15 X14 X19 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0x9a0e00e7;         (* arm_ADC X7 X7 X14 *)
  w 0xa9463c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9475815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&112))) *)
  w 0x9b107dd7;         (* arm_MUL X23 X14 X16 *)
  w 0x9bd07dce;         (* arm_UMULH X14 X14 X16 *)
  w 0xab17018c;         (* arm_ADDS X12 X12 X23 *)
  w 0x9a0e01ad;         (* arm_ADC X13 X13 X14 *)
  w 0x9b147dee;         (* arm_MUL X14 X15 X20 *)
  w 0x9bd47def;         (* arm_UMULH X15 X15 X20 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0x9b137eae;         (* arm_MUL X14 X21 X19 *)
  w 0x9bd37eaf;         (* arm_UMULH X15 X21 X19 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f01ad;         (* arm_ADC X13 X13 X15 *)
  w 0x9b117ece;         (* arm_MUL X14 X22 X17 *)
  w 0x9bd17ecf;         (* arm_UMULH X15 X22 X17 *)
  w 0xab0e014a;         (* arm_ADDS X10 X10 X14 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0xab050185;         (* arm_ADDS X5 X12 X5 *)
  w 0x9a1f01ac;         (* arm_ADC X12 X13 XZR *)
  w 0x9240dcad;         (* arm_AND X13 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e185;         (* arm_EXTR X5 X12 X5 56 *)
  w 0xab040144;         (* arm_ADDS X4 X10 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc8a;         (* arm_AND X10 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa9443007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9454410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa94853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0f7cf5;         (* arm_MUL X21 X7 X15 *)
  w 0x9bcf7ce7;         (* arm_UMULH X7 X7 X15 *)
  w 0x9b0e7d8f;         (* arm_MUL X15 X12 X14 *)
  w 0x9bce7d8c;         (* arm_UMULH X12 X12 X14 *)
  w 0xab0f02ae;         (* arm_ADDS X14 X21 X15 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x9b147e0c;         (* arm_MUL X12 X16 X20 *)
  w 0x9bd47e0f;         (* arm_UMULH X15 X16 X20 *)
  w 0xab0c01cc;         (* arm_ADDS X12 X14 X12 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0x9b137e2e;         (* arm_MUL X14 X17 X19 *)
  w 0x9bd37e2f;         (* arm_UMULH X15 X17 X19 *)
  w 0xab0e018c;         (* arm_ADDS X12 X12 X14 *)
  w 0x9a0f00e7;         (* arm_ADC X7 X7 X15 *)
  w 0xa9403fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94347f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94153f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9425bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b117dd7;         (* arm_MUL X23 X14 X17 *)
  w 0x9bd17dce;         (* arm_UMULH X14 X14 X17 *)
  w 0x9b107df1;         (* arm_MUL X17 X15 X16 *)
  w 0x9bd07def;         (* arm_UMULH X15 X15 X16 *)
  w 0xab1102f0;         (* arm_ADDS X16 X23 X17 *)
  w 0x9a0f01ce;         (* arm_ADC X14 X14 X15 *)
  w 0x9b167e6f;         (* arm_MUL X15 X19 X22 *)
  w 0x9bd67e71;         (* arm_UMULH X17 X19 X22 *)
  w 0xab0f020f;         (* arm_ADDS X15 X16 X15 *)
  w 0x9a1101ce;         (* arm_ADC X14 X14 X17 *)
  w 0x9b157e90;         (* arm_MUL X16 X20 X21 *)
  w 0x9bd57e91;         (* arm_UMULH X17 X20 X21 *)
  w 0xab1001ef;         (* arm_ADDS X15 X15 X16 *)
  w 0x9a1101ce;         (* arm_ADC X14 X14 X17 *)
  w 0xeb0c01ef;         (* arm_SUBS X15 X15 X12 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xa9464410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9475815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa94a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b147e19;         (* arm_MUL X25 X16 X20 *)
  w 0x9bd47e10;         (* arm_UMULH X16 X16 X20 *)
  w 0xab19018c;         (* arm_ADDS X12 X12 X25 *)
  w 0x9a1000e7;         (* arm_ADC X7 X7 X16 *)
  w 0x9b137e30;         (* arm_MUL X16 X17 X19 *)
  w 0x9bd37e31;         (* arm_UMULH X17 X17 X19 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0x9b187eb0;         (* arm_MUL X16 X21 X24 *)
  w 0x9bd87eb1;         (* arm_UMULH X17 X21 X24 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0x9b177ed0;         (* arm_MUL X16 X22 X23 *)
  w 0x9bd77ed1;         (* arm_UMULH X17 X22 X23 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a1100e7;         (* arm_ADC X7 X7 X17 *)
  w 0xab050185;         (* arm_ADDS X5 X12 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dcac;         (* arm_AND X12 X5 (rvalue (word 72057594037927935)) *)
  w 0x93c5e0e5;         (* arm_EXTR X5 X7 X5 56 *)
  w 0xa91133ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&272))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa91333ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&304))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa91013e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91217e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&288))) *)
  w 0xf94227e4;         (* arm_LDR X4 SP (Immediate_Offset (word 1096)) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&240))) *)
  w 0xd378fd8d;         (* arm_LSR X13 X12 56 *)
  w 0xd2c0002e;         (* arm_MOVZ X14 (word 1) 32 *)
  w 0xab06e0a5;         (* arm_ADDS X5 X5 (Shiftedreg X6 LSL 56) *)
  w 0xd348fcc6;         (* arm_LSR X6 X6 8 *)
  w 0xd3503cef;         (* arm_LSL X15 X7 48 *)
  w 0xba0f00c6;         (* arm_ADCS X6 X6 X15 *)
  w 0xd350fce7;         (* arm_LSR X7 X7 16 *)
  w 0xd3585d0f;         (* arm_LSL X15 X8 40 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0xd358fd08;         (* arm_LSR X8 X8 24 *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd3689d4f;         (* arm_LSL X15 X10 24 *)
  w 0xba0f0129;         (* arm_ADCS X9 X9 X15 *)
  w 0xd368fd4a;         (* arm_LSR X10 X10 40 *)
  w 0xd370bd6f;         (* arm_LSL X15 X11 16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xd370fd6b;         (* arm_LSR X11 X11 48 *)
  w 0xd378dd8c;         (* arm_LSL X12 X12 8 *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9a1f01ac;         (* arm_ADC X12 X13 XZR *)
  w 0xd3607d8d;         (* arm_LSL X13 X12 32 *)
  w 0xab0c00a5;         (* arm_ADDS X5 X5 X12 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a9f21cc;         (* arm_CSEL X12 X14 XZR Condition_CS *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a0c0108;         (* arm_ADC X8 X8 X12 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0x92c0002d;         (* arm_MOVN X13 (word 1) 32 *)
  w 0xeb0c00ae;         (* arm_SUBS X14 X5 X12 *)
  w 0xfa0c00cf;         (* arm_SBCS X15 X6 X12 *)
  w 0xfa0c00f0;         (* arm_SBCS X16 X7 X12 *)
  w 0xfa0d010d;         (* arm_SBCS X13 X8 X13 *)
  w 0xfa0c0131;         (* arm_SBCS X17 X9 X12 *)
  w 0xfa0c0153;         (* arm_SBCS X19 X10 X12 *)
  w 0xfa0c016c;         (* arm_SBCS X12 X11 X12 *)
  w 0x9a8e30a5;         (* arm_CSEL X5 X5 X14 Condition_CC *)
  w 0x9a8f30c6;         (* arm_CSEL X6 X6 X15 Condition_CC *)
  w 0x9a9030e7;         (* arm_CSEL X7 X7 X16 Condition_CC *)
  w 0x9a8d3108;         (* arm_CSEL X8 X8 X13 Condition_CC *)
  w 0x9a913129;         (* arm_CSEL X9 X9 X17 Condition_CC *)
  w 0x9a93314a;         (* arm_CSEL X10 X10 X19 Condition_CC *)
  w 0x9a8c316b;         (* arm_CSEL X11 X11 X12 Condition_CC *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9012087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9022889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xf900188b;         (* arm_STR X11 X4 (Immediate_Offset (word 48)) *)
  w 0xa9501be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&304))) *)
  w 0xd378fd8d;         (* arm_LSR X13 X12 56 *)
  w 0xd2c0002e;         (* arm_MOVZ X14 (word 1) 32 *)
  w 0xab06e0a5;         (* arm_ADDS X5 X5 (Shiftedreg X6 LSL 56) *)
  w 0xd348fcc6;         (* arm_LSR X6 X6 8 *)
  w 0xd3503cef;         (* arm_LSL X15 X7 48 *)
  w 0xba0f00c6;         (* arm_ADCS X6 X6 X15 *)
  w 0xd350fce7;         (* arm_LSR X7 X7 16 *)
  w 0xd3585d0f;         (* arm_LSL X15 X8 40 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0xd358fd08;         (* arm_LSR X8 X8 24 *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xd360fd29;         (* arm_LSR X9 X9 32 *)
  w 0xd3689d4f;         (* arm_LSL X15 X10 24 *)
  w 0xba0f0129;         (* arm_ADCS X9 X9 X15 *)
  w 0xd368fd4a;         (* arm_LSR X10 X10 40 *)
  w 0xd370bd6f;         (* arm_LSL X15 X11 16 *)
  w 0xba0f014a;         (* arm_ADCS X10 X10 X15 *)
  w 0xd370fd6b;         (* arm_LSR X11 X11 48 *)
  w 0xd378dd8c;         (* arm_LSL X12 X12 8 *)
  w 0xba0c016b;         (* arm_ADCS X11 X11 X12 *)
  w 0x9a1f01ac;         (* arm_ADC X12 X13 XZR *)
  w 0xd3607d8d;         (* arm_LSL X13 X12 32 *)
  w 0xab0c00a5;         (* arm_ADDS X5 X5 X12 *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0x9a9f21cc;         (* arm_CSEL X12 X14 XZR Condition_CS *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x9a0c0108;         (* arm_ADC X8 X8 X12 *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0x92c0002d;         (* arm_MOVN X13 (word 1) 32 *)
  w 0xeb0c00ae;         (* arm_SUBS X14 X5 X12 *)
  w 0xfa0c00cf;         (* arm_SBCS X15 X6 X12 *)
  w 0xfa0c00f0;         (* arm_SBCS X16 X7 X12 *)
  w 0xfa0d010d;         (* arm_SBCS X13 X8 X13 *)
  w 0xfa0c0131;         (* arm_SBCS X17 X9 X12 *)
  w 0xfa0c0153;         (* arm_SBCS X19 X10 X12 *)
  w 0xfa0c016c;         (* arm_SBCS X12 X11 X12 *)
  w 0x9a8e30a5;         (* arm_CSEL X5 X5 X14 Condition_CC *)
  w 0x9a8f30c6;         (* arm_CSEL X6 X6 X15 Condition_CC *)
  w 0x9a9030e7;         (* arm_CSEL X7 X7 X16 Condition_CC *)
  w 0x9a8d3108;         (* arm_CSEL X8 X8 X13 Condition_CC *)
  w 0x9a913129;         (* arm_CSEL X9 X9 X17 Condition_CC *)
  w 0x9a93314a;         (* arm_CSEL X10 X10 X19 Condition_CC *)
  w 0x9a8c316b;         (* arm_CSEL X11 X11 X12 Condition_CC *)
  w 0xa9039885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&56))) *)
  w 0xa904a087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&72))) *)
  w 0xa905a889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&88))) *)
  w 0xf900348b;         (* arm_STR X11 X4 (Immediate_Offset (word 104)) *)
  w 0x913fc3ff;         (* arm_ADD SP SP (rvalue (word 4080)) *)
  w 0x6d493fee;         (* arm_LDP D14 D15 SP (Immediate_Offset (iword (&144))) *)
  w 0x6d4837ec;         (* arm_LDP D12 D13 SP (Immediate_Offset (iword (&128))) *)
  w 0x6d472fea;         (* arm_LDP D10 D11 SP (Immediate_Offset (iword (&112))) *)
  w 0x6d4627e8;         (* arm_LDP D8 D9 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9457bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94473fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9436bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94263f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9415bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa8ca53f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&160))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd2800023;         (* arm_MOV X3 (rvalue (word 1)) *)
  w 0x9ac22064;         (* arm_LSLV X4 X3 X2 *)
  w 0xd1000445;         (* arm_SUB X5 X2 (rvalue (word 1)) *)
  w 0x9ac52065;         (* arm_LSLV X5 X3 X5 *)
  w 0xd1000486;         (* arm_SUB X6 X4 (rvalue (word 1)) *)
  w 0xf9400027;         (* arm_LDR X7 X1 (Immediate_Offset (word 0)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xaa1f03e8;         (* arm_MOV X8 XZR *)
  w 0x8a0500e9;         (* arm_AND X9 X7 X5 *)
  w 0xcb0904ea;         (* arm_SUB X10 X7 (Shiftedreg X9 LSL 1) *)
  w 0xd341fceb;         (* arm_LSR X11 X7 1 *)
  w 0xf24000ff;         (* arm_TST X7 (rvalue (word 1)) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a8b1127;         (* arm_CSEL X7 X9 X11 Condition_NE *)
  w 0x3828680a;         (* arm_STRB W10 X0 (Register_Offset X8) *)
  w 0x8b02010c;         (* arm_ADD X12 X8 X2 *)
  w 0xd346fd8d;         (* arm_LSR X13 X12 6 *)
  w 0xf86d782e;         (* arm_LDR X14 X1 (Shiftreg_Offset X13 3) *)
  w 0x9acc25ce;         (* arm_LSRV X14 X14 X12 *)
  w 0x924001ce;         (* arm_AND X14 X14 (rvalue (word 1)) *)
  w 0xcb0e03ee;         (* arm_NEG X14 X14 *)
  w 0x8a0501ce;         (* arm_AND X14 X14 X5 *)
  w 0x8b0e00e7;         (* arm_ADD X7 X7 X14 *)
  w 0x91000508;         (* arm_ADD X8 X8 (rvalue (word 1)) *)
  w 0xf107051f;         (* arm_CMP X8 (rvalue (word 449)) *)
  w 0x54fffde1;         (* arm_BNE (word 2097084) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x4ea58507;         (* arm_ADD_VEC Q7 Q8 Q5 32 128 *)
  w 0x4ea28409;         (* arm_ADD_VEC Q9 Q0 Q2 32 128 *)
  w 0x4ea6848a;         (* arm_ADD_VEC Q10 Q4 Q6 32 128 *)
  w 0x4ea3842b;         (* arm_ADD_VEC Q11 Q1 Q3 32 128 *)
  w 0x6eabc0ec;         (* arm_UMULL2_VEC Q12 Q7 Q11 32 *)
  w 0x6eabc0ed;         (* arm_UMULL2_VEC Q13 Q7 Q11 32 *)
  w 0x2eab812c;         (* arm_UMLAL_VEC Q12 Q9 Q11 32 *)
  w 0x2eab812d;         (* arm_UMLAL_VEC Q13 Q9 Q11 32 *)
  w 0x6eabc12e;         (* arm_UMULL2_VEC Q14 Q9 Q11 32 *)
  w 0x6eabc12f;         (* arm_UMULL2_VEC Q15 Q9 Q11 32 *)
  w 0x2eab814e;         (* arm_UMLAL_VEC Q14 Q10 Q11 32 *)
  w 0x2eab814f;         (* arm_UMLAL_VEC Q15 Q10 Q11 32 *)
  w 0x6eabc150;         (* arm_UMULL2_VEC Q16 Q10 Q11 32 *)
  w 0x6eabc151;         (* arm_UMULL2_VEC Q17 Q10 Q11 32 *)
  w 0x2eabc0f2;         (* arm_UMULL_VEC Q18 Q7 Q11 32 *)
  w 0x6eaa812c;         (* arm_UMLAL2_VEC Q12 Q9 Q10 32 *)
  w 0x6eaa812d;         (* arm_UMLAL2_VEC Q13 Q9 Q10 32 *)
  w 0x2eaa80f1;         (* arm_UMLAL_VEC Q17 Q7 Q10 32 *)
  w 0x6eaa80f2;         (* arm_UMLAL2_VEC Q18 Q7 Q10 32 *)
  w 0x2eaa8132;         (* arm_UMLAL_VEC Q18 Q9 Q10 32 *)
  w 0x6ea380ad;         (* arm_UMLAL2_VEC Q13 Q5 Q3 32 *)
  w 0x2ea3804d;         (* arm_UMLAL_VEC Q13 Q2 Q3 32 *)
  w 0x6ea3804f;         (* arm_UMLAL2_VEC Q15 Q2 Q3 32 *)
  w 0x2ea380cf;         (* arm_UMLAL_VEC Q15 Q6 Q3 32 *)
  w 0x6ea380d1;         (* arm_UMLAL2_VEC Q17 Q6 Q3 32 *)
  w 0x2ea3c0b3;         (* arm_UMULL_VEC Q19 Q5 Q3 32 *)
  w 0x6ea6804d;         (* arm_UMLAL2_VEC Q13 Q2 Q6 32 *)
  w 0x2ea680b0;         (* arm_UMLAL_VEC Q16 Q5 Q6 32 *)
  w 0x6ea680b3;         (* arm_UMLAL2_VEC Q19 Q5 Q6 32 *)
  w 0x2ea68053;         (* arm_UMLAL_VEC Q19 Q2 Q6 32 *)
  w 0x2ea280ae;         (* arm_UMLAL_VEC Q14 Q5 Q2 32 *)
  w 0x6ea280b0;         (* arm_UMLAL2_VEC Q16 Q5 Q2 32 *)
  w 0x2ea980ef;         (* arm_UMLAL_VEC Q15 Q7 Q9 32 *)
  w 0x6ea980f1;         (* arm_UMLAL2_VEC Q17 Q7 Q9 32 *)
  w 0x2ea18113;         (* arm_UMLAL_VEC Q19 Q8 Q1 32 *)
  w 0x6ea1a10c;         (* arm_UMLSL2_VEC Q12 Q8 Q1 32 *)
  w 0x2ea1a00c;         (* arm_UMLSL_VEC Q12 Q0 Q1 32 *)
  w 0x6ea1a00e;         (* arm_UMLSL2_VEC Q14 Q0 Q1 32 *)
  w 0x2ea1a08e;         (* arm_UMLSL_VEC Q14 Q4 Q1 32 *)
  w 0x6ea1a090;         (* arm_UMLSL2_VEC Q16 Q4 Q1 32 *)
  w 0x2ea1a112;         (* arm_UMLSL_VEC Q18 Q8 Q1 32 *)
  w 0x2ea48110;         (* arm_UMLAL_VEC Q16 Q8 Q4 32 *)
  w 0x6ea48113;         (* arm_UMLAL2_VEC Q19 Q8 Q4 32 *)
  w 0x2ea48013;         (* arm_UMLAL_VEC Q19 Q0 Q4 32 *)
  w 0x6ea4a00c;         (* arm_UMLSL2_VEC Q12 Q0 Q4 32 *)
  w 0x2ea4a111;         (* arm_UMLSL_VEC Q17 Q8 Q4 32 *)
  w 0x6ea4a112;         (* arm_UMLSL2_VEC Q18 Q8 Q4 32 *)
  w 0x2ea4a012;         (* arm_UMLSL_VEC Q18 Q0 Q4 32 *)
  w 0x2ea0810e;         (* arm_UMLAL_VEC Q14 Q8 Q0 32 *)
  w 0x6ea08110;         (* arm_UMLAL2_VEC Q16 Q8 Q0 32 *)
  w 0x2ea0a10f;         (* arm_UMLSL_VEC Q15 Q8 Q0 32 *)
  w 0x6ea0a111;         (* arm_UMLSL2_VEC Q17 Q8 Q0 32 *)
  w 0x4eec858c;         (* arm_ADD_VEC Q12 Q12 Q12 64 128 *)
  w 0x4eed85ad;         (* arm_ADD_VEC Q13 Q13 Q13 64 128 *)
  w 0x4eee85ce;         (* arm_ADD_VEC Q14 Q14 Q14 64 128 *)
  w 0x4eef85ef;         (* arm_ADD_VEC Q15 Q15 Q15 64 128 *)
  w 0x4ef08610;         (* arm_ADD_VEC Q16 Q16 Q16 64 128 *)
  w 0x4ef18631;         (* arm_ADD_VEC Q17 Q17 Q17 64 128 *)
  w 0x4ef28652;         (* arm_ADD_VEC Q18 Q18 Q18 64 128 *)
  w 0x4ef38673;         (* arm_ADD_VEC Q19 Q19 Q19 64 128 *)
  w 0x2ea8810c;         (* arm_UMLAL_VEC Q12 Q8 Q8 32 *)
  w 0x2eaa814c;         (* arm_UMLAL_VEC Q12 Q10 Q10 32 *)
  w 0x2eaa814d;         (* arm_UMLAL_VEC Q13 Q10 Q10 32 *)
  w 0x2ea580ac;         (* arm_UMLAL_VEC Q12 Q5 Q5 32 *)
  w 0x2ea680cd;         (* arm_UMLAL_VEC Q13 Q6 Q6 32 *)
  w 0x2ea780ed;         (* arm_UMLAL_VEC Q13 Q7 Q7 32 *)
  w 0x6ea8810e;         (* arm_UMLAL2_VEC Q14 Q8 Q8 32 *)
  w 0x6eaa814e;         (* arm_UMLAL2_VEC Q14 Q10 Q10 32 *)
  w 0x6eaa814f;         (* arm_UMLAL2_VEC Q15 Q10 Q10 32 *)
  w 0x6ea580ae;         (* arm_UMLAL2_VEC Q14 Q5 Q5 32 *)
  w 0x6ea680cf;         (* arm_UMLAL2_VEC Q15 Q6 Q6 32 *)
  w 0x6ea780ef;         (* arm_UMLAL2_VEC Q15 Q7 Q7 32 *)
  w 0x2ea08010;         (* arm_UMLAL_VEC Q16 Q0 Q0 32 *)
  w 0x2eab8170;         (* arm_UMLAL_VEC Q16 Q11 Q11 32 *)
  w 0x2eab8171;         (* arm_UMLAL_VEC Q17 Q11 Q11 32 *)
  w 0x2ea28050;         (* arm_UMLAL_VEC Q16 Q2 Q2 32 *)
  w 0x2ea38071;         (* arm_UMLAL_VEC Q17 Q3 Q3 32 *)
  w 0x2ea98131;         (* arm_UMLAL_VEC Q17 Q9 Q9 32 *)
  w 0x6ea08013;         (* arm_UMLAL2_VEC Q19 Q0 Q0 32 *)
  w 0x6eab8173;         (* arm_UMLAL2_VEC Q19 Q11 Q11 32 *)
  w 0x6eab8172;         (* arm_UMLAL2_VEC Q18 Q11 Q11 32 *)
  w 0x6ea28053;         (* arm_UMLAL2_VEC Q19 Q2 Q2 32 *)
  w 0x6ea38072;         (* arm_UMLAL2_VEC Q18 Q3 Q3 32 *)
  w 0x6ea98132;         (* arm_UMLAL2_VEC Q18 Q9 Q9 32 *)
  w 0x2ea8a10d;         (* arm_UMLSL_VEC Q13 Q8 Q8 32 *)
  w 0x2ea4a08c;         (* arm_UMLSL_VEC Q12 Q4 Q4 32 *)
  w 0x6ea8a10f;         (* arm_UMLSL2_VEC Q15 Q8 Q8 32 *)
  w 0x6ea4a08e;         (* arm_UMLSL2_VEC Q14 Q4 Q4 32 *)
  w 0x2ea0a011;         (* arm_UMLSL_VEC Q17 Q0 Q0 32 *)
  w 0x2ea1a030;         (* arm_UMLSL_VEC Q16 Q1 Q1 32 *)
  w 0x6ea0a012;         (* arm_UMLSL2_VEC Q18 Q0 Q0 32 *)
  w 0x6ea1a033;         (* arm_UMLSL2_VEC Q19 Q1 Q1 32 *)
  w 0x6e0b4174;         (* arm_EXT Q20 Q11 Q11 64 *)
  w 0x2eb4c135;         (* arm_UMULL_VEC Q21 Q9 Q20 32 *)
  w 0x2eb4c136;         (* arm_UMULL_VEC Q22 Q9 Q20 32 *)
  w 0x2eb4c157;         (* arm_UMULL_VEC Q23 Q10 Q20 32 *)
  w 0x2eb4c158;         (* arm_UMULL_VEC Q24 Q10 Q20 32 *)
  w 0x2eb4c179;         (* arm_UMULL_VEC Q25 Q11 Q20 32 *)
  w 0x2eb4c17a;         (* arm_UMULL_VEC Q26 Q11 Q20 32 *)
  w 0x2eb4c0f4;         (* arm_UMULL_VEC Q20 Q7 Q20 32 *)
  w 0x6e0b414b;         (* arm_EXT Q11 Q10 Q11 64 *)
  w 0x6eab8135;         (* arm_UMLAL2_VEC Q21 Q9 Q11 32 *)
  w 0x6eab8136;         (* arm_UMLAL2_VEC Q22 Q9 Q11 32 *)
  w 0x2eab8155;         (* arm_UMLAL_VEC Q21 Q10 Q11 32 *)
  w 0x2eab8156;         (* arm_UMLAL_VEC Q22 Q10 Q11 32 *)
  w 0x6eab8157;         (* arm_UMLAL2_VEC Q23 Q10 Q11 32 *)
  w 0x6eab8158;         (* arm_UMLAL2_VEC Q24 Q10 Q11 32 *)
  w 0x2eab80fa;         (* arm_UMLAL_VEC Q26 Q7 Q11 32 *)
  w 0x6eab80f4;         (* arm_UMLAL2_VEC Q20 Q7 Q11 32 *)
  w 0x2eab8134;         (* arm_UMLAL_VEC Q20 Q9 Q11 32 *)
  w 0x6e0240ab;         (* arm_EXT Q11 Q5 Q2 64 *)
  w 0x2eab80b5;         (* arm_UMLAL_VEC Q21 Q5 Q11 32 *)
  w 0x6eab80b7;         (* arm_UMLAL2_VEC Q23 Q5 Q11 32 *)
  w 0x6e03406b;         (* arm_EXT Q11 Q3 Q3 64 *)
  w 0x2eab8056;         (* arm_UMLAL_VEC Q22 Q2 Q11 32 *)
  w 0x2eab80d8;         (* arm_UMLAL_VEC Q24 Q6 Q11 32 *)
  w 0x2eab807a;         (* arm_UMLAL_VEC Q26 Q3 Q11 32 *)
  w 0x2eabc0ab;         (* arm_UMULL_VEC Q11 Q5 Q11 32 *)
  w 0x6e0340c3;         (* arm_EXT Q3 Q6 Q3 64 *)
  w 0x6ea38056;         (* arm_UMLAL2_VEC Q22 Q2 Q3 32 *)
  w 0x2ea380d6;         (* arm_UMLAL_VEC Q22 Q6 Q3 32 *)
  w 0x6ea380d8;         (* arm_UMLAL2_VEC Q24 Q6 Q3 32 *)
  w 0x2ea380b9;         (* arm_UMLAL_VEC Q25 Q5 Q3 32 *)
  w 0x6ea380ab;         (* arm_UMLAL2_VEC Q11 Q5 Q3 32 *)
  w 0x2ea3804b;         (* arm_UMLAL_VEC Q11 Q2 Q3 32 *)
  w 0x6e0940e3;         (* arm_EXT Q3 Q7 Q9 64 *)
  w 0x2ea380f6;         (* arm_UMLAL_VEC Q22 Q7 Q3 32 *)
  w 0x6ea380f8;         (* arm_UMLAL2_VEC Q24 Q7 Q3 32 *)
  w 0x6e064043;         (* arm_EXT Q3 Q2 Q6 64 *)
  w 0x2ea380b7;         (* arm_UMLAL_VEC Q23 Q5 Q3 32 *)
  w 0x6ea380b9;         (* arm_UMLAL2_VEC Q25 Q5 Q3 32 *)
  w 0x2ea38059;         (* arm_UMLAL_VEC Q25 Q2 Q3 32 *)
  w 0x6ea3804b;         (* arm_UMLAL2_VEC Q11 Q2 Q3 32 *)
  w 0x6e0a4122;         (* arm_EXT Q2 Q9 Q10 64 *)
  w 0x2ea280f8;         (* arm_UMLAL_VEC Q24 Q7 Q2 32 *)
  w 0x6ea280fa;         (* arm_UMLAL2_VEC Q26 Q7 Q2 32 *)
  w 0x2ea2813a;         (* arm_UMLAL_VEC Q26 Q9 Q2 32 *)
  w 0x6ea28134;         (* arm_UMLAL2_VEC Q20 Q9 Q2 32 *)
  w 0x6e004102;         (* arm_EXT Q2 Q8 Q0 64 *)
  w 0x2ea28115;         (* arm_UMLAL_VEC Q21 Q8 Q2 32 *)
  w 0x6ea28117;         (* arm_UMLAL2_VEC Q23 Q8 Q2 32 *)
  w 0x2ea2a116;         (* arm_UMLSL_VEC Q22 Q8 Q2 32 *)
  w 0x6ea2a118;         (* arm_UMLSL2_VEC Q24 Q8 Q2 32 *)
  w 0x6e054022;         (* arm_EXT Q2 Q1 Q5 64 *)
  w 0x2ea2810b;         (* arm_UMLAL_VEC Q11 Q8 Q2 32 *)
  w 0x2ea2a015;         (* arm_UMLSL_VEC Q21 Q0 Q2 32 *)
  w 0x2ea2a097;         (* arm_UMLSL_VEC Q23 Q4 Q2 32 *)
  w 0x2ea2a039;         (* arm_UMLSL_VEC Q25 Q1 Q2 32 *)
  w 0x2ea2a114;         (* arm_UMLSL_VEC Q20 Q8 Q2 32 *)
  w 0x6e014081;         (* arm_EXT Q1 Q4 Q1 64 *)
  w 0x2ea18119;         (* arm_UMLAL_VEC Q25 Q8 Q1 32 *)
  w 0x6ea1810b;         (* arm_UMLAL2_VEC Q11 Q8 Q1 32 *)
  w 0x2ea1800b;         (* arm_UMLAL_VEC Q11 Q0 Q1 32 *)
  w 0x6ea1a015;         (* arm_UMLSL2_VEC Q21 Q0 Q1 32 *)
  w 0x2ea1a095;         (* arm_UMLSL_VEC Q21 Q4 Q1 32 *)
  w 0x6ea1a097;         (* arm_UMLSL2_VEC Q23 Q4 Q1 32 *)
  w 0x2ea1a11a;         (* arm_UMLSL_VEC Q26 Q8 Q1 32 *)
  w 0x6ea1a114;         (* arm_UMLSL2_VEC Q20 Q8 Q1 32 *)
  w 0x2ea1a014;         (* arm_UMLSL_VEC Q20 Q0 Q1 32 *)
  w 0x6e044001;         (* arm_EXT Q1 Q0 Q4 64 *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18119;         (* arm_UMLAL2_VEC Q25 Q8 Q1 32 *)
  w 0x2ea18019;         (* arm_UMLAL_VEC Q25 Q0 Q1 32 *)
  w 0x6ea1800b;         (* arm_UMLAL2_VEC Q11 Q0 Q1 32 *)
  w 0x2ea1a118;         (* arm_UMLSL_VEC Q24 Q8 Q1 32 *)
  w 0x6ea1a11a;         (* arm_UMLSL2_VEC Q26 Q8 Q1 32 *)
  w 0x2ea1a01a;         (* arm_UMLSL_VEC Q26 Q0 Q1 32 *)
  w 0x6ea1a014;         (* arm_UMLSL2_VEC Q20 Q0 Q1 32 *)
  w 0x4ef586a0;         (* arm_ADD_VEC Q0 Q21 Q21 64 128 *)
  w 0x4ef686c1;         (* arm_ADD_VEC Q1 Q22 Q22 64 128 *)
  w 0x4ef786e2;         (* arm_ADD_VEC Q2 Q23 Q23 64 128 *)
  w 0x4ef88703;         (* arm_ADD_VEC Q3 Q24 Q24 64 128 *)
  w 0x4ef98724;         (* arm_ADD_VEC Q4 Q25 Q25 64 128 *)
  w 0x4efa8745;         (* arm_ADD_VEC Q5 Q26 Q26 64 128 *)
  w 0x4ef48686;         (* arm_ADD_VEC Q6 Q20 Q20 64 128 *)
  w 0x4eeb8567;         (* arm_ADD_VEC Q7 Q11 Q11 64 128 *)
  w 0x6f00e5e8;         (* arm_MOVI Q8 (word 4294967295) *)
  w 0x6f7c0508;         (* arm_USHR_VEC Q8 Q8 4 64 128 *)
  w 0x6f641580;         (* arm_USRA_VEC Q0 Q12 28 64 128 *)
  w 0x4e281d89;         (* arm_AND_VEC Q9 Q12 Q8 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e281daa;         (* arm_AND_VEC Q10 Q13 Q8 128 *)
  w 0x6f64140e;         (* arm_USRA_VEC Q14 Q0 28 64 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x6f64142f;         (* arm_USRA_VEC Q15 Q1 28 64 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e281dcb;         (* arm_AND_VEC Q11 Q14 Q8 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e281dec;         (* arm_AND_VEC Q12 Q15 Q8 128 *)
  w 0x6f641450;         (* arm_USRA_VEC Q16 Q2 28 64 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x6f641471;         (* arm_USRA_VEC Q17 Q3 28 64 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x6f641604;         (* arm_USRA_VEC Q4 Q16 28 64 128 *)
  w 0x4e281e0d;         (* arm_AND_VEC Q13 Q16 Q8 128 *)
  w 0x6f641625;         (* arm_USRA_VEC Q5 Q17 28 64 128 *)
  w 0x4e281e2e;         (* arm_AND_VEC Q14 Q17 Q8 128 *)
  w 0x6f641493;         (* arm_USRA_VEC Q19 Q4 28 64 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x6f6414b2;         (* arm_USRA_VEC Q18 Q5 28 64 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x6f641667;         (* arm_USRA_VEC Q7 Q19 28 64 128 *)
  w 0x4e281e6f;         (* arm_AND_VEC Q15 Q19 Q8 128 *)
  w 0x6f641646;         (* arm_USRA_VEC Q6 Q18 28 64 128 *)
  w 0x4e281e50;         (* arm_AND_VEC Q16 Q18 Q8 128 *)
  w 0x6f6414ea;         (* arm_USRA_VEC Q10 Q7 28 64 128 *)
  w 0x6f6414ca;         (* arm_USRA_VEC Q10 Q6 28 64 128 *)
  w 0x6f6414c9;         (* arm_USRA_VEC Q9 Q6 28 64 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x6f641520;         (* arm_USRA_VEC Q0 Q9 28 64 128 *)
  w 0x4e281d29;         (* arm_AND_VEC Q9 Q9 Q8 128 *)
  w 0x6f641541;         (* arm_USRA_VEC Q1 Q10 28 64 128 *)
  w 0x4e281d48;         (* arm_AND_VEC Q8 Q10 Q8 128 *)
  w 0x4e801920;         (* arm_UZP1 Q0 Q9 Q0 32 *)
  w 0x4e821962;         (* arm_UZP1 Q2 Q11 Q2 32 *)
  w 0x4e8419a4;         (* arm_UZP1 Q4 Q13 Q4 32 *)
  w 0x4e8719e7;         (* arm_UZP1 Q7 Q15 Q7 32 *)
  w 0x4e811901;         (* arm_UZP1 Q1 Q8 Q1 32 *)
  w 0x4e831983;         (* arm_UZP1 Q3 Q12 Q3 32 *)
  w 0x4e8519c5;         (* arm_UZP1 Q5 Q14 Q5 32 *)
  w 0x4e861a06;         (* arm_UZP1 Q6 Q16 Q6 32 *)
  w 0xad000be0;         (* arm_STP Q0 Q2 SP (Immediate_Offset (iword (&0))) *)
  w 0xad011fe4;         (* arm_STP Q4 Q7 SP (Immediate_Offset (iword (&32))) *)
  w 0xad020fe1;         (* arm_STP Q1 Q3 SP (Immediate_Offset (iword (&64))) *)
  w 0xad031be5;         (* arm_STP Q5 Q6 SP (Immediate_Offset (iword (&96))) *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0xad442408;         (* arm_LDP Q8 Q9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad452c0a;         (* arm_LDP Q10 Q11 X0 (Immediate_Offset (iword (&160))) *)
  w 0x4ea48400;         (* arm_ADD_VEC Q0 Q0 Q4 32 128 *)
  w 0x4ea58421;         (* arm_ADD_VEC Q1 Q1 Q5 32 128 *)
  w 0x4ea68442;         (* arm_ADD_VEC Q2 Q2 Q6 32 128 *)
  w 0x4ea78463;         (* arm_ADD_VEC Q3 Q3 Q7 32 128 *)
  w 0x4e803904;         (* arm_ZIP1 Q4 Q8 Q0 32 128 *)
  w 0x4e807900;         (* arm_ZIP2 Q0 Q8 Q0 32 128 *)
  w 0x4e813925;         (* arm_ZIP1 Q5 Q9 Q1 32 128 *)
  w 0x4e817921;         (* arm_ZIP2 Q1 Q9 Q1 32 128 *)
  w 0x4e823946;         (* arm_ZIP1 Q6 Q10 Q2 32 128 *)
  w 0x4e827942;         (* arm_ZIP2 Q2 Q10 Q2 32 128 *)
  w 0x4e833967;         (* arm_ZIP1 Q7 Q11 Q3 32 128 *)
  w 0x4e837963;         (* arm_ZIP2 Q3 Q11 Q3 32 128 *)
  w 0x4ea68488;         (* arm_ADD_VEC Q8 Q4 Q6 32 128 *)
  w 0x4ea28409;         (* arm_ADD_VEC Q9 Q0 Q2 32 128 *)
  w 0x4ea784aa;         (* arm_ADD_VEC Q10 Q5 Q7 32 128 *)
  w 0x4ea3842b;         (* arm_ADD_VEC Q11 Q1 Q3 32 128 *)
  w 0x6eabc10c;         (* arm_UMULL2_VEC Q12 Q8 Q11 32 *)
  w 0x6eabc10d;         (* arm_UMULL2_VEC Q13 Q8 Q11 32 *)
  w 0x2eab812c;         (* arm_UMLAL_VEC Q12 Q9 Q11 32 *)
  w 0x2eab812d;         (* arm_UMLAL_VEC Q13 Q9 Q11 32 *)
  w 0x6eabc12e;         (* arm_UMULL2_VEC Q14 Q9 Q11 32 *)
  w 0x6eabc12f;         (* arm_UMULL2_VEC Q15 Q9 Q11 32 *)
  w 0x2eab814e;         (* arm_UMLAL_VEC Q14 Q10 Q11 32 *)
  w 0x2eab814f;         (* arm_UMLAL_VEC Q15 Q10 Q11 32 *)
  w 0x6eabc150;         (* arm_UMULL2_VEC Q16 Q10 Q11 32 *)
  w 0x6eabc151;         (* arm_UMULL2_VEC Q17 Q10 Q11 32 *)
  w 0x2eabc112;         (* arm_UMULL_VEC Q18 Q8 Q11 32 *)
  w 0x6eaa812c;         (* arm_UMLAL2_VEC Q12 Q9 Q10 32 *)
  w 0x6eaa812d;         (* arm_UMLAL2_VEC Q13 Q9 Q10 32 *)
  w 0x2eaa8111;         (* arm_UMLAL_VEC Q17 Q8 Q10 32 *)
  w 0x6eaa8112;         (* arm_UMLAL2_VEC Q18 Q8 Q10 32 *)
  w 0x2eaa8132;         (* arm_UMLAL_VEC Q18 Q9 Q10 32 *)
  w 0x6ea380cd;         (* arm_UMLAL2_VEC Q13 Q6 Q3 32 *)
  w 0x2ea3804d;         (* arm_UMLAL_VEC Q13 Q2 Q3 32 *)
  w 0x6ea3804f;         (* arm_UMLAL2_VEC Q15 Q2 Q3 32 *)
  w 0x2ea380ef;         (* arm_UMLAL_VEC Q15 Q7 Q3 32 *)
  w 0x6ea380f1;         (* arm_UMLAL2_VEC Q17 Q7 Q3 32 *)
  w 0x2ea3c0d3;         (* arm_UMULL_VEC Q19 Q6 Q3 32 *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x6ea780d3;         (* arm_UMLAL2_VEC Q19 Q6 Q7 32 *)
  w 0x2ea78053;         (* arm_UMLAL_VEC Q19 Q2 Q7 32 *)
  w 0x2ea280ce;         (* arm_UMLAL_VEC Q14 Q6 Q2 32 *)
  w 0x6ea280d0;         (* arm_UMLAL2_VEC Q16 Q6 Q2 32 *)
  w 0x2ea9810f;         (* arm_UMLAL_VEC Q15 Q8 Q9 32 *)
  w 0x6ea98111;         (* arm_UMLAL2_VEC Q17 Q8 Q9 32 *)
  w 0x2ea18093;         (* arm_UMLAL_VEC Q19 Q4 Q1 32 *)
  w 0x6ea1a08c;         (* arm_UMLSL2_VEC Q12 Q4 Q1 32 *)
  w 0x2ea1a00c;         (* arm_UMLSL_VEC Q12 Q0 Q1 32 *)
  w 0x6ea1a00e;         (* arm_UMLSL2_VEC Q14 Q0 Q1 32 *)
  w 0x2ea1a0ae;         (* arm_UMLSL_VEC Q14 Q5 Q1 32 *)
  w 0x6ea1a0b0;         (* arm_UMLSL2_VEC Q16 Q5 Q1 32 *)
  w 0x2ea1a092;         (* arm_UMLSL_VEC Q18 Q4 Q1 32 *)
  w 0x2ea58090;         (* arm_UMLAL_VEC Q16 Q4 Q5 32 *)
  w 0x6ea58093;         (* arm_UMLAL2_VEC Q19 Q4 Q5 32 *)
  w 0x2ea58013;         (* arm_UMLAL_VEC Q19 Q0 Q5 32 *)
  w 0x6ea5a00c;         (* arm_UMLSL2_VEC Q12 Q0 Q5 32 *)
  w 0x2ea5a091;         (* arm_UMLSL_VEC Q17 Q4 Q5 32 *)
  w 0x6ea5a092;         (* arm_UMLSL2_VEC Q18 Q4 Q5 32 *)
  w 0x2ea5a012;         (* arm_UMLSL_VEC Q18 Q0 Q5 32 *)
  w 0x2ea0808e;         (* arm_UMLAL_VEC Q14 Q4 Q0 32 *)
  w 0x6ea08090;         (* arm_UMLAL2_VEC Q16 Q4 Q0 32 *)
  w 0x2ea0a08f;         (* arm_UMLSL_VEC Q15 Q4 Q0 32 *)
  w 0x6ea0a091;         (* arm_UMLSL2_VEC Q17 Q4 Q0 32 *)
  w 0x4eec858c;         (* arm_ADD_VEC Q12 Q12 Q12 64 128 *)
  w 0x4eed85ad;         (* arm_ADD_VEC Q13 Q13 Q13 64 128 *)
  w 0x4eee85ce;         (* arm_ADD_VEC Q14 Q14 Q14 64 128 *)
  w 0x4eef85ef;         (* arm_ADD_VEC Q15 Q15 Q15 64 128 *)
  w 0x4ef08610;         (* arm_ADD_VEC Q16 Q16 Q16 64 128 *)
  w 0x4ef18631;         (* arm_ADD_VEC Q17 Q17 Q17 64 128 *)
  w 0x4ef28652;         (* arm_ADD_VEC Q18 Q18 Q18 64 128 *)
  w 0x4ef38673;         (* arm_ADD_VEC Q19 Q19 Q19 64 128 *)
  w 0x2ea4808c;         (* arm_UMLAL_VEC Q12 Q4 Q4 32 *)
  w 0x2eaa814c;         (* arm_UMLAL_VEC Q12 Q10 Q10 32 *)
  w 0x2eaa814d;         (* arm_UMLAL_VEC Q13 Q10 Q10 32 *)
  w 0x2ea680cc;         (* arm_UMLAL_VEC Q12 Q6 Q6 32 *)
  w 0x2ea780ed;         (* arm_UMLAL_VEC Q13 Q7 Q7 32 *)
  w 0x2ea8810d;         (* arm_UMLAL_VEC Q13 Q8 Q8 32 *)
  w 0x6ea4808e;         (* arm_UMLAL2_VEC Q14 Q4 Q4 32 *)
  w 0x6eaa814e;         (* arm_UMLAL2_VEC Q14 Q10 Q10 32 *)
  w 0x6eaa814f;         (* arm_UMLAL2_VEC Q15 Q10 Q10 32 *)
  w 0x6ea680ce;         (* arm_UMLAL2_VEC Q14 Q6 Q6 32 *)
  w 0x6ea780ef;         (* arm_UMLAL2_VEC Q15 Q7 Q7 32 *)
  w 0x6ea8810f;         (* arm_UMLAL2_VEC Q15 Q8 Q8 32 *)
  w 0x2ea08010;         (* arm_UMLAL_VEC Q16 Q0 Q0 32 *)
  w 0x2eab8170;         (* arm_UMLAL_VEC Q16 Q11 Q11 32 *)
  w 0x2eab8171;         (* arm_UMLAL_VEC Q17 Q11 Q11 32 *)
  w 0x2ea28050;         (* arm_UMLAL_VEC Q16 Q2 Q2 32 *)
  w 0x2ea38071;         (* arm_UMLAL_VEC Q17 Q3 Q3 32 *)
  w 0x2ea98131;         (* arm_UMLAL_VEC Q17 Q9 Q9 32 *)
  w 0x6ea08013;         (* arm_UMLAL2_VEC Q19 Q0 Q0 32 *)
  w 0x6eab8173;         (* arm_UMLAL2_VEC Q19 Q11 Q11 32 *)
  w 0x6eab8172;         (* arm_UMLAL2_VEC Q18 Q11 Q11 32 *)
  w 0x6ea28053;         (* arm_UMLAL2_VEC Q19 Q2 Q2 32 *)
  w 0x6ea38072;         (* arm_UMLAL2_VEC Q18 Q3 Q3 32 *)
  w 0x6ea98132;         (* arm_UMLAL2_VEC Q18 Q9 Q9 32 *)
  w 0x2ea4a08d;         (* arm_UMLSL_VEC Q13 Q4 Q4 32 *)
  w 0x2ea5a0ac;         (* arm_UMLSL_VEC Q12 Q5 Q5 32 *)
  w 0x6ea4a08f;         (* arm_UMLSL2_VEC Q15 Q4 Q4 32 *)
  w 0x6ea5a0ae;         (* arm_UMLSL2_VEC Q14 Q5 Q5 32 *)
  w 0x2ea0a011;         (* arm_UMLSL_VEC Q17 Q0 Q0 32 *)
  w 0x2ea1a030;         (* arm_UMLSL_VEC Q16 Q1 Q1 32 *)
  w 0x6ea0a012;         (* arm_UMLSL2_VEC Q18 Q0 Q0 32 *)
  w 0x6ea1a033;         (* arm_UMLSL2_VEC Q19 Q1 Q1 32 *)
  w 0x6e0b4174;         (* arm_EXT Q20 Q11 Q11 64 *)
  w 0x2eb4c135;         (* arm_UMULL_VEC Q21 Q9 Q20 32 *)
  w 0x2eb4c136;         (* arm_UMULL_VEC Q22 Q9 Q20 32 *)
  w 0x2eb4c157;         (* arm_UMULL_VEC Q23 Q10 Q20 32 *)
  w 0x2eb4c158;         (* arm_UMULL_VEC Q24 Q10 Q20 32 *)
  w 0x2eb4c179;         (* arm_UMULL_VEC Q25 Q11 Q20 32 *)
  w 0x2eb4c17a;         (* arm_UMULL_VEC Q26 Q11 Q20 32 *)
  w 0x2eb4c114;         (* arm_UMULL_VEC Q20 Q8 Q20 32 *)
  w 0x6e0b414b;         (* arm_EXT Q11 Q10 Q11 64 *)
  w 0x6eab8135;         (* arm_UMLAL2_VEC Q21 Q9 Q11 32 *)
  w 0x6eab8136;         (* arm_UMLAL2_VEC Q22 Q9 Q11 32 *)
  w 0x2eab8155;         (* arm_UMLAL_VEC Q21 Q10 Q11 32 *)
  w 0x2eab8156;         (* arm_UMLAL_VEC Q22 Q10 Q11 32 *)
  w 0x6eab8157;         (* arm_UMLAL2_VEC Q23 Q10 Q11 32 *)
  w 0x6eab8158;         (* arm_UMLAL2_VEC Q24 Q10 Q11 32 *)
  w 0x2eab811a;         (* arm_UMLAL_VEC Q26 Q8 Q11 32 *)
  w 0x6eab8114;         (* arm_UMLAL2_VEC Q20 Q8 Q11 32 *)
  w 0x2eab8134;         (* arm_UMLAL_VEC Q20 Q9 Q11 32 *)
  w 0x6e0240cb;         (* arm_EXT Q11 Q6 Q2 64 *)
  w 0x2eab80d5;         (* arm_UMLAL_VEC Q21 Q6 Q11 32 *)
  w 0x6eab80d7;         (* arm_UMLAL2_VEC Q23 Q6 Q11 32 *)
  w 0x6e03406b;         (* arm_EXT Q11 Q3 Q3 64 *)
  w 0x2eab8056;         (* arm_UMLAL_VEC Q22 Q2 Q11 32 *)
  w 0x2eab80f8;         (* arm_UMLAL_VEC Q24 Q7 Q11 32 *)
  w 0x2eab807a;         (* arm_UMLAL_VEC Q26 Q3 Q11 32 *)
  w 0x2eabc0cb;         (* arm_UMULL_VEC Q11 Q6 Q11 32 *)
  w 0x6e0340e3;         (* arm_EXT Q3 Q7 Q3 64 *)
  w 0x6ea38056;         (* arm_UMLAL2_VEC Q22 Q2 Q3 32 *)
  w 0x2ea380f6;         (* arm_UMLAL_VEC Q22 Q7 Q3 32 *)
  w 0x6ea380f8;         (* arm_UMLAL2_VEC Q24 Q7 Q3 32 *)
  w 0x2ea380d9;         (* arm_UMLAL_VEC Q25 Q6 Q3 32 *)
  w 0x6ea380cb;         (* arm_UMLAL2_VEC Q11 Q6 Q3 32 *)
  w 0x2ea3804b;         (* arm_UMLAL_VEC Q11 Q2 Q3 32 *)
  w 0x6e094103;         (* arm_EXT Q3 Q8 Q9 64 *)
  w 0x2ea38116;         (* arm_UMLAL_VEC Q22 Q8 Q3 32 *)
  w 0x6ea38118;         (* arm_UMLAL2_VEC Q24 Q8 Q3 32 *)
  w 0x6e074043;         (* arm_EXT Q3 Q2 Q7 64 *)
  w 0x2ea380d7;         (* arm_UMLAL_VEC Q23 Q6 Q3 32 *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea38059;         (* arm_UMLAL_VEC Q25 Q2 Q3 32 *)
  w 0x6ea3804b;         (* arm_UMLAL2_VEC Q11 Q2 Q3 32 *)
  w 0x6e0a4122;         (* arm_EXT Q2 Q9 Q10 64 *)
  w 0x2ea28118;         (* arm_UMLAL_VEC Q24 Q8 Q2 32 *)
  w 0x6ea2811a;         (* arm_UMLAL2_VEC Q26 Q8 Q2 32 *)
  w 0x2ea2813a;         (* arm_UMLAL_VEC Q26 Q9 Q2 32 *)
  w 0x6ea28134;         (* arm_UMLAL2_VEC Q20 Q9 Q2 32 *)
  w 0x6e004082;         (* arm_EXT Q2 Q4 Q0 64 *)
  w 0x2ea28095;         (* arm_UMLAL_VEC Q21 Q4 Q2 32 *)
  w 0x6ea28097;         (* arm_UMLAL2_VEC Q23 Q4 Q2 32 *)
  w 0x2ea2a096;         (* arm_UMLSL_VEC Q22 Q4 Q2 32 *)
  w 0x6ea2a098;         (* arm_UMLSL2_VEC Q24 Q4 Q2 32 *)
  w 0x6e064022;         (* arm_EXT Q2 Q1 Q6 64 *)
  w 0x2ea2808b;         (* arm_UMLAL_VEC Q11 Q4 Q2 32 *)
  w 0x2ea2a015;         (* arm_UMLSL_VEC Q21 Q0 Q2 32 *)
  w 0x2ea2a0b7;         (* arm_UMLSL_VEC Q23 Q5 Q2 32 *)
  w 0x2ea2a039;         (* arm_UMLSL_VEC Q25 Q1 Q2 32 *)
  w 0x2ea2a094;         (* arm_UMLSL_VEC Q20 Q4 Q2 32 *)
  w 0x6e0140a1;         (* arm_EXT Q1 Q5 Q1 64 *)
  w 0x2ea18099;         (* arm_UMLAL_VEC Q25 Q4 Q1 32 *)
  w 0x6ea1808b;         (* arm_UMLAL2_VEC Q11 Q4 Q1 32 *)
  w 0x2ea1800b;         (* arm_UMLAL_VEC Q11 Q0 Q1 32 *)
  w 0x6ea1a015;         (* arm_UMLSL2_VEC Q21 Q0 Q1 32 *)
  w 0x2ea1a0b5;         (* arm_UMLSL_VEC Q21 Q5 Q1 32 *)
  w 0x6ea1a0b7;         (* arm_UMLSL2_VEC Q23 Q5 Q1 32 *)
  w 0x2ea1a09a;         (* arm_UMLSL_VEC Q26 Q4 Q1 32 *)
  w 0x6ea1a094;         (* arm_UMLSL2_VEC Q20 Q4 Q1 32 *)
  w 0x2ea1a014;         (* arm_UMLSL_VEC Q20 Q0 Q1 32 *)
  w 0x6e054001;         (* arm_EXT Q1 Q0 Q5 64 *)
  w 0x2ea18097;         (* arm_UMLAL_VEC Q23 Q4 Q1 32 *)
  w 0x6ea18099;         (* arm_UMLAL2_VEC Q25 Q4 Q1 32 *)
  w 0x2ea18019;         (* arm_UMLAL_VEC Q25 Q0 Q1 32 *)
  w 0x6ea1800b;         (* arm_UMLAL2_VEC Q11 Q0 Q1 32 *)
  w 0x2ea1a098;         (* arm_UMLSL_VEC Q24 Q4 Q1 32 *)
  w 0x6ea1a09a;         (* arm_UMLSL2_VEC Q26 Q4 Q1 32 *)
  w 0x2ea1a01a;         (* arm_UMLSL_VEC Q26 Q0 Q1 32 *)
  w 0x6ea1a014;         (* arm_UMLSL2_VEC Q20 Q0 Q1 32 *)
  w 0x4ef586a0;         (* arm_ADD_VEC Q0 Q21 Q21 64 128 *)
  w 0x4ef686c1;         (* arm_ADD_VEC Q1 Q22 Q22 64 128 *)
  w 0x4ef786e2;         (* arm_ADD_VEC Q2 Q23 Q23 64 128 *)
  w 0x4ef88703;         (* arm_ADD_VEC Q3 Q24 Q24 64 128 *)
  w 0x4ef98724;         (* arm_ADD_VEC Q4 Q25 Q25 64 128 *)
  w 0x4efa8745;         (* arm_ADD_VEC Q5 Q26 Q26 64 128 *)
  w 0x4ef48686;         (* arm_ADD_VEC Q6 Q20 Q20 64 128 *)
  w 0x4eeb8567;         (* arm_ADD_VEC Q7 Q11 Q11 64 128 *)
  w 0x6f00e5e8;         (* arm_MOVI Q8 (word 4294967295) *)
  w 0x6f7c0508;         (* arm_USHR_VEC Q8 Q8 4 64 128 *)
  w 0x6f641580;         (* arm_USRA_VEC Q0 Q12 28 64 128 *)
  w 0x4e281d89;         (* arm_AND_VEC Q9 Q12 Q8 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e281daa;         (* arm_AND_VEC Q10 Q13 Q8 128 *)
  w 0x6f64140e;         (* arm_USRA_VEC Q14 Q0 28 64 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x6f64142f;         (* arm_USRA_VEC Q15 Q1 28 64 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e281dcb;         (* arm_AND_VEC Q11 Q14 Q8 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e281dec;         (* arm_AND_VEC Q12 Q15 Q8 128 *)
  w 0x6f641450;         (* arm_USRA_VEC Q16 Q2 28 64 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x6f641471;         (* arm_USRA_VEC Q17 Q3 28 64 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x6f641604;         (* arm_USRA_VEC Q4 Q16 28 64 128 *)
  w 0x4e281e0d;         (* arm_AND_VEC Q13 Q16 Q8 128 *)
  w 0x6f641625;         (* arm_USRA_VEC Q5 Q17 28 64 128 *)
  w 0x4e281e2e;         (* arm_AND_VEC Q14 Q17 Q8 128 *)
  w 0x6f641493;         (* arm_USRA_VEC Q19 Q4 28 64 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x6f6414b2;         (* arm_USRA_VEC Q18 Q5 28 64 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x6f641667;         (* arm_USRA_VEC Q7 Q19 28 64 128 *)
  w 0x4e281e6f;         (* arm_AND_VEC Q15 Q19 Q8 128 *)
  w 0x6f641646;         (* arm_USRA_VEC Q6 Q18 28 64 128 *)
  w 0x4e281e50;         (* arm_AND_VEC Q16 Q18 Q8 128 *)
  w 0x6f6414ea;         (* arm_USRA_VEC Q10 Q7 28 64 128 *)
  w 0x6f6414ca;         (* arm_USRA_VEC Q10 Q6 28 64 128 *)
  w 0x6f6414c9;         (* arm_USRA_VEC Q9 Q6 28 64 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x6f641520;         (* arm_USRA_VEC Q0 Q9 28 64 128 *)
  w 0x4e281d29;         (* arm_AND_VEC Q9 Q9 Q8 128 *)
  w 0x6f641541;         (* arm_USRA_VEC Q1 Q10 28 64 128 *)
  w 0x4e281d48;         (* arm_AND_VEC Q8 Q10 Q8 128 *)
  w 0x4e801920;         (* arm_UZP1 Q0 Q9 Q0 32 *)
  w 0x4e821962;         (* arm_UZP1 Q2 Q11 Q2 32 *)
  w 0x4e8419a4;         (* arm_UZP1 Q4 Q13 Q4 32 *)
  w 0x4e8719e7;         (* arm_UZP1 Q7 Q15 Q7 32 *)
  w 0x4e811901;         (* arm_UZP1 Q1 Q8 Q1 32 *)
  w 0x4e831983;         (* arm_UZP1 Q3 Q12 Q3 32 *)
  w 0x4e8519c5;         (* arm_UZP1 Q5 Q14 Q5 32 *)
  w 0x4e861a06;         (* arm_UZP1 Q6 Q16 Q6 32 *)
  w 0xad4027e8;         (* arm_LDP Q8 Q9 SP (Immediate_Offset (iword (&0))) *)
  w 0xad412fea;         (* arm_LDP Q10 Q11 SP (Immediate_Offset (iword (&32))) *)
  w 0xad4237ec;         (* arm_LDP Q12 Q13 SP (Immediate_Offset (iword (&64))) *)
  w 0xad433fee;         (* arm_LDP Q14 Q15 SP (Immediate_Offset (iword (&96))) *)
  w 0x6f07e7f0;         (* arm_MOVI Q16 (word 18446744073709551615) *)
  w 0x6f3c0611;         (* arm_USHR_VEC Q17 Q16 4 32 128 *)
  w 0x4f215631;         (* arm_SHL_VEC Q17 Q17 1 32 128 *)
  w 0x6f3b0610;         (* arm_USHR_VEC Q16 Q16 5 32 128 *)
  w 0x4f225610;         (* arm_SHL_VEC Q16 Q16 2 32 128 *)
  w 0x4ed13a10;         (* arm_ZIP1 Q16 Q16 Q17 64 128 *)
  w 0x4f215632;         (* arm_SHL_VEC Q18 Q17 1 32 128 *)
  w 0x4f215613;         (* arm_SHL_VEC Q19 Q16 1 32 128 *)
  w 0x4ea00914;         (* arm_REV64_VEC Q20 Q8 32 *)
  w 0x4eb48515;         (* arm_ADD_VEC Q21 Q8 Q20 32 128 *)
  w 0x4eb28416;         (* arm_ADD_VEC Q22 Q0 Q18 32 128 *)
  w 0x6eb586d6;         (* arm_SUB_VEC Q22 Q22 Q21 32 128 *)
  w 0x4e956ad5;         (* arm_TRN2 Q21 Q22 Q21 32 128 *)
  w 0x4eb68400;         (* arm_ADD_VEC Q0 Q0 Q22 32 128 *)
  w 0x4eb18694;         (* arm_ADD_VEC Q20 Q20 Q17 32 128 *)
  w 0x6ea88688;         (* arm_SUB_VEC Q8 Q20 Q8 32 128 *)
  w 0x4e882800;         (* arm_TRN1 Q0 Q0 Q8 32 128 *)
  w 0x4ea00928;         (* arm_REV64_VEC Q8 Q9 32 *)
  w 0x4ea88534;         (* arm_ADD_VEC Q20 Q9 Q8 32 128 *)
  w 0x4eb28456;         (* arm_ADD_VEC Q22 Q2 Q18 32 128 *)
  w 0x6eb486d6;         (* arm_SUB_VEC Q22 Q22 Q20 32 128 *)
  w 0x4e946ad4;         (* arm_TRN2 Q20 Q22 Q20 32 128 *)
  w 0x4eb68442;         (* arm_ADD_VEC Q2 Q2 Q22 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6ea98508;         (* arm_SUB_VEC Q8 Q8 Q9 32 128 *)
  w 0x4e882842;         (* arm_TRN1 Q2 Q2 Q8 32 128 *)
  w 0x4ea00948;         (* arm_REV64_VEC Q8 Q10 32 *)
  w 0x4ea88549;         (* arm_ADD_VEC Q9 Q10 Q8 32 128 *)
  w 0x4eb28496;         (* arm_ADD_VEC Q22 Q4 Q18 32 128 *)
  w 0x6ea986d6;         (* arm_SUB_VEC Q22 Q22 Q9 32 128 *)
  w 0x4e896ac9;         (* arm_TRN2 Q9 Q22 Q9 32 128 *)
  w 0x4eb68484;         (* arm_ADD_VEC Q4 Q4 Q22 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6eaa8508;         (* arm_SUB_VEC Q8 Q8 Q10 32 128 *)
  w 0x4e882884;         (* arm_TRN1 Q4 Q4 Q8 32 128 *)
  w 0x4ea00968;         (* arm_REV64_VEC Q8 Q11 32 *)
  w 0x4ea8856a;         (* arm_ADD_VEC Q10 Q11 Q8 32 128 *)
  w 0x4eb284f6;         (* arm_ADD_VEC Q22 Q7 Q18 32 128 *)
  w 0x6eaa86d6;         (* arm_SUB_VEC Q22 Q22 Q10 32 128 *)
  w 0x4e8a6aca;         (* arm_TRN2 Q10 Q22 Q10 32 128 *)
  w 0x4eb684e7;         (* arm_ADD_VEC Q7 Q7 Q22 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6eab8508;         (* arm_SUB_VEC Q8 Q8 Q11 32 128 *)
  w 0x4e8828e7;         (* arm_TRN1 Q7 Q7 Q8 32 128 *)
  w 0x4ea00988;         (* arm_REV64_VEC Q8 Q12 32 *)
  w 0x4ea8858b;         (* arm_ADD_VEC Q11 Q12 Q8 32 128 *)
  w 0x4eb38433;         (* arm_ADD_VEC Q19 Q1 Q19 32 128 *)
  w 0x6eab8673;         (* arm_SUB_VEC Q19 Q19 Q11 32 128 *)
  w 0x4e8b6a6b;         (* arm_TRN2 Q11 Q19 Q11 32 128 *)
  w 0x4eb38421;         (* arm_ADD_VEC Q1 Q1 Q19 32 128 *)
  w 0x4eb08508;         (* arm_ADD_VEC Q8 Q8 Q16 32 128 *)
  w 0x6eac8508;         (* arm_SUB_VEC Q8 Q8 Q12 32 128 *)
  w 0x4e882821;         (* arm_TRN1 Q1 Q1 Q8 32 128 *)
  w 0x4ea009a8;         (* arm_REV64_VEC Q8 Q13 32 *)
  w 0x4ea885ac;         (* arm_ADD_VEC Q12 Q13 Q8 32 128 *)
  w 0x4eb28470;         (* arm_ADD_VEC Q16 Q3 Q18 32 128 *)
  w 0x6eac8610;         (* arm_SUB_VEC Q16 Q16 Q12 32 128 *)
  w 0x4e8c6a0c;         (* arm_TRN2 Q12 Q16 Q12 32 128 *)
  w 0x4eb08463;         (* arm_ADD_VEC Q3 Q3 Q16 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6ead8508;         (* arm_SUB_VEC Q8 Q8 Q13 32 128 *)
  w 0x4e882863;         (* arm_TRN1 Q3 Q3 Q8 32 128 *)
  w 0x4ea009c8;         (* arm_REV64_VEC Q8 Q14 32 *)
  w 0x4ea885cd;         (* arm_ADD_VEC Q13 Q14 Q8 32 128 *)
  w 0x4eb284b0;         (* arm_ADD_VEC Q16 Q5 Q18 32 128 *)
  w 0x6ead8610;         (* arm_SUB_VEC Q16 Q16 Q13 32 128 *)
  w 0x4e8d6a0d;         (* arm_TRN2 Q13 Q16 Q13 32 128 *)
  w 0x4eb084a5;         (* arm_ADD_VEC Q5 Q5 Q16 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6eae8508;         (* arm_SUB_VEC Q8 Q8 Q14 32 128 *)
  w 0x4e8828a5;         (* arm_TRN1 Q5 Q5 Q8 32 128 *)
  w 0x4ea009e8;         (* arm_REV64_VEC Q8 Q15 32 *)
  w 0x4ea885ee;         (* arm_ADD_VEC Q14 Q15 Q8 32 128 *)
  w 0x4eb284d0;         (* arm_ADD_VEC Q16 Q6 Q18 32 128 *)
  w 0x6eae8610;         (* arm_SUB_VEC Q16 Q16 Q14 32 128 *)
  w 0x4e8e6a0e;         (* arm_TRN2 Q14 Q16 Q14 32 128 *)
  w 0x4eb084c6;         (* arm_ADD_VEC Q6 Q6 Q16 32 128 *)
  w 0x4eb18508;         (* arm_ADD_VEC Q8 Q8 Q17 32 128 *)
  w 0x6eaf8508;         (* arm_SUB_VEC Q8 Q8 Q15 32 128 *)
  w 0x4e8828c6;         (* arm_TRN1 Q6 Q6 Q8 32 128 *)
  w 0x6f07e7e8;         (* arm_MOVI Q8 (word 18446744073709551615) *)
  w 0x6f3c0508;         (* arm_USHR_VEC Q8 Q8 4 32 128 *)
  w 0x6f24040f;         (* arm_USHR_VEC Q15 Q0 28 32 128 *)
  w 0x6f240450;         (* arm_USHR_VEC Q16 Q2 28 32 128 *)
  w 0x6f240491;         (* arm_USHR_VEC Q17 Q4 28 32 128 *)
  w 0x6f2404f2;         (* arm_USHR_VEC Q18 Q7 28 32 128 *)
  w 0x6f240433;         (* arm_USHR_VEC Q19 Q1 28 32 128 *)
  w 0x6f240476;         (* arm_USHR_VEC Q22 Q3 28 32 128 *)
  w 0x6f2404b7;         (* arm_USHR_VEC Q23 Q5 28 32 128 *)
  w 0x6f2404d8;         (* arm_USHR_VEC Q24 Q6 28 32 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x6e0f4308;         (* arm_EXT Q8 Q24 Q15 64 *)
  w 0x4ea88400;         (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  w 0x6e1041e8;         (* arm_EXT Q8 Q15 Q16 64 *)
  w 0x4ea88442;         (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  w 0x6e114208;         (* arm_EXT Q8 Q16 Q17 64 *)
  w 0x4ea88484;         (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  w 0x6e124228;         (* arm_EXT Q8 Q17 Q18 64 *)
  w 0x4ea884e7;         (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  w 0x4eb88648;         (* arm_ADD_VEC Q8 Q18 Q24 32 128 *)
  w 0x6e134108;         (* arm_EXT Q8 Q8 Q19 64 *)
  w 0x4ea88421;         (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  w 0x6e164268;         (* arm_EXT Q8 Q19 Q22 64 *)
  w 0x4ea88463;         (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  w 0x6e1742c8;         (* arm_EXT Q8 Q22 Q23 64 *)
  w 0x4ea884a5;         (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  w 0x6e1842e8;         (* arm_EXT Q8 Q23 Q24 64 *)
  w 0x4ea884c6;         (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  w 0x911e83e4;         (* arm_ADD X4 SP (rvalue (word 1952)) *)
  w 0x4ea18408;         (* arm_ADD_VEC Q8 Q0 Q1 32 128 *)
  w 0x4ea3844f;         (* arm_ADD_VEC Q15 Q2 Q3 32 128 *)
  w 0x4ea58490;         (* arm_ADD_VEC Q16 Q4 Q5 32 128 *)
  w 0x4ea684f1;         (* arm_ADD_VEC Q17 Q7 Q6 32 128 *)
  w 0x4ea18512;         (* arm_ADD_VEC Q18 Q8 Q1 32 128 *)
  w 0x4ea385f3;         (* arm_ADD_VEC Q19 Q15 Q3 32 128 *)
  w 0x4ea58616;         (* arm_ADD_VEC Q22 Q16 Q5 32 128 *)
  w 0x4ea68637;         (* arm_ADD_VEC Q23 Q17 Q6 32 128 *)
  w 0xad3c8880;         (* arm_STP Q0 Q2 X4 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3d9c84;         (* arm_STP Q4 Q7 X4 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3e8c81;         (* arm_STP Q1 Q3 X4 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3f9885;         (* arm_STP Q5 Q6 X4 (Immediate_Offset (iword (-- &16))) *)
  w 0xad013c88;         (* arm_STP Q8 Q15 X4 (Immediate_Offset (iword (&32))) *)
  w 0xad024490;         (* arm_STP Q16 Q17 X4 (Immediate_Offset (iword (&64))) *)
  w 0xad03cc92;         (* arm_STP Q18 Q19 X4 (Immediate_Offset (iword (&112))) *)
  w 0xad04dc96;         (* arm_STP Q22 Q23 X4 (Immediate_Offset (iword (&144))) *)
  w 0x6f07e7e0;         (* arm_MOVI Q0 (word 18446744073709551615) *)
  w 0x6f3c0400;         (* arm_USHR_VEC Q0 Q0 4 32 128 *)
  w 0x6f2406a1;         (* arm_USHR_VEC Q1 Q21 28 32 128 *)
  w 0x6f240682;         (* arm_USHR_VEC Q2 Q20 28 32 128 *)
  w 0x6f240523;         (* arm_USHR_VEC Q3 Q9 28 32 128 *)
  w 0x6f240544;         (* arm_USHR_VEC Q4 Q10 28 32 128 *)
  w 0x6f240565;         (* arm_USHR_VEC Q5 Q11 28 32 128 *)
  w 0x6f240586;         (* arm_USHR_VEC Q6 Q12 28 32 128 *)
  w 0x6f2405a7;         (* arm_USHR_VEC Q7 Q13 28 32 128 *)
  w 0x6f2405c8;         (* arm_USHR_VEC Q8 Q14 28 32 128 *)
  w 0x4e201eaf;         (* arm_AND_VEC Q15 Q21 Q0 128 *)
  w 0x4e201e90;         (* arm_AND_VEC Q16 Q20 Q0 128 *)
  w 0x4e201d29;         (* arm_AND_VEC Q9 Q9 Q0 128 *)
  w 0x4e201d4a;         (* arm_AND_VEC Q10 Q10 Q0 128 *)
  w 0x4e201d6b;         (* arm_AND_VEC Q11 Q11 Q0 128 *)
  w 0x4e201d8c;         (* arm_AND_VEC Q12 Q12 Q0 128 *)
  w 0x4e201dad;         (* arm_AND_VEC Q13 Q13 Q0 128 *)
  w 0x4e201dc0;         (* arm_AND_VEC Q0 Q14 Q0 128 *)
  w 0x6e01410e;         (* arm_EXT Q14 Q8 Q1 64 *)
  w 0x4eae85ee;         (* arm_ADD_VEC Q14 Q15 Q14 32 128 *)
  w 0x6e024021;         (* arm_EXT Q1 Q1 Q2 64 *)
  w 0x4ea18601;         (* arm_ADD_VEC Q1 Q16 Q1 32 128 *)
  w 0x6e034042;         (* arm_EXT Q2 Q2 Q3 64 *)
  w 0x4ea28522;         (* arm_ADD_VEC Q2 Q9 Q2 32 128 *)
  w 0x6e044063;         (* arm_EXT Q3 Q3 Q4 64 *)
  w 0x4ea38543;         (* arm_ADD_VEC Q3 Q10 Q3 32 128 *)
  w 0x4ea88484;         (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  w 0x6e054084;         (* arm_EXT Q4 Q4 Q5 64 *)
  w 0x4ea48564;         (* arm_ADD_VEC Q4 Q11 Q4 32 128 *)
  w 0x6e0640a5;         (* arm_EXT Q5 Q5 Q6 64 *)
  w 0x4ea58585;         (* arm_ADD_VEC Q5 Q12 Q5 32 128 *)
  w 0x6e0740c6;         (* arm_EXT Q6 Q6 Q7 64 *)
  w 0x4ea685a6;         (* arm_ADD_VEC Q6 Q13 Q6 32 128 *)
  w 0x6e0840e7;         (* arm_EXT Q7 Q7 Q8 64 *)
  w 0x4ea78400;         (* arm_ADD_VEC Q0 Q0 Q7 32 128 *)
  w 0xad0407ee;         (* arm_STP Q14 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad050fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad0617e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad0703e6;         (* arm_STP Q6 Q0 SP (Immediate_Offset (iword (&224))) *)
  w 0x3cd90087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c1c8;         (* arm_UMULL_VEC Q8 Q14 Q7 32 *)
  w 0x6ea7c1c9;         (* arm_UMULL2_VEC Q9 Q14 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c02a;         (* arm_UMULL2_VEC Q10 Q1 Q7 32 *)
  w 0x2ea7804a;         (* arm_UMLAL_VEC Q10 Q2 Q7 32 *)
  w 0x6ea7c04b;         (* arm_UMULL2_VEC Q11 Q2 Q7 32 *)
  w 0x2ea7806b;         (* arm_UMLAL_VEC Q11 Q3 Q7 32 *)
  w 0x3cdd0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c08c;         (* arm_UMULL_VEC Q12 Q4 Q7 32 *)
  w 0x6ea78068;         (* arm_UMLAL2_VEC Q8 Q3 Q7 32 *)
  w 0x6ea7c08d;         (* arm_UMULL2_VEC Q13 Q4 Q7 32 *)
  w 0x2ea780ad;         (* arm_UMLAL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea7c0af;         (* arm_UMULL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78010;         (* arm_UMLAL_VEC Q16 Q0 Q7 32 *)
  w 0x3dc00087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea781c8;         (* arm_UMLAL2_VEC Q8 Q14 Q7 32 *)
  w 0x2ea78028;         (* arm_UMLAL_VEC Q8 Q1 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x2ea78049;         (* arm_UMLAL_VEC Q9 Q2 Q7 32 *)
  w 0x6ea7804a;         (* arm_UMLAL2_VEC Q10 Q2 Q7 32 *)
  w 0x2ea7806a;         (* arm_UMLAL_VEC Q10 Q3 Q7 32 *)
  w 0x2ea78090;         (* arm_UMLAL_VEC Q16 Q4 Q7 32 *)
  w 0x6ea7806b;         (* arm_UMLAL2_VEC Q11 Q3 Q7 32 *)
  w 0x3dc01487;         (* arm_LDR Q7 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea7808c;         (* arm_UMLAL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea780ac;         (* arm_UMLAL_VEC Q12 Q5 Q7 32 *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7800f;         (* arm_UMLAL_VEC Q15 Q0 Q7 32 *)
  w 0x6ea78010;         (* arm_UMLAL2_VEC Q16 Q0 Q7 32 *)
  w 0x3cdf0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78028;         (* arm_UMLAL2_VEC Q8 Q1 Q7 32 *)
  w 0x2ea78048;         (* arm_UMLAL_VEC Q8 Q2 Q7 32 *)
  w 0x6ea78049;         (* arm_UMLAL2_VEC Q9 Q2 Q7 32 *)
  w 0x2ea78069;         (* arm_UMLAL_VEC Q9 Q3 Q7 32 *)
  w 0x2ea7808f;         (* arm_UMLAL_VEC Q15 Q4 Q7 32 *)
  w 0x6ea7806a;         (* arm_UMLAL2_VEC Q10 Q3 Q7 32 *)
  w 0x6ea78090;         (* arm_UMLAL2_VEC Q16 Q4 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x3dc01087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea780ac;         (* arm_UMLAL2_VEC Q12 Q5 Q7 32 *)
  w 0x2ea780cc;         (* arm_UMLAL_VEC Q12 Q6 Q7 32 *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7800d;         (* arm_UMLAL_VEC Q13 Q0 Q7 32 *)
  w 0x6ea7800f;         (* arm_UMLAL2_VEC Q15 Q0 Q7 32 *)
  w 0x3cde0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78048;         (* arm_UMLAL2_VEC Q8 Q2 Q7 32 *)
  w 0x2ea78068;         (* arm_UMLAL_VEC Q8 Q3 Q7 32 *)
  w 0x2ea7808d;         (* arm_UMLAL_VEC Q13 Q4 Q7 32 *)
  w 0x6ea78069;         (* arm_UMLAL2_VEC Q9 Q3 Q7 32 *)
  w 0x6ea7808f;         (* arm_UMLAL2_VEC Q15 Q4 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00c87;         (* arm_LDR Q7 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea780cc;         (* arm_UMLAL2_VEC Q12 Q6 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x6ea7800d;         (* arm_UMLAL2_VEC Q13 Q0 Q7 32 *)
  w 0x3dc00887;         (* arm_LDR Q7 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x3cda0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea781c9;         (* arm_UMLAL_VEC Q9 Q14 Q7 32 *)
  w 0x6ea781ca;         (* arm_UMLAL2_VEC Q10 Q14 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x2ea7804b;         (* arm_UMLAL_VEC Q11 Q2 Q7 32 *)
  w 0x3cdb0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea781ca;         (* arm_UMLAL_VEC Q10 Q14 Q7 32 *)
  w 0x6ea781cb;         (* arm_UMLAL2_VEC Q11 Q14 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x3cdc0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea781cb;         (* arm_UMLAL_VEC Q11 Q14 Q7 32 *)
  w 0x4ee88587;         (* arm_ADD_VEC Q7 Q12 Q8 64 128 *)
  w 0x4ee985ac;         (* arm_ADD_VEC Q12 Q13 Q9 64 128 *)
  w 0x4eea85ed;         (* arm_ADD_VEC Q13 Q15 Q10 64 128 *)
  w 0x4eeb860f;         (* arm_ADD_VEC Q15 Q16 Q11 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea485d1;         (* arm_ADD_VEC Q17 Q14 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea08474;         (* arm_ADD_VEC Q20 Q3 Q0 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee886a8;         (* arm_SUB_VEC Q8 Q21 Q8 64 128 *)
  w 0x6ee986c9;         (* arm_SUB_VEC Q9 Q22 Q9 64 128 *)
  w 0x6eea86ea;         (* arm_SUB_VEC Q10 Q23 Q10 64 128 *)
  w 0x6eeb870b;         (* arm_SUB_VEC Q11 Q24 Q11 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c1d5;         (* arm_UMULL_VEC Q21 Q14 Q16 32 *)
  w 0x6eb0c1d6;         (* arm_UMULL2_VEC Q22 Q14 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0801c;         (* arm_UMLAL_VEC Q28 Q0 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb081d5;         (* arm_UMLAL2_VEC Q21 Q14 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb081d8;         (* arm_UMLAL_VEC Q24 Q14 Q16 32 *)
  w 0x6eb0801c;         (* arm_UMLAL2_VEC Q28 Q0 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0801b;         (* arm_UMLAL_VEC Q27 Q0 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0801a;         (* arm_UMLAL_VEC Q26 Q0 Q16 32 *)
  w 0x6eb0801b;         (* arm_UMLAL2_VEC Q27 Q0 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea38019;         (* arm_UMLAL_VEC Q25 Q0 Q3 32 *)
  w 0x6ea3801a;         (* arm_UMLAL2_VEC Q26 Q0 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea38019;         (* arm_UMLAL2_VEC Q25 Q0 Q3 32 *)
  w 0x3cda8080;         (* arm_LDR Q0 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea081d6;         (* arm_UMLAL_VEC Q22 Q14 Q0 32 *)
  w 0x6ea081d7;         (* arm_UMLAL2_VEC Q23 Q14 Q0 32 *)
  w 0x2ea08037;         (* arm_UMLAL_VEC Q23 Q1 Q0 32 *)
  w 0x6ea08038;         (* arm_UMLAL2_VEC Q24 Q1 Q0 32 *)
  w 0x2ea08058;         (* arm_UMLAL_VEC Q24 Q2 Q0 32 *)
  w 0x3cdb8080;         (* arm_LDR Q0 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea081d7;         (* arm_UMLAL_VEC Q23 Q14 Q0 32 *)
  w 0x6ea081d8;         (* arm_UMLAL2_VEC Q24 Q14 Q0 32 *)
  w 0x2ea08038;         (* arm_UMLAL_VEC Q24 Q1 Q0 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c24e;         (* arm_UMULL2_VEC Q14 Q18 Q4 32 *)
  w 0x2ea4826e;         (* arm_UMLAL_VEC Q14 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4826e;         (* arm_UMLAL2_VEC Q14 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea4828e;         (* arm_UMLAL_VEC Q14 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea4828e;         (* arm_UMLAL2_VEC Q14 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea4822e;         (* arm_UMLAL2_VEC Q14 Q17 Q4 32 *)
  w 0x2ea4824e;         (* arm_UMLAL_VEC Q14 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea4822e;         (* arm_UMLAL_VEC Q14 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef785c6;         (* arm_SUB_VEC Q6 Q14 Q23 64 128 *)
  w 0x6ef8860e;         (* arm_SUB_VEC Q14 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641504;         (* arm_USRA_VEC Q4 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f64140c;         (* arm_USRA_VEC Q12 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f641489;         (* arm_USRA_VEC Q9 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f641581;         (* arm_USRA_VEC Q1 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641525;         (* arm_USRA_VEC Q5 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64142d;         (* arm_USRA_VEC Q13 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414aa;         (* arm_USRA_VEC Q10 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415a2;         (* arm_USRA_VEC Q2 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641546;         (* arm_USRA_VEC Q6 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cb;         (* arm_USRA_VEC Q11 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f64156e;         (* arm_USRA_VEC Q14 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f641468;         (* arm_USRA_VEC Q8 Q3 28 64 128 *)
  w 0x6f6415c8;         (* arm_USRA_VEC Q8 Q14 28 64 128 *)
  w 0x6f6415c7;         (* arm_USRA_VEC Q7 Q14 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641504;         (* arm_USRA_VEC Q4 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e811981;         (* arm_UZP1 Q1 Q12 Q1 32 *)
  w 0x4e8219a2;         (* arm_UZP1 Q2 Q13 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841904;         (* arm_UZP1 Q4 Q8 Q4 32 *)
  w 0x4e851925;         (* arm_UZP1 Q5 Q9 Q5 32 *)
  w 0x4e861946;         (* arm_UZP1 Q6 Q10 Q6 32 *)
  w 0x4e8e1967;         (* arm_UZP1 Q7 Q11 Q14 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad002408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad012c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&32))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad020400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad030c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&96))) *)
  w 0xad4407e0;         (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad450fe2;         (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad4617e4;         (* arm_LDP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad471fe6;         (* arm_LDP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ea00800;         (* arm_REV64_VEC Q0 Q0 32 *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0x4ea00842;         (* arm_REV64_VEC Q2 Q2 32 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0x4ea00884;         (* arm_REV64_VEC Q4 Q4 32 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0x4ea008c6;         (* arm_REV64_VEC Q6 Q6 32 *)
  w 0x4ea008e7;         (* arm_REV64_VEC Q7 Q7 32 *)
  w 0x3cd90088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c009;         (* arm_UMULL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8c00a;         (* arm_UMULL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x6ea8c02b;         (* arm_UMULL2_VEC Q11 Q1 Q8 32 *)
  w 0x2ea8804b;         (* arm_UMLAL_VEC Q11 Q2 Q8 32 *)
  w 0x6ea8c04c;         (* arm_UMULL2_VEC Q12 Q2 Q8 32 *)
  w 0x2ea8806c;         (* arm_UMLAL_VEC Q12 Q3 Q8 32 *)
  w 0x3cdd0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c08d;         (* arm_UMULL_VEC Q13 Q4 Q8 32 *)
  w 0x6ea88069;         (* arm_UMLAL2_VEC Q9 Q3 Q8 32 *)
  w 0x6ea8c08e;         (* arm_UMULL2_VEC Q14 Q4 Q8 32 *)
  w 0x2ea880ae;         (* arm_UMLAL_VEC Q14 Q5 Q8 32 *)
  w 0x6ea8c0af;         (* arm_UMULL2_VEC Q15 Q5 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x2ea8804a;         (* arm_UMLAL_VEC Q10 Q2 Q8 32 *)
  w 0x6ea8804b;         (* arm_UMLAL2_VEC Q11 Q2 Q8 32 *)
  w 0x2ea8806b;         (* arm_UMLAL_VEC Q11 Q3 Q8 32 *)
  w 0x2ea88090;         (* arm_UMLAL_VEC Q16 Q4 Q8 32 *)
  w 0x6ea8806c;         (* arm_UMLAL2_VEC Q12 Q3 Q8 32 *)
  w 0x3dc01488;         (* arm_LDR Q8 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea8808d;         (* arm_UMLAL2_VEC Q13 Q4 Q8 32 *)
  w 0x2ea880ad;         (* arm_UMLAL_VEC Q13 Q5 Q8 32 *)
  w 0x6ea880ae;         (* arm_UMLAL2_VEC Q14 Q5 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea880f0;         (* arm_UMLAL2_VEC Q16 Q7 Q8 32 *)
  w 0x3cdf0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x2ea88049;         (* arm_UMLAL_VEC Q9 Q2 Q8 32 *)
  w 0x6ea8804a;         (* arm_UMLAL2_VEC Q10 Q2 Q8 32 *)
  w 0x2ea8806a;         (* arm_UMLAL_VEC Q10 Q3 Q8 32 *)
  w 0x2ea8808f;         (* arm_UMLAL_VEC Q15 Q4 Q8 32 *)
  w 0x6ea8806b;         (* arm_UMLAL2_VEC Q11 Q3 Q8 32 *)
  w 0x6ea88090;         (* arm_UMLAL2_VEC Q16 Q4 Q8 32 *)
  w 0x2ea880b0;         (* arm_UMLAL_VEC Q16 Q5 Q8 32 *)
  w 0x3dc01088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea880ad;         (* arm_UMLAL2_VEC Q13 Q5 Q8 32 *)
  w 0x2ea880cd;         (* arm_UMLAL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea880ce;         (* arm_UMLAL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x3cde0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea88049;         (* arm_UMLAL2_VEC Q9 Q2 Q8 32 *)
  w 0x2ea88069;         (* arm_UMLAL_VEC Q9 Q3 Q8 32 *)
  w 0x2ea8808e;         (* arm_UMLAL_VEC Q14 Q4 Q8 32 *)
  w 0x6ea8806a;         (* arm_UMLAL2_VEC Q10 Q3 Q8 32 *)
  w 0x6ea8808f;         (* arm_UMLAL2_VEC Q15 Q4 Q8 32 *)
  w 0x2ea880af;         (* arm_UMLAL_VEC Q15 Q5 Q8 32 *)
  w 0x6ea880b0;         (* arm_UMLAL2_VEC Q16 Q5 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x3dc00c88;         (* arm_LDR Q8 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x3dc00888;         (* arm_LDR Q8 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x3cda0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8800b;         (* arm_UMLAL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x2ea8804c;         (* arm_UMLAL_VEC Q12 Q2 Q8 32 *)
  w 0x3cdb0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdc0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea48411;         (* arm_ADD_VEC Q17 Q0 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea78474;         (* arm_ADD_VEC Q20 Q3 Q7 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c015;         (* arm_UMULL_VEC Q21 Q0 Q16 32 *)
  w 0x6eb0c016;         (* arm_UMULL2_VEC Q22 Q0 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08018;         (* arm_UMLAL_VEC Q24 Q0 Q16 32 *)
  w 0x6eb080fc;         (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea380f9;         (* arm_UMLAL_VEC Q25 Q7 Q3 32 *)
  w 0x6ea380fa;         (* arm_UMLAL2_VEC Q26 Q7 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea380f9;         (* arm_UMLAL2_VEC Q25 Q7 Q3 32 *)
  w 0x3cda8083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea38016;         (* arm_UMLAL_VEC Q22 Q0 Q3 32 *)
  w 0x6ea38017;         (* arm_UMLAL2_VEC Q23 Q0 Q3 32 *)
  w 0x2ea38037;         (* arm_UMLAL_VEC Q23 Q1 Q3 32 *)
  w 0x6ea38038;         (* arm_UMLAL2_VEC Q24 Q1 Q3 32 *)
  w 0x2ea38058;         (* arm_UMLAL_VEC Q24 Q2 Q3 32 *)
  w 0x3cdb8082;         (* arm_LDR Q2 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea28017;         (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  w 0x6ea28018;         (* arm_UMLAL2_VEC Q24 Q0 Q2 32 *)
  w 0x2ea28038;         (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad042408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad052c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&160))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad060400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&192))) *)
  w 0xad070c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&224))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xad480400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&256))) *)
  w 0xad490c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&288))) *)
  w 0xad4a1404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&320))) *)
  w 0xad4b1c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&352))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x911483e4;         (* arm_ADD X4 SP (rvalue (word 1312)) *)
  w 0x4ea58507;         (* arm_ADD_VEC Q7 Q8 Q5 32 128 *)
  w 0x4ea28409;         (* arm_ADD_VEC Q9 Q0 Q2 32 128 *)
  w 0x4ea6848a;         (* arm_ADD_VEC Q10 Q4 Q6 32 128 *)
  w 0x4ea3842b;         (* arm_ADD_VEC Q11 Q1 Q3 32 128 *)
  w 0x4ea584ec;         (* arm_ADD_VEC Q12 Q7 Q5 32 128 *)
  w 0x4ea2852d;         (* arm_ADD_VEC Q13 Q9 Q2 32 128 *)
  w 0x4ea6854e;         (* arm_ADD_VEC Q14 Q10 Q6 32 128 *)
  w 0x4ea3856f;         (* arm_ADD_VEC Q15 Q11 Q3 32 128 *)
  w 0xad3c8088;         (* arm_STP Q8 Q0 X4 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3d8484;         (* arm_STP Q4 Q1 X4 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3e8885;         (* arm_STP Q5 Q2 X4 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3f8c86;         (* arm_STP Q6 Q3 X4 (Immediate_Offset (iword (-- &16))) *)
  w 0xad012487;         (* arm_STP Q7 Q9 X4 (Immediate_Offset (iword (&32))) *)
  w 0xad022c8a;         (* arm_STP Q10 Q11 X4 (Immediate_Offset (iword (&64))) *)
  w 0xad03b48c;         (* arm_STP Q12 Q13 X4 (Immediate_Offset (iword (&112))) *)
  w 0xad04bc8e;         (* arm_STP Q14 Q15 X4 (Immediate_Offset (iword (&144))) *)
  w 0xad4c0400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&384))) *)
  w 0xad4d0c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&416))) *)
  w 0xad4e1404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&448))) *)
  w 0xad4f1c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&480))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x911983e5;         (* arm_ADD X5 SP (rvalue (word 1632)) *)
  w 0x4ea58507;         (* arm_ADD_VEC Q7 Q8 Q5 32 128 *)
  w 0x4ea28409;         (* arm_ADD_VEC Q9 Q0 Q2 32 128 *)
  w 0x4ea6848a;         (* arm_ADD_VEC Q10 Q4 Q6 32 128 *)
  w 0x4ea3842b;         (* arm_ADD_VEC Q11 Q1 Q3 32 128 *)
  w 0x4ea584ec;         (* arm_ADD_VEC Q12 Q7 Q5 32 128 *)
  w 0x4ea2852d;         (* arm_ADD_VEC Q13 Q9 Q2 32 128 *)
  w 0x4ea6854e;         (* arm_ADD_VEC Q14 Q10 Q6 32 128 *)
  w 0x4ea3856f;         (* arm_ADD_VEC Q15 Q11 Q3 32 128 *)
  w 0xad3c80a8;         (* arm_STP Q8 Q0 X5 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3d84a4;         (* arm_STP Q4 Q1 X5 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3e88a5;         (* arm_STP Q5 Q2 X5 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3f8ca6;         (* arm_STP Q6 Q3 X5 (Immediate_Offset (iword (-- &16))) *)
  w 0xad0124a7;         (* arm_STP Q7 Q9 X5 (Immediate_Offset (iword (&32))) *)
  w 0xad022caa;         (* arm_STP Q10 Q11 X5 (Immediate_Offset (iword (&64))) *)
  w 0xad03b4ac;         (* arm_STP Q12 Q13 X5 (Immediate_Offset (iword (&112))) *)
  w 0xad04bcae;         (* arm_STP Q14 Q15 X5 (Immediate_Offset (iword (&144))) *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x3cd90087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c109;         (* arm_UMULL_VEC Q9 Q8 Q7 32 *)
  w 0x6ea7c10a;         (* arm_UMULL2_VEC Q10 Q8 Q7 32 *)
  w 0x2ea7800a;         (* arm_UMLAL_VEC Q10 Q0 Q7 32 *)
  w 0x6ea7c00b;         (* arm_UMULL2_VEC Q11 Q0 Q7 32 *)
  w 0x2ea7808b;         (* arm_UMLAL_VEC Q11 Q4 Q7 32 *)
  w 0x6ea7c08c;         (* arm_UMULL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea7802c;         (* arm_UMLAL_VEC Q12 Q1 Q7 32 *)
  w 0x3cdd0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c0ad;         (* arm_UMULL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c0ae;         (* arm_UMULL2_VEC Q14 Q5 Q7 32 *)
  w 0x2ea7804e;         (* arm_UMLAL_VEC Q14 Q2 Q7 32 *)
  w 0x6ea7c04f;         (* arm_UMULL2_VEC Q15 Q2 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78070;         (* arm_UMLAL_VEC Q16 Q3 Q7 32 *)
  w 0x3dc00087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea78109;         (* arm_UMLAL2_VEC Q9 Q8 Q7 32 *)
  w 0x2ea78009;         (* arm_UMLAL_VEC Q9 Q0 Q7 32 *)
  w 0x6ea7800a;         (* arm_UMLAL2_VEC Q10 Q0 Q7 32 *)
  w 0x2ea7808a;         (* arm_UMLAL_VEC Q10 Q4 Q7 32 *)
  w 0x6ea7808b;         (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x6ea7802c;         (* arm_UMLAL2_VEC Q12 Q1 Q7 32 *)
  w 0x3dc01487;         (* arm_LDR Q7 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea7804d;         (* arm_UMLAL_VEC Q13 Q2 Q7 32 *)
  w 0x6ea7804e;         (* arm_UMLAL2_VEC Q14 Q2 Q7 32 *)
  w 0x2ea780ce;         (* arm_UMLAL_VEC Q14 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7806f;         (* arm_UMLAL_VEC Q15 Q3 Q7 32 *)
  w 0x6ea78070;         (* arm_UMLAL2_VEC Q16 Q3 Q7 32 *)
  w 0x3cdf0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78009;         (* arm_UMLAL2_VEC Q9 Q0 Q7 32 *)
  w 0x2ea78089;         (* arm_UMLAL_VEC Q9 Q4 Q7 32 *)
  w 0x6ea7808a;         (* arm_UMLAL2_VEC Q10 Q4 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea78050;         (* arm_UMLAL_VEC Q16 Q2 Q7 32 *)
  w 0x3dc01087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780ce;         (* arm_UMLAL2_VEC Q14 Q6 Q7 32 *)
  w 0x2ea7806e;         (* arm_UMLAL_VEC Q14 Q3 Q7 32 *)
  w 0x6ea7806f;         (* arm_UMLAL2_VEC Q15 Q3 Q7 32 *)
  w 0x3cde0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78089;         (* arm_UMLAL2_VEC Q9 Q4 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x2ea780ae;         (* arm_UMLAL_VEC Q14 Q5 Q7 32 *)
  w 0x6ea7802a;         (* arm_UMLAL2_VEC Q10 Q1 Q7 32 *)
  w 0x6ea780af;         (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea7804f;         (* arm_UMLAL_VEC Q15 Q2 Q7 32 *)
  w 0x6ea78050;         (* arm_UMLAL2_VEC Q16 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00c87;         (* arm_LDR Q7 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7806d;         (* arm_UMLAL_VEC Q13 Q3 Q7 32 *)
  w 0x6ea7806e;         (* arm_UMLAL2_VEC Q14 Q3 Q7 32 *)
  w 0x3dc00887;         (* arm_LDR Q7 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea7806d;         (* arm_UMLAL2_VEC Q13 Q3 Q7 32 *)
  w 0x3cda0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea7810a;         (* arm_UMLAL_VEC Q10 Q8 Q7 32 *)
  w 0x6ea7810b;         (* arm_UMLAL2_VEC Q11 Q8 Q7 32 *)
  w 0x2ea7800b;         (* arm_UMLAL_VEC Q11 Q0 Q7 32 *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x2ea7808c;         (* arm_UMLAL_VEC Q12 Q4 Q7 32 *)
  w 0x3cdb0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea7810b;         (* arm_UMLAL_VEC Q11 Q8 Q7 32 *)
  w 0x6ea7810c;         (* arm_UMLAL2_VEC Q12 Q8 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x3cdc0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea7810c;         (* arm_UMLAL_VEC Q12 Q8 Q7 32 *)
  w 0x4ee985a7;         (* arm_ADD_VEC Q7 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea58511;         (* arm_ADD_VEC Q17 Q8 Q5 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea68493;         (* arm_ADD_VEC Q19 Q4 Q6 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c115;         (* arm_UMULL_VEC Q21 Q8 Q16 32 *)
  w 0x6eb0c116;         (* arm_UMULL2_VEC Q22 Q8 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb08097;         (* arm_UMLAL_VEC Q23 Q4 Q16 32 *)
  w 0x6eb0c098;         (* arm_UMULL2_VEC Q24 Q4 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0b9;         (* arm_UMULL_VEC Q25 Q5 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0ba;         (* arm_UMULL2_VEC Q26 Q5 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08115;         (* arm_UMLAL2_VEC Q21 Q8 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb08097;         (* arm_UMLAL2_VEC Q23 Q4 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08118;         (* arm_UMLAL_VEC Q24 Q8 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08096;         (* arm_UMLAL_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08095;         (* arm_UMLAL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08096;         (* arm_UMLAL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080bb;         (* arm_UMLAL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea180d9;         (* arm_UMLAL2_VEC Q25 Q6 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc28081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18116;         (* arm_UMLAL_VEC Q22 Q8 Q1 32 *)
  w 0x6ea18117;         (* arm_UMLAL2_VEC Q23 Q8 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea18098;         (* arm_UMLAL_VEC Q24 Q4 Q1 32 *)
  w 0x3cdb8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18118;         (* arm_UMLAL2_VEC Q24 Q8 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c248;         (* arm_UMULL2_VEC Q8 Q18 Q4 32 *)
  w 0x2ea48268;         (* arm_UMLAL_VEC Q8 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48268;         (* arm_UMLAL2_VEC Q8 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48288;         (* arm_UMLAL_VEC Q8 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48288;         (* arm_UMLAL2_VEC Q8 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48228;         (* arm_UMLAL2_VEC Q8 Q17 Q4 32 *)
  w 0x2ea48248;         (* arm_UMLAL_VEC Q8 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48228;         (* arm_UMLAL_VEC Q8 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef78506;         (* arm_SUB_VEC Q6 Q8 Q23 64 128 *)
  w 0x6ef88608;         (* arm_SUB_VEC Q8 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641588;         (* arm_USRA_VEC Q8 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f641509;         (* arm_USRA_VEC Q9 Q8 28 64 128 *)
  w 0x6f641507;         (* arm_USRA_VEC Q7 Q8 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e881987;         (* arm_UZP1 Q7 Q12 Q8 32 *)
  w 0xad0007e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  w 0xad010fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  w 0xad0217e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&64))) *)
  w 0xad031fe6;         (* arm_STP Q6 Q7 SP (Immediate_Offset (iword (&96))) *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x4e803888;         (* arm_ZIP1 Q8 Q4 Q0 32 128 *)
  w 0x4e807880;         (* arm_ZIP2 Q0 Q4 Q0 32 128 *)
  w 0x4e8138a4;         (* arm_ZIP1 Q4 Q5 Q1 32 128 *)
  w 0x4e8178a1;         (* arm_ZIP2 Q1 Q5 Q1 32 128 *)
  w 0x4e8238c5;         (* arm_ZIP1 Q5 Q6 Q2 32 128 *)
  w 0x4e8278c2;         (* arm_ZIP2 Q2 Q6 Q2 32 128 *)
  w 0x4e8338e6;         (* arm_ZIP1 Q6 Q7 Q3 32 128 *)
  w 0x4e8378e3;         (* arm_ZIP2 Q3 Q7 Q3 32 128 *)
  w 0x3cd90087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c109;         (* arm_UMULL_VEC Q9 Q8 Q7 32 *)
  w 0x6ea7c10a;         (* arm_UMULL2_VEC Q10 Q8 Q7 32 *)
  w 0x2ea7800a;         (* arm_UMLAL_VEC Q10 Q0 Q7 32 *)
  w 0x6ea7c00b;         (* arm_UMULL2_VEC Q11 Q0 Q7 32 *)
  w 0x2ea7808b;         (* arm_UMLAL_VEC Q11 Q4 Q7 32 *)
  w 0x6ea7c08c;         (* arm_UMULL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea7802c;         (* arm_UMLAL_VEC Q12 Q1 Q7 32 *)
  w 0x3cdd0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c0ad;         (* arm_UMULL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c0ae;         (* arm_UMULL2_VEC Q14 Q5 Q7 32 *)
  w 0x2ea7804e;         (* arm_UMLAL_VEC Q14 Q2 Q7 32 *)
  w 0x6ea7c04f;         (* arm_UMULL2_VEC Q15 Q2 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78070;         (* arm_UMLAL_VEC Q16 Q3 Q7 32 *)
  w 0x3dc00087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea78109;         (* arm_UMLAL2_VEC Q9 Q8 Q7 32 *)
  w 0x2ea78009;         (* arm_UMLAL_VEC Q9 Q0 Q7 32 *)
  w 0x6ea7800a;         (* arm_UMLAL2_VEC Q10 Q0 Q7 32 *)
  w 0x2ea7808a;         (* arm_UMLAL_VEC Q10 Q4 Q7 32 *)
  w 0x6ea7808b;         (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x6ea7802c;         (* arm_UMLAL2_VEC Q12 Q1 Q7 32 *)
  w 0x3dc01487;         (* arm_LDR Q7 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea7804d;         (* arm_UMLAL_VEC Q13 Q2 Q7 32 *)
  w 0x6ea7804e;         (* arm_UMLAL2_VEC Q14 Q2 Q7 32 *)
  w 0x2ea780ce;         (* arm_UMLAL_VEC Q14 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7806f;         (* arm_UMLAL_VEC Q15 Q3 Q7 32 *)
  w 0x6ea78070;         (* arm_UMLAL2_VEC Q16 Q3 Q7 32 *)
  w 0x3cdf0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78009;         (* arm_UMLAL2_VEC Q9 Q0 Q7 32 *)
  w 0x2ea78089;         (* arm_UMLAL_VEC Q9 Q4 Q7 32 *)
  w 0x6ea7808a;         (* arm_UMLAL2_VEC Q10 Q4 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea78050;         (* arm_UMLAL_VEC Q16 Q2 Q7 32 *)
  w 0x3dc01087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780ce;         (* arm_UMLAL2_VEC Q14 Q6 Q7 32 *)
  w 0x2ea7806e;         (* arm_UMLAL_VEC Q14 Q3 Q7 32 *)
  w 0x6ea7806f;         (* arm_UMLAL2_VEC Q15 Q3 Q7 32 *)
  w 0x3cde0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78089;         (* arm_UMLAL2_VEC Q9 Q4 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x2ea780ae;         (* arm_UMLAL_VEC Q14 Q5 Q7 32 *)
  w 0x6ea7802a;         (* arm_UMLAL2_VEC Q10 Q1 Q7 32 *)
  w 0x6ea780af;         (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea7804f;         (* arm_UMLAL_VEC Q15 Q2 Q7 32 *)
  w 0x6ea78050;         (* arm_UMLAL2_VEC Q16 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00c87;         (* arm_LDR Q7 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7806d;         (* arm_UMLAL_VEC Q13 Q3 Q7 32 *)
  w 0x6ea7806e;         (* arm_UMLAL2_VEC Q14 Q3 Q7 32 *)
  w 0x3dc00887;         (* arm_LDR Q7 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea7806d;         (* arm_UMLAL2_VEC Q13 Q3 Q7 32 *)
  w 0x3cda0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea7810a;         (* arm_UMLAL_VEC Q10 Q8 Q7 32 *)
  w 0x6ea7810b;         (* arm_UMLAL2_VEC Q11 Q8 Q7 32 *)
  w 0x2ea7800b;         (* arm_UMLAL_VEC Q11 Q0 Q7 32 *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x2ea7808c;         (* arm_UMLAL_VEC Q12 Q4 Q7 32 *)
  w 0x3cdb0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea7810b;         (* arm_UMLAL_VEC Q11 Q8 Q7 32 *)
  w 0x6ea7810c;         (* arm_UMLAL2_VEC Q12 Q8 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x3cdc0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea7810c;         (* arm_UMLAL_VEC Q12 Q8 Q7 32 *)
  w 0x4ee985a7;         (* arm_ADD_VEC Q7 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea58511;         (* arm_ADD_VEC Q17 Q8 Q5 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea68493;         (* arm_ADD_VEC Q19 Q4 Q6 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c115;         (* arm_UMULL_VEC Q21 Q8 Q16 32 *)
  w 0x6eb0c116;         (* arm_UMULL2_VEC Q22 Q8 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb08097;         (* arm_UMLAL_VEC Q23 Q4 Q16 32 *)
  w 0x6eb0c098;         (* arm_UMULL2_VEC Q24 Q4 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0b9;         (* arm_UMULL_VEC Q25 Q5 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0ba;         (* arm_UMULL2_VEC Q26 Q5 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08115;         (* arm_UMLAL2_VEC Q21 Q8 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb08097;         (* arm_UMLAL2_VEC Q23 Q4 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08118;         (* arm_UMLAL_VEC Q24 Q8 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08096;         (* arm_UMLAL_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08095;         (* arm_UMLAL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08096;         (* arm_UMLAL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080bb;         (* arm_UMLAL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea180d9;         (* arm_UMLAL2_VEC Q25 Q6 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc28081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18116;         (* arm_UMLAL_VEC Q22 Q8 Q1 32 *)
  w 0x6ea18117;         (* arm_UMLAL2_VEC Q23 Q8 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea18098;         (* arm_UMLAL_VEC Q24 Q4 Q1 32 *)
  w 0x3cdb8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18118;         (* arm_UMLAL2_VEC Q24 Q8 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c248;         (* arm_UMULL2_VEC Q8 Q18 Q4 32 *)
  w 0x2ea48268;         (* arm_UMLAL_VEC Q8 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48268;         (* arm_UMLAL2_VEC Q8 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48288;         (* arm_UMLAL_VEC Q8 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48288;         (* arm_UMLAL2_VEC Q8 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48228;         (* arm_UMLAL2_VEC Q8 Q17 Q4 32 *)
  w 0x2ea48248;         (* arm_UMLAL_VEC Q8 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48228;         (* arm_UMLAL_VEC Q8 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef78506;         (* arm_SUB_VEC Q6 Q8 Q23 64 128 *)
  w 0x6ef88608;         (* arm_SUB_VEC Q8 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641588;         (* arm_USRA_VEC Q8 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f641509;         (* arm_USRA_VEC Q9 Q8 28 64 128 *)
  w 0x6f641507;         (* arm_USRA_VEC Q7 Q8 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e881987;         (* arm_UZP1 Q7 Q12 Q8 32 *)
  w 0xad0407e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad050fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad0617e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad071fe6;         (* arm_STP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0xad460400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&192))) *)
  w 0xad470c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&224))) *)
  w 0xad441404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad451c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&160))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x3cd900a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c109;         (* arm_UMULL_VEC Q9 Q8 Q7 32 *)
  w 0x6ea7c10a;         (* arm_UMULL2_VEC Q10 Q8 Q7 32 *)
  w 0x2ea7800a;         (* arm_UMLAL_VEC Q10 Q0 Q7 32 *)
  w 0x6ea7c00b;         (* arm_UMULL2_VEC Q11 Q0 Q7 32 *)
  w 0x2ea7808b;         (* arm_UMLAL_VEC Q11 Q4 Q7 32 *)
  w 0x6ea7c08c;         (* arm_UMULL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea7802c;         (* arm_UMLAL_VEC Q12 Q1 Q7 32 *)
  w 0x3cdd00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c0ad;         (* arm_UMULL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c0ae;         (* arm_UMULL2_VEC Q14 Q5 Q7 32 *)
  w 0x2ea7804e;         (* arm_UMLAL_VEC Q14 Q2 Q7 32 *)
  w 0x6ea7c04f;         (* arm_UMULL2_VEC Q15 Q2 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78070;         (* arm_UMLAL_VEC Q16 Q3 Q7 32 *)
  w 0x3dc000a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 0)) *)
  w 0x6ea78109;         (* arm_UMLAL2_VEC Q9 Q8 Q7 32 *)
  w 0x2ea78009;         (* arm_UMLAL_VEC Q9 Q0 Q7 32 *)
  w 0x6ea7800a;         (* arm_UMLAL2_VEC Q10 Q0 Q7 32 *)
  w 0x2ea7808a;         (* arm_UMLAL_VEC Q10 Q4 Q7 32 *)
  w 0x6ea7808b;         (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x6ea7802c;         (* arm_UMLAL2_VEC Q12 Q1 Q7 32 *)
  w 0x3dc014a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 80)) *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea7804d;         (* arm_UMLAL_VEC Q13 Q2 Q7 32 *)
  w 0x6ea7804e;         (* arm_UMLAL2_VEC Q14 Q2 Q7 32 *)
  w 0x2ea780ce;         (* arm_UMLAL_VEC Q14 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7806f;         (* arm_UMLAL_VEC Q15 Q3 Q7 32 *)
  w 0x6ea78070;         (* arm_UMLAL2_VEC Q16 Q3 Q7 32 *)
  w 0x3cdf00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78009;         (* arm_UMLAL2_VEC Q9 Q0 Q7 32 *)
  w 0x2ea78089;         (* arm_UMLAL_VEC Q9 Q4 Q7 32 *)
  w 0x6ea7808a;         (* arm_UMLAL2_VEC Q10 Q4 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea78050;         (* arm_UMLAL_VEC Q16 Q2 Q7 32 *)
  w 0x3dc010a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 64)) *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780ce;         (* arm_UMLAL2_VEC Q14 Q6 Q7 32 *)
  w 0x2ea7806e;         (* arm_UMLAL_VEC Q14 Q3 Q7 32 *)
  w 0x6ea7806f;         (* arm_UMLAL2_VEC Q15 Q3 Q7 32 *)
  w 0x3cde00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78089;         (* arm_UMLAL2_VEC Q9 Q4 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x2ea780ae;         (* arm_UMLAL_VEC Q14 Q5 Q7 32 *)
  w 0x6ea7802a;         (* arm_UMLAL2_VEC Q10 Q1 Q7 32 *)
  w 0x6ea780af;         (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea7804f;         (* arm_UMLAL_VEC Q15 Q2 Q7 32 *)
  w 0x6ea78050;         (* arm_UMLAL2_VEC Q16 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00ca7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 48)) *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7806d;         (* arm_UMLAL_VEC Q13 Q3 Q7 32 *)
  w 0x6ea7806e;         (* arm_UMLAL2_VEC Q14 Q3 Q7 32 *)
  w 0x3dc008a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 32)) *)
  w 0x6ea7806d;         (* arm_UMLAL2_VEC Q13 Q3 Q7 32 *)
  w 0x3cda00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea7810a;         (* arm_UMLAL_VEC Q10 Q8 Q7 32 *)
  w 0x6ea7810b;         (* arm_UMLAL2_VEC Q11 Q8 Q7 32 *)
  w 0x2ea7800b;         (* arm_UMLAL_VEC Q11 Q0 Q7 32 *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x2ea7808c;         (* arm_UMLAL_VEC Q12 Q4 Q7 32 *)
  w 0x3cdb00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea7810b;         (* arm_UMLAL_VEC Q11 Q8 Q7 32 *)
  w 0x6ea7810c;         (* arm_UMLAL2_VEC Q12 Q8 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x3cdc00a7;         (* arm_LDR Q7 X5 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea7810c;         (* arm_UMLAL_VEC Q12 Q8 Q7 32 *)
  w 0x4ee985a7;         (* arm_ADD_VEC Q7 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc008b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 32)) *)
  w 0x4ea58511;         (* arm_ADD_VEC Q17 Q8 Q5 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea68493;         (* arm_ADD_VEC Q19 Q4 Q6 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc028b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc024b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc020b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01cb0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00cb0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc010b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc014b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd980b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c115;         (* arm_UMULL_VEC Q21 Q8 Q16 32 *)
  w 0x6eb0c116;         (* arm_UMULL2_VEC Q22 Q8 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb08097;         (* arm_UMLAL_VEC Q23 Q4 Q16 32 *)
  w 0x6eb0c098;         (* arm_UMULL2_VEC Q24 Q4 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0b9;         (* arm_UMULL_VEC Q25 Q5 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0ba;         (* arm_UMULL2_VEC Q26 Q5 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd880b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08115;         (* arm_UMLAL2_VEC Q21 Q8 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb08097;         (* arm_UMLAL2_VEC Q23 Q4 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08118;         (* arm_UMLAL_VEC Q24 Q8 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc080b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08096;         (* arm_UMLAL_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc580b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08095;         (* arm_UMLAL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08096;         (* arm_UMLAL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc480b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080bb;         (* arm_UMLAL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc380a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 56)) *)
  w 0x6ea180d9;         (* arm_UMLAL2_VEC Q25 Q6 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc280a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda80a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18116;         (* arm_UMLAL_VEC Q22 Q8 Q1 32 *)
  w 0x6ea18117;         (* arm_UMLAL2_VEC Q23 Q8 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea18098;         (* arm_UMLAL_VEC Q24 Q4 Q1 32 *)
  w 0x3cdb80a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18118;         (* arm_UMLAL2_VEC Q24 Q8 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc280a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c248;         (* arm_UMULL2_VEC Q8 Q18 Q4 32 *)
  w 0x2ea48268;         (* arm_UMLAL_VEC Q8 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc180a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48268;         (* arm_UMLAL2_VEC Q8 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca80a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48288;         (* arm_UMLAL_VEC Q8 Q20 Q4 32 *)
  w 0x3cc980a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48288;         (* arm_UMLAL2_VEC Q8 Q20 Q4 32 *)
  w 0x3cc880a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc780a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc380a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48228;         (* arm_UMLAL2_VEC Q8 Q17 Q4 32 *)
  w 0x2ea48248;         (* arm_UMLAL_VEC Q8 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc480a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 72)) *)
  w 0x2ea48228;         (* arm_UMLAL_VEC Q8 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc580a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef78506;         (* arm_SUB_VEC Q6 Q8 Q23 64 128 *)
  w 0x6ef88608;         (* arm_SUB_VEC Q8 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641588;         (* arm_USRA_VEC Q8 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f641509;         (* arm_USRA_VEC Q9 Q8 28 64 128 *)
  w 0x6f641507;         (* arm_USRA_VEC Q7 Q8 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e881987;         (* arm_UZP1 Q7 Q12 Q8 32 *)
  w 0x6f07e7e8;         (* arm_MOVI Q8 (word 18446744073709551615) *)
  w 0x6f3c0509;         (* arm_USHR_VEC Q9 Q8 4 32 128 *)
  w 0x4f215529;         (* arm_SHL_VEC Q9 Q9 1 32 128 *)
  w 0x6f3b0508;         (* arm_USHR_VEC Q8 Q8 5 32 128 *)
  w 0x4f225508;         (* arm_SHL_VEC Q8 Q8 2 32 128 *)
  w 0x4ec93908;         (* arm_ZIP1 Q8 Q8 Q9 64 128 *)
  w 0xad402fea;         (* arm_LDP Q10 Q11 SP (Immediate_Offset (iword (&0))) *)
  w 0xad4137ec;         (* arm_LDP Q12 Q13 SP (Immediate_Offset (iword (&32))) *)
  w 0xad423fee;         (* arm_LDP Q14 Q15 SP (Immediate_Offset (iword (&64))) *)
  w 0xad4347f0;         (* arm_LDP Q16 Q17 SP (Immediate_Offset (iword (&96))) *)
  w 0x4ea00952;         (* arm_REV64_VEC Q18 Q10 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eaa864a;         (* arm_SUB_VEC Q10 Q18 Q10 32 128 *)
  w 0x4ea00972;         (* arm_REV64_VEC Q18 Q11 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eab864b;         (* arm_SUB_VEC Q11 Q18 Q11 32 128 *)
  w 0x4ea00992;         (* arm_REV64_VEC Q18 Q12 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eac864c;         (* arm_SUB_VEC Q12 Q18 Q12 32 128 *)
  w 0x4ea009b2;         (* arm_REV64_VEC Q18 Q13 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6ead864d;         (* arm_SUB_VEC Q13 Q18 Q13 32 128 *)
  w 0x4ea009d2;         (* arm_REV64_VEC Q18 Q14 32 *)
  w 0x4ea88652;         (* arm_ADD_VEC Q18 Q18 Q8 32 128 *)
  w 0x6eae864e;         (* arm_SUB_VEC Q14 Q18 Q14 32 128 *)
  w 0x4ea009f2;         (* arm_REV64_VEC Q18 Q15 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eaf864f;         (* arm_SUB_VEC Q15 Q18 Q15 32 128 *)
  w 0x4ea00a12;         (* arm_REV64_VEC Q18 Q16 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eb08650;         (* arm_SUB_VEC Q16 Q18 Q16 32 128 *)
  w 0x4ea00a32;         (* arm_REV64_VEC Q18 Q17 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6eb18651;         (* arm_SUB_VEC Q17 Q18 Q17 32 128 *)
  w 0x4ea00812;         (* arm_REV64_VEC Q18 Q0 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6ea08652;         (* arm_SUB_VEC Q18 Q18 Q0 32 128 *)
  w 0x4e8a2a4a;         (* arm_TRN1 Q10 Q18 Q10 32 128 *)
  w 0x4ea00832;         (* arm_REV64_VEC Q18 Q1 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6ea18652;         (* arm_SUB_VEC Q18 Q18 Q1 32 128 *)
  w 0x4e8b2a4b;         (* arm_TRN1 Q11 Q18 Q11 32 128 *)
  w 0x4ea00852;         (* arm_REV64_VEC Q18 Q2 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6ea28652;         (* arm_SUB_VEC Q18 Q18 Q2 32 128 *)
  w 0x4e8c2a4c;         (* arm_TRN1 Q12 Q18 Q12 32 128 *)
  w 0x4ea00872;         (* arm_REV64_VEC Q18 Q3 32 *)
  w 0x4ea98652;         (* arm_ADD_VEC Q18 Q18 Q9 32 128 *)
  w 0x6ea38652;         (* arm_SUB_VEC Q18 Q18 Q3 32 128 *)
  w 0x4e8d2a4d;         (* arm_TRN1 Q13 Q18 Q13 32 128 *)
  w 0x4ea00892;         (* arm_REV64_VEC Q18 Q4 32 *)
  w 0x4ea88648;         (* arm_ADD_VEC Q8 Q18 Q8 32 128 *)
  w 0x6ea48508;         (* arm_SUB_VEC Q8 Q8 Q4 32 128 *)
  w 0x4e8e2908;         (* arm_TRN1 Q8 Q8 Q14 32 128 *)
  w 0x4ea008ae;         (* arm_REV64_VEC Q14 Q5 32 *)
  w 0x4ea985ce;         (* arm_ADD_VEC Q14 Q14 Q9 32 128 *)
  w 0x6ea585ce;         (* arm_SUB_VEC Q14 Q14 Q5 32 128 *)
  w 0x4e8f29ce;         (* arm_TRN1 Q14 Q14 Q15 32 128 *)
  w 0x4ea008cf;         (* arm_REV64_VEC Q15 Q6 32 *)
  w 0x4ea985ef;         (* arm_ADD_VEC Q15 Q15 Q9 32 128 *)
  w 0x6ea685ef;         (* arm_SUB_VEC Q15 Q15 Q6 32 128 *)
  w 0x4e9029ef;         (* arm_TRN1 Q15 Q15 Q16 32 128 *)
  w 0x4ea008f0;         (* arm_REV64_VEC Q16 Q7 32 *)
  w 0x4ea98609;         (* arm_ADD_VEC Q9 Q16 Q9 32 128 *)
  w 0x6ea78529;         (* arm_SUB_VEC Q9 Q9 Q7 32 128 *)
  w 0x4e912929;         (* arm_TRN1 Q9 Q9 Q17 32 128 *)
  w 0x6f07e7f0;         (* arm_MOVI Q16 (word 18446744073709551615) *)
  w 0x6f3c0610;         (* arm_USHR_VEC Q16 Q16 4 32 128 *)
  w 0x6f240551;         (* arm_USHR_VEC Q17 Q10 28 32 128 *)
  w 0x6f240572;         (* arm_USHR_VEC Q18 Q11 28 32 128 *)
  w 0x6f240593;         (* arm_USHR_VEC Q19 Q12 28 32 128 *)
  w 0x6f2405b4;         (* arm_USHR_VEC Q20 Q13 28 32 128 *)
  w 0x6f240515;         (* arm_USHR_VEC Q21 Q8 28 32 128 *)
  w 0x6f2405d6;         (* arm_USHR_VEC Q22 Q14 28 32 128 *)
  w 0x6f2405f7;         (* arm_USHR_VEC Q23 Q15 28 32 128 *)
  w 0x6f240538;         (* arm_USHR_VEC Q24 Q9 28 32 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6e114310;         (* arm_EXT Q16 Q24 Q17 64 *)
  w 0x4eb0854a;         (* arm_ADD_VEC Q10 Q10 Q16 32 128 *)
  w 0x6e124230;         (* arm_EXT Q16 Q17 Q18 64 *)
  w 0x4eb0856b;         (* arm_ADD_VEC Q11 Q11 Q16 32 128 *)
  w 0x6e134250;         (* arm_EXT Q16 Q18 Q19 64 *)
  w 0x4eb0858c;         (* arm_ADD_VEC Q12 Q12 Q16 32 128 *)
  w 0x6e144270;         (* arm_EXT Q16 Q19 Q20 64 *)
  w 0x4eb085ad;         (* arm_ADD_VEC Q13 Q13 Q16 32 128 *)
  w 0x4eb88690;         (* arm_ADD_VEC Q16 Q20 Q24 32 128 *)
  w 0x6e154210;         (* arm_EXT Q16 Q16 Q21 64 *)
  w 0x4eb08508;         (* arm_ADD_VEC Q8 Q8 Q16 32 128 *)
  w 0x6e1642b0;         (* arm_EXT Q16 Q21 Q22 64 *)
  w 0x4eb085ce;         (* arm_ADD_VEC Q14 Q14 Q16 32 128 *)
  w 0x6e1742d0;         (* arm_EXT Q16 Q22 Q23 64 *)
  w 0x4eb085ef;         (* arm_ADD_VEC Q15 Q15 Q16 32 128 *)
  w 0x6e1842f0;         (* arm_EXT Q16 Q23 Q24 64 *)
  w 0x4eb08529;         (* arm_ADD_VEC Q9 Q9 Q16 32 128 *)
  w 0x911e83e4;         (* arm_ADD X4 SP (rvalue (word 1952)) *)
  w 0x4ea88550;         (* arm_ADD_VEC Q16 Q10 Q8 32 128 *)
  w 0x4eae8571;         (* arm_ADD_VEC Q17 Q11 Q14 32 128 *)
  w 0x4eaf8592;         (* arm_ADD_VEC Q18 Q12 Q15 32 128 *)
  w 0x4ea985b3;         (* arm_ADD_VEC Q19 Q13 Q9 32 128 *)
  w 0x4ea88614;         (* arm_ADD_VEC Q20 Q16 Q8 32 128 *)
  w 0x4eae8635;         (* arm_ADD_VEC Q21 Q17 Q14 32 128 *)
  w 0x4eaf8656;         (* arm_ADD_VEC Q22 Q18 Q15 32 128 *)
  w 0x4ea98677;         (* arm_ADD_VEC Q23 Q19 Q9 32 128 *)
  w 0xad3cac8a;         (* arm_STP Q10 Q11 X4 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3db48c;         (* arm_STP Q12 Q13 X4 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3eb888;         (* arm_STP Q8 Q14 X4 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3fa48f;         (* arm_STP Q15 Q9 X4 (Immediate_Offset (iword (-- &16))) *)
  w 0xad014490;         (* arm_STP Q16 Q17 X4 (Immediate_Offset (iword (&32))) *)
  w 0xad024c92;         (* arm_STP Q18 Q19 X4 (Immediate_Offset (iword (&64))) *)
  w 0xad03d494;         (* arm_STP Q20 Q21 X4 (Immediate_Offset (iword (&112))) *)
  w 0xad04dc96;         (* arm_STP Q22 Q23 X4 (Immediate_Offset (iword (&144))) *)
  w 0xad4427e8;         (* arm_LDP Q8 Q9 SP (Immediate_Offset (iword (&128))) *)
  w 0xad452fea;         (* arm_LDP Q10 Q11 SP (Immediate_Offset (iword (&160))) *)
  w 0xad4637ec;         (* arm_LDP Q12 Q13 SP (Immediate_Offset (iword (&192))) *)
  w 0xad473fee;         (* arm_LDP Q14 Q15 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ea00910;         (* arm_REV64_VEC Q16 Q8 32 *)
  w 0x4eb08508;         (* arm_ADD_VEC Q8 Q8 Q16 32 128 *)
  w 0x4ea00810;         (* arm_REV64_VEC Q16 Q0 32 *)
  w 0x4eb08400;         (* arm_ADD_VEC Q0 Q0 Q16 32 128 *)
  w 0x4e802900;         (* arm_TRN1 Q0 Q8 Q0 32 128 *)
  w 0x4ea00928;         (* arm_REV64_VEC Q8 Q9 32 *)
  w 0x4ea88528;         (* arm_ADD_VEC Q8 Q9 Q8 32 128 *)
  w 0x4ea00829;         (* arm_REV64_VEC Q9 Q1 32 *)
  w 0x4ea98421;         (* arm_ADD_VEC Q1 Q1 Q9 32 128 *)
  w 0x4e812901;         (* arm_TRN1 Q1 Q8 Q1 32 128 *)
  w 0x4ea00948;         (* arm_REV64_VEC Q8 Q10 32 *)
  w 0x4ea88548;         (* arm_ADD_VEC Q8 Q10 Q8 32 128 *)
  w 0x4ea00849;         (* arm_REV64_VEC Q9 Q2 32 *)
  w 0x4ea98442;         (* arm_ADD_VEC Q2 Q2 Q9 32 128 *)
  w 0x4e822902;         (* arm_TRN1 Q2 Q8 Q2 32 128 *)
  w 0x4ea00968;         (* arm_REV64_VEC Q8 Q11 32 *)
  w 0x4ea88568;         (* arm_ADD_VEC Q8 Q11 Q8 32 128 *)
  w 0x4ea00869;         (* arm_REV64_VEC Q9 Q3 32 *)
  w 0x4ea98463;         (* arm_ADD_VEC Q3 Q3 Q9 32 128 *)
  w 0x4e832903;         (* arm_TRN1 Q3 Q8 Q3 32 128 *)
  w 0x4ea00988;         (* arm_REV64_VEC Q8 Q12 32 *)
  w 0x4ea88588;         (* arm_ADD_VEC Q8 Q12 Q8 32 128 *)
  w 0x4ea00889;         (* arm_REV64_VEC Q9 Q4 32 *)
  w 0x4ea98484;         (* arm_ADD_VEC Q4 Q4 Q9 32 128 *)
  w 0x4e842904;         (* arm_TRN1 Q4 Q8 Q4 32 128 *)
  w 0x4ea009a8;         (* arm_REV64_VEC Q8 Q13 32 *)
  w 0x4ea885a8;         (* arm_ADD_VEC Q8 Q13 Q8 32 128 *)
  w 0x4ea008a9;         (* arm_REV64_VEC Q9 Q5 32 *)
  w 0x4ea984a5;         (* arm_ADD_VEC Q5 Q5 Q9 32 128 *)
  w 0x4e852905;         (* arm_TRN1 Q5 Q8 Q5 32 128 *)
  w 0x4ea009c8;         (* arm_REV64_VEC Q8 Q14 32 *)
  w 0x4ea885c8;         (* arm_ADD_VEC Q8 Q14 Q8 32 128 *)
  w 0x4ea008c9;         (* arm_REV64_VEC Q9 Q6 32 *)
  w 0x4ea984c6;         (* arm_ADD_VEC Q6 Q6 Q9 32 128 *)
  w 0x4e862906;         (* arm_TRN1 Q6 Q8 Q6 32 128 *)
  w 0x4ea009e8;         (* arm_REV64_VEC Q8 Q15 32 *)
  w 0x4ea885e8;         (* arm_ADD_VEC Q8 Q15 Q8 32 128 *)
  w 0x4ea008e9;         (* arm_REV64_VEC Q9 Q7 32 *)
  w 0x4ea984e7;         (* arm_ADD_VEC Q7 Q7 Q9 32 128 *)
  w 0x4e872907;         (* arm_TRN1 Q7 Q8 Q7 32 128 *)
  w 0x6f07e7e8;         (* arm_MOVI Q8 (word 18446744073709551615) *)
  w 0x6f3c0508;         (* arm_USHR_VEC Q8 Q8 4 32 128 *)
  w 0x6f240409;         (* arm_USHR_VEC Q9 Q0 28 32 128 *)
  w 0x6f24042a;         (* arm_USHR_VEC Q10 Q1 28 32 128 *)
  w 0x6f24044b;         (* arm_USHR_VEC Q11 Q2 28 32 128 *)
  w 0x6f24046c;         (* arm_USHR_VEC Q12 Q3 28 32 128 *)
  w 0x6f24048d;         (* arm_USHR_VEC Q13 Q4 28 32 128 *)
  w 0x6f2404ae;         (* arm_USHR_VEC Q14 Q5 28 32 128 *)
  w 0x6f2404cf;         (* arm_USHR_VEC Q15 Q6 28 32 128 *)
  w 0x6f2404f0;         (* arm_USHR_VEC Q16 Q7 28 32 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x6e094208;         (* arm_EXT Q8 Q16 Q9 64 *)
  w 0x4ea88400;         (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  w 0x6e0a4128;         (* arm_EXT Q8 Q9 Q10 64 *)
  w 0x4ea88421;         (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  w 0x6e0b4148;         (* arm_EXT Q8 Q10 Q11 64 *)
  w 0x4ea88442;         (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  w 0x6e0c4168;         (* arm_EXT Q8 Q11 Q12 64 *)
  w 0x4ea88463;         (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  w 0x4eb08588;         (* arm_ADD_VEC Q8 Q12 Q16 32 128 *)
  w 0x6e0d4108;         (* arm_EXT Q8 Q8 Q13 64 *)
  w 0x4ea88484;         (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  w 0x6e0e41a8;         (* arm_EXT Q8 Q13 Q14 64 *)
  w 0x4ea884a5;         (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  w 0x6e0f41c8;         (* arm_EXT Q8 Q14 Q15 64 *)
  w 0x4ea884c6;         (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  w 0x6e1041e8;         (* arm_EXT Q8 Q15 Q16 64 *)
  w 0x4ea884e7;         (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  w 0xad0407e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad050fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad0617e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad071fe6;         (* arm_STP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0x3cd90088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c009;         (* arm_UMULL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8c00a;         (* arm_UMULL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x6ea8c02b;         (* arm_UMULL2_VEC Q11 Q1 Q8 32 *)
  w 0x2ea8804b;         (* arm_UMLAL_VEC Q11 Q2 Q8 32 *)
  w 0x6ea8c04c;         (* arm_UMULL2_VEC Q12 Q2 Q8 32 *)
  w 0x2ea8806c;         (* arm_UMLAL_VEC Q12 Q3 Q8 32 *)
  w 0x3cdd0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c08d;         (* arm_UMULL_VEC Q13 Q4 Q8 32 *)
  w 0x6ea88069;         (* arm_UMLAL2_VEC Q9 Q3 Q8 32 *)
  w 0x6ea8c08e;         (* arm_UMULL2_VEC Q14 Q4 Q8 32 *)
  w 0x2ea880ae;         (* arm_UMLAL_VEC Q14 Q5 Q8 32 *)
  w 0x6ea8c0af;         (* arm_UMULL2_VEC Q15 Q5 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x2ea8804a;         (* arm_UMLAL_VEC Q10 Q2 Q8 32 *)
  w 0x6ea8804b;         (* arm_UMLAL2_VEC Q11 Q2 Q8 32 *)
  w 0x2ea8806b;         (* arm_UMLAL_VEC Q11 Q3 Q8 32 *)
  w 0x2ea88090;         (* arm_UMLAL_VEC Q16 Q4 Q8 32 *)
  w 0x6ea8806c;         (* arm_UMLAL2_VEC Q12 Q3 Q8 32 *)
  w 0x3dc01488;         (* arm_LDR Q8 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea8808d;         (* arm_UMLAL2_VEC Q13 Q4 Q8 32 *)
  w 0x2ea880ad;         (* arm_UMLAL_VEC Q13 Q5 Q8 32 *)
  w 0x6ea880ae;         (* arm_UMLAL2_VEC Q14 Q5 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea880f0;         (* arm_UMLAL2_VEC Q16 Q7 Q8 32 *)
  w 0x3cdf0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x2ea88049;         (* arm_UMLAL_VEC Q9 Q2 Q8 32 *)
  w 0x6ea8804a;         (* arm_UMLAL2_VEC Q10 Q2 Q8 32 *)
  w 0x2ea8806a;         (* arm_UMLAL_VEC Q10 Q3 Q8 32 *)
  w 0x2ea8808f;         (* arm_UMLAL_VEC Q15 Q4 Q8 32 *)
  w 0x6ea8806b;         (* arm_UMLAL2_VEC Q11 Q3 Q8 32 *)
  w 0x6ea88090;         (* arm_UMLAL2_VEC Q16 Q4 Q8 32 *)
  w 0x2ea880b0;         (* arm_UMLAL_VEC Q16 Q5 Q8 32 *)
  w 0x3dc01088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea880ad;         (* arm_UMLAL2_VEC Q13 Q5 Q8 32 *)
  w 0x2ea880cd;         (* arm_UMLAL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea880ce;         (* arm_UMLAL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x3cde0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea88049;         (* arm_UMLAL2_VEC Q9 Q2 Q8 32 *)
  w 0x2ea88069;         (* arm_UMLAL_VEC Q9 Q3 Q8 32 *)
  w 0x2ea8808e;         (* arm_UMLAL_VEC Q14 Q4 Q8 32 *)
  w 0x6ea8806a;         (* arm_UMLAL2_VEC Q10 Q3 Q8 32 *)
  w 0x6ea8808f;         (* arm_UMLAL2_VEC Q15 Q4 Q8 32 *)
  w 0x2ea880af;         (* arm_UMLAL_VEC Q15 Q5 Q8 32 *)
  w 0x6ea880b0;         (* arm_UMLAL2_VEC Q16 Q5 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x3dc00c88;         (* arm_LDR Q8 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x3dc00888;         (* arm_LDR Q8 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x3cda0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8800b;         (* arm_UMLAL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x2ea8804c;         (* arm_UMLAL_VEC Q12 Q2 Q8 32 *)
  w 0x3cdb0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdc0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea48411;         (* arm_ADD_VEC Q17 Q0 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea78474;         (* arm_ADD_VEC Q20 Q3 Q7 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c015;         (* arm_UMULL_VEC Q21 Q0 Q16 32 *)
  w 0x6eb0c016;         (* arm_UMULL2_VEC Q22 Q0 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08018;         (* arm_UMLAL_VEC Q24 Q0 Q16 32 *)
  w 0x6eb080fc;         (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea380f9;         (* arm_UMLAL_VEC Q25 Q7 Q3 32 *)
  w 0x6ea380fa;         (* arm_UMLAL2_VEC Q26 Q7 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea380f9;         (* arm_UMLAL2_VEC Q25 Q7 Q3 32 *)
  w 0x3cda8083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea38016;         (* arm_UMLAL_VEC Q22 Q0 Q3 32 *)
  w 0x6ea38017;         (* arm_UMLAL2_VEC Q23 Q0 Q3 32 *)
  w 0x2ea38037;         (* arm_UMLAL_VEC Q23 Q1 Q3 32 *)
  w 0x6ea38038;         (* arm_UMLAL2_VEC Q24 Q1 Q3 32 *)
  w 0x2ea38058;         (* arm_UMLAL_VEC Q24 Q2 Q3 32 *)
  w 0x3cdb8082;         (* arm_LDR Q2 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea28017;         (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  w 0x6ea28018;         (* arm_UMLAL2_VEC Q24 Q0 Q2 32 *)
  w 0x2ea28038;         (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad002408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad012c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&32))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad020400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad030c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&96))) *)
  w 0xad4407e0;         (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad450fe2;         (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad4617e4;         (* arm_LDP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad471fe6;         (* arm_LDP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ea00800;         (* arm_REV64_VEC Q0 Q0 32 *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0x4ea00842;         (* arm_REV64_VEC Q2 Q2 32 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0x4ea00884;         (* arm_REV64_VEC Q4 Q4 32 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0x4ea008c6;         (* arm_REV64_VEC Q6 Q6 32 *)
  w 0x4ea008e7;         (* arm_REV64_VEC Q7 Q7 32 *)
  w 0x3cd90088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c009;         (* arm_UMULL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8c00a;         (* arm_UMULL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x6ea8c02b;         (* arm_UMULL2_VEC Q11 Q1 Q8 32 *)
  w 0x2ea8804b;         (* arm_UMLAL_VEC Q11 Q2 Q8 32 *)
  w 0x6ea8c04c;         (* arm_UMULL2_VEC Q12 Q2 Q8 32 *)
  w 0x2ea8806c;         (* arm_UMLAL_VEC Q12 Q3 Q8 32 *)
  w 0x3cdd0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c08d;         (* arm_UMULL_VEC Q13 Q4 Q8 32 *)
  w 0x6ea88069;         (* arm_UMLAL2_VEC Q9 Q3 Q8 32 *)
  w 0x6ea8c08e;         (* arm_UMULL2_VEC Q14 Q4 Q8 32 *)
  w 0x2ea880ae;         (* arm_UMLAL_VEC Q14 Q5 Q8 32 *)
  w 0x6ea8c0af;         (* arm_UMULL2_VEC Q15 Q5 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x2ea8804a;         (* arm_UMLAL_VEC Q10 Q2 Q8 32 *)
  w 0x6ea8804b;         (* arm_UMLAL2_VEC Q11 Q2 Q8 32 *)
  w 0x2ea8806b;         (* arm_UMLAL_VEC Q11 Q3 Q8 32 *)
  w 0x2ea88090;         (* arm_UMLAL_VEC Q16 Q4 Q8 32 *)
  w 0x6ea8806c;         (* arm_UMLAL2_VEC Q12 Q3 Q8 32 *)
  w 0x3dc01488;         (* arm_LDR Q8 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea8808d;         (* arm_UMLAL2_VEC Q13 Q4 Q8 32 *)
  w 0x2ea880ad;         (* arm_UMLAL_VEC Q13 Q5 Q8 32 *)
  w 0x6ea880ae;         (* arm_UMLAL2_VEC Q14 Q5 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea880f0;         (* arm_UMLAL2_VEC Q16 Q7 Q8 32 *)
  w 0x3cdf0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x2ea88049;         (* arm_UMLAL_VEC Q9 Q2 Q8 32 *)
  w 0x6ea8804a;         (* arm_UMLAL2_VEC Q10 Q2 Q8 32 *)
  w 0x2ea8806a;         (* arm_UMLAL_VEC Q10 Q3 Q8 32 *)
  w 0x2ea8808f;         (* arm_UMLAL_VEC Q15 Q4 Q8 32 *)
  w 0x6ea8806b;         (* arm_UMLAL2_VEC Q11 Q3 Q8 32 *)
  w 0x6ea88090;         (* arm_UMLAL2_VEC Q16 Q4 Q8 32 *)
  w 0x2ea880b0;         (* arm_UMLAL_VEC Q16 Q5 Q8 32 *)
  w 0x3dc01088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea880ad;         (* arm_UMLAL2_VEC Q13 Q5 Q8 32 *)
  w 0x2ea880cd;         (* arm_UMLAL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea880ce;         (* arm_UMLAL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x3cde0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea88049;         (* arm_UMLAL2_VEC Q9 Q2 Q8 32 *)
  w 0x2ea88069;         (* arm_UMLAL_VEC Q9 Q3 Q8 32 *)
  w 0x2ea8808e;         (* arm_UMLAL_VEC Q14 Q4 Q8 32 *)
  w 0x6ea8806a;         (* arm_UMLAL2_VEC Q10 Q3 Q8 32 *)
  w 0x6ea8808f;         (* arm_UMLAL2_VEC Q15 Q4 Q8 32 *)
  w 0x2ea880af;         (* arm_UMLAL_VEC Q15 Q5 Q8 32 *)
  w 0x6ea880b0;         (* arm_UMLAL2_VEC Q16 Q5 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x3dc00c88;         (* arm_LDR Q8 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x3dc00888;         (* arm_LDR Q8 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x3cda0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8800b;         (* arm_UMLAL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x2ea8804c;         (* arm_UMLAL_VEC Q12 Q2 Q8 32 *)
  w 0x3cdb0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdc0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea48411;         (* arm_ADD_VEC Q17 Q0 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea78474;         (* arm_ADD_VEC Q20 Q3 Q7 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c015;         (* arm_UMULL_VEC Q21 Q0 Q16 32 *)
  w 0x6eb0c016;         (* arm_UMULL2_VEC Q22 Q0 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08018;         (* arm_UMLAL_VEC Q24 Q0 Q16 32 *)
  w 0x6eb080fc;         (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea380f9;         (* arm_UMLAL_VEC Q25 Q7 Q3 32 *)
  w 0x6ea380fa;         (* arm_UMLAL2_VEC Q26 Q7 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea380f9;         (* arm_UMLAL2_VEC Q25 Q7 Q3 32 *)
  w 0x3cda8083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea38016;         (* arm_UMLAL_VEC Q22 Q0 Q3 32 *)
  w 0x6ea38017;         (* arm_UMLAL2_VEC Q23 Q0 Q3 32 *)
  w 0x2ea38037;         (* arm_UMLAL_VEC Q23 Q1 Q3 32 *)
  w 0x6ea38038;         (* arm_UMLAL2_VEC Q24 Q1 Q3 32 *)
  w 0x2ea38058;         (* arm_UMLAL_VEC Q24 Q2 Q3 32 *)
  w 0x3cdb8082;         (* arm_LDR Q2 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea28017;         (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  w 0x6ea28018;         (* arm_UMLAL2_VEC Q24 Q0 Q2 32 *)
  w 0x2ea28038;         (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad042408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad052c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&160))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad060400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&192))) *)
  w 0xad070c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&224))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xad480400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&256))) *)
  w 0xad490c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&288))) *)
  w 0xad4a1404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&320))) *)
  w 0xad4b1c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&352))) *)
  w 0x4ea48408;         (* arm_ADD_VEC Q8 Q0 Q4 32 128 *)
  w 0x4ea58429;         (* arm_ADD_VEC Q9 Q1 Q5 32 128 *)
  w 0x4ea6844a;         (* arm_ADD_VEC Q10 Q2 Q6 32 128 *)
  w 0x4ea7846b;         (* arm_ADD_VEC Q11 Q3 Q7 32 128 *)
  w 0x4e84380c;         (* arm_ZIP1 Q12 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x911483e4;         (* arm_ADD X4 SP (rvalue (word 1312)) *)
  w 0x4ea58587;         (* arm_ADD_VEC Q7 Q12 Q5 32 128 *)
  w 0x4ea2840d;         (* arm_ADD_VEC Q13 Q0 Q2 32 128 *)
  w 0x4ea6848e;         (* arm_ADD_VEC Q14 Q4 Q6 32 128 *)
  w 0x4ea3842f;         (* arm_ADD_VEC Q15 Q1 Q3 32 128 *)
  w 0x4ea584f0;         (* arm_ADD_VEC Q16 Q7 Q5 32 128 *)
  w 0x4ea285b1;         (* arm_ADD_VEC Q17 Q13 Q2 32 128 *)
  w 0x4ea685d2;         (* arm_ADD_VEC Q18 Q14 Q6 32 128 *)
  w 0x4ea385f3;         (* arm_ADD_VEC Q19 Q15 Q3 32 128 *)
  w 0xad3c808c;         (* arm_STP Q12 Q0 X4 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3d8484;         (* arm_STP Q4 Q1 X4 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3e8885;         (* arm_STP Q5 Q2 X4 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3f8c86;         (* arm_STP Q6 Q3 X4 (Immediate_Offset (iword (-- &16))) *)
  w 0xad013487;         (* arm_STP Q7 Q13 X4 (Immediate_Offset (iword (&32))) *)
  w 0xad023c8e;         (* arm_STP Q14 Q15 X4 (Immediate_Offset (iword (&64))) *)
  w 0xad03c490;         (* arm_STP Q16 Q17 X4 (Immediate_Offset (iword (&112))) *)
  w 0xad04cc92;         (* arm_STP Q18 Q19 X4 (Immediate_Offset (iword (&144))) *)
  w 0xad4c0400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&384))) *)
  w 0xad4d0c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&416))) *)
  w 0x4e883804;         (* arm_ZIP1 Q4 Q0 Q8 32 128 *)
  w 0x4e887800;         (* arm_ZIP2 Q0 Q0 Q8 32 128 *)
  w 0x4e893825;         (* arm_ZIP1 Q5 Q1 Q9 32 128 *)
  w 0x4e897821;         (* arm_ZIP2 Q1 Q1 Q9 32 128 *)
  w 0x4e8a3846;         (* arm_ZIP1 Q6 Q2 Q10 32 128 *)
  w 0x4e8a7842;         (* arm_ZIP2 Q2 Q2 Q10 32 128 *)
  w 0x4e8b3867;         (* arm_ZIP1 Q7 Q3 Q11 32 128 *)
  w 0x4e8b7863;         (* arm_ZIP2 Q3 Q3 Q11 32 128 *)
  w 0x6f07e7e8;         (* arm_MOVI Q8 (word 18446744073709551615) *)
  w 0x6f3c0508;         (* arm_USHR_VEC Q8 Q8 4 32 128 *)
  w 0x6f240489;         (* arm_USHR_VEC Q9 Q4 28 32 128 *)
  w 0x6f24040a;         (* arm_USHR_VEC Q10 Q0 28 32 128 *)
  w 0x6f2404ab;         (* arm_USHR_VEC Q11 Q5 28 32 128 *)
  w 0x6f24042c;         (* arm_USHR_VEC Q12 Q1 28 32 128 *)
  w 0x6f2404cd;         (* arm_USHR_VEC Q13 Q6 28 32 128 *)
  w 0x6f24044e;         (* arm_USHR_VEC Q14 Q2 28 32 128 *)
  w 0x6f2404ef;         (* arm_USHR_VEC Q15 Q7 28 32 128 *)
  w 0x6f240470;         (* arm_USHR_VEC Q16 Q3 28 32 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x6e094208;         (* arm_EXT Q8 Q16 Q9 64 *)
  w 0x4ea88484;         (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  w 0x6e0a4128;         (* arm_EXT Q8 Q9 Q10 64 *)
  w 0x4ea88400;         (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  w 0x6e0b4148;         (* arm_EXT Q8 Q10 Q11 64 *)
  w 0x4ea884a5;         (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  w 0x6e0c4168;         (* arm_EXT Q8 Q11 Q12 64 *)
  w 0x4ea88421;         (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  w 0x4eb08588;         (* arm_ADD_VEC Q8 Q12 Q16 32 128 *)
  w 0x6e0d4108;         (* arm_EXT Q8 Q8 Q13 64 *)
  w 0x4ea884c6;         (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  w 0x6e0e41a8;         (* arm_EXT Q8 Q13 Q14 64 *)
  w 0x4ea88442;         (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  w 0x6e0f41c8;         (* arm_EXT Q8 Q14 Q15 64 *)
  w 0x4ea884e7;         (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  w 0x6e1041e8;         (* arm_EXT Q8 Q15 Q16 64 *)
  w 0x4ea88463;         (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  w 0x911983e5;         (* arm_ADD X5 SP (rvalue (word 1632)) *)
  w 0x4ea68488;         (* arm_ADD_VEC Q8 Q4 Q6 32 128 *)
  w 0x4ea28409;         (* arm_ADD_VEC Q9 Q0 Q2 32 128 *)
  w 0x4ea784aa;         (* arm_ADD_VEC Q10 Q5 Q7 32 128 *)
  w 0x4ea3842b;         (* arm_ADD_VEC Q11 Q1 Q3 32 128 *)
  w 0x4ea6850c;         (* arm_ADD_VEC Q12 Q8 Q6 32 128 *)
  w 0x4ea2852d;         (* arm_ADD_VEC Q13 Q9 Q2 32 128 *)
  w 0x4ea7854e;         (* arm_ADD_VEC Q14 Q10 Q7 32 128 *)
  w 0x4ea3856f;         (* arm_ADD_VEC Q15 Q11 Q3 32 128 *)
  w 0xad3c80a4;         (* arm_STP Q4 Q0 X5 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3d84a5;         (* arm_STP Q5 Q1 X5 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3e88a6;         (* arm_STP Q6 Q2 X5 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3f8ca7;         (* arm_STP Q7 Q3 X5 (Immediate_Offset (iword (-- &16))) *)
  w 0xad0124a8;         (* arm_STP Q8 Q9 X5 (Immediate_Offset (iword (&32))) *)
  w 0xad022caa;         (* arm_STP Q10 Q11 X5 (Immediate_Offset (iword (&64))) *)
  w 0xad03b4ac;         (* arm_STP Q12 Q13 X5 (Immediate_Offset (iword (&112))) *)
  w 0xad04bcae;         (* arm_STP Q14 Q15 X5 (Immediate_Offset (iword (&144))) *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x3cd90087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c109;         (* arm_UMULL_VEC Q9 Q8 Q7 32 *)
  w 0x6ea7c10a;         (* arm_UMULL2_VEC Q10 Q8 Q7 32 *)
  w 0x2ea7800a;         (* arm_UMLAL_VEC Q10 Q0 Q7 32 *)
  w 0x6ea7c00b;         (* arm_UMULL2_VEC Q11 Q0 Q7 32 *)
  w 0x2ea7808b;         (* arm_UMLAL_VEC Q11 Q4 Q7 32 *)
  w 0x6ea7c08c;         (* arm_UMULL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea7802c;         (* arm_UMLAL_VEC Q12 Q1 Q7 32 *)
  w 0x3cdd0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c0ad;         (* arm_UMULL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c0ae;         (* arm_UMULL2_VEC Q14 Q5 Q7 32 *)
  w 0x2ea7804e;         (* arm_UMLAL_VEC Q14 Q2 Q7 32 *)
  w 0x6ea7c04f;         (* arm_UMULL2_VEC Q15 Q2 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78070;         (* arm_UMLAL_VEC Q16 Q3 Q7 32 *)
  w 0x3dc00087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea78109;         (* arm_UMLAL2_VEC Q9 Q8 Q7 32 *)
  w 0x2ea78009;         (* arm_UMLAL_VEC Q9 Q0 Q7 32 *)
  w 0x6ea7800a;         (* arm_UMLAL2_VEC Q10 Q0 Q7 32 *)
  w 0x2ea7808a;         (* arm_UMLAL_VEC Q10 Q4 Q7 32 *)
  w 0x6ea7808b;         (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x6ea7802c;         (* arm_UMLAL2_VEC Q12 Q1 Q7 32 *)
  w 0x3dc01487;         (* arm_LDR Q7 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea7804d;         (* arm_UMLAL_VEC Q13 Q2 Q7 32 *)
  w 0x6ea7804e;         (* arm_UMLAL2_VEC Q14 Q2 Q7 32 *)
  w 0x2ea780ce;         (* arm_UMLAL_VEC Q14 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7806f;         (* arm_UMLAL_VEC Q15 Q3 Q7 32 *)
  w 0x6ea78070;         (* arm_UMLAL2_VEC Q16 Q3 Q7 32 *)
  w 0x3cdf0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78009;         (* arm_UMLAL2_VEC Q9 Q0 Q7 32 *)
  w 0x2ea78089;         (* arm_UMLAL_VEC Q9 Q4 Q7 32 *)
  w 0x6ea7808a;         (* arm_UMLAL2_VEC Q10 Q4 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea78050;         (* arm_UMLAL_VEC Q16 Q2 Q7 32 *)
  w 0x3dc01087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780ce;         (* arm_UMLAL2_VEC Q14 Q6 Q7 32 *)
  w 0x2ea7806e;         (* arm_UMLAL_VEC Q14 Q3 Q7 32 *)
  w 0x6ea7806f;         (* arm_UMLAL2_VEC Q15 Q3 Q7 32 *)
  w 0x3cde0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78089;         (* arm_UMLAL2_VEC Q9 Q4 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x2ea780ae;         (* arm_UMLAL_VEC Q14 Q5 Q7 32 *)
  w 0x6ea7802a;         (* arm_UMLAL2_VEC Q10 Q1 Q7 32 *)
  w 0x6ea780af;         (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea7804f;         (* arm_UMLAL_VEC Q15 Q2 Q7 32 *)
  w 0x6ea78050;         (* arm_UMLAL2_VEC Q16 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00c87;         (* arm_LDR Q7 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7806d;         (* arm_UMLAL_VEC Q13 Q3 Q7 32 *)
  w 0x6ea7806e;         (* arm_UMLAL2_VEC Q14 Q3 Q7 32 *)
  w 0x3dc00887;         (* arm_LDR Q7 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea7806d;         (* arm_UMLAL2_VEC Q13 Q3 Q7 32 *)
  w 0x3cda0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea7810a;         (* arm_UMLAL_VEC Q10 Q8 Q7 32 *)
  w 0x6ea7810b;         (* arm_UMLAL2_VEC Q11 Q8 Q7 32 *)
  w 0x2ea7800b;         (* arm_UMLAL_VEC Q11 Q0 Q7 32 *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x2ea7808c;         (* arm_UMLAL_VEC Q12 Q4 Q7 32 *)
  w 0x3cdb0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea7810b;         (* arm_UMLAL_VEC Q11 Q8 Q7 32 *)
  w 0x6ea7810c;         (* arm_UMLAL2_VEC Q12 Q8 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x3cdc0087;         (* arm_LDR Q7 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea7810c;         (* arm_UMLAL_VEC Q12 Q8 Q7 32 *)
  w 0x4ee985a7;         (* arm_ADD_VEC Q7 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea58511;         (* arm_ADD_VEC Q17 Q8 Q5 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea68493;         (* arm_ADD_VEC Q19 Q4 Q6 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c115;         (* arm_UMULL_VEC Q21 Q8 Q16 32 *)
  w 0x6eb0c116;         (* arm_UMULL2_VEC Q22 Q8 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb08097;         (* arm_UMLAL_VEC Q23 Q4 Q16 32 *)
  w 0x6eb0c098;         (* arm_UMULL2_VEC Q24 Q4 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0b9;         (* arm_UMULL_VEC Q25 Q5 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0ba;         (* arm_UMULL2_VEC Q26 Q5 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08115;         (* arm_UMLAL2_VEC Q21 Q8 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb08097;         (* arm_UMLAL2_VEC Q23 Q4 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08118;         (* arm_UMLAL_VEC Q24 Q8 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08096;         (* arm_UMLAL_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08095;         (* arm_UMLAL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08096;         (* arm_UMLAL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080bb;         (* arm_UMLAL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea180d9;         (* arm_UMLAL2_VEC Q25 Q6 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc28081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18116;         (* arm_UMLAL_VEC Q22 Q8 Q1 32 *)
  w 0x6ea18117;         (* arm_UMLAL2_VEC Q23 Q8 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea18098;         (* arm_UMLAL_VEC Q24 Q4 Q1 32 *)
  w 0x3cdb8081;         (* arm_LDR Q1 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18118;         (* arm_UMLAL2_VEC Q24 Q8 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c248;         (* arm_UMULL2_VEC Q8 Q18 Q4 32 *)
  w 0x2ea48268;         (* arm_UMLAL_VEC Q8 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48268;         (* arm_UMLAL2_VEC Q8 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48288;         (* arm_UMLAL_VEC Q8 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48288;         (* arm_UMLAL2_VEC Q8 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48228;         (* arm_UMLAL2_VEC Q8 Q17 Q4 32 *)
  w 0x2ea48248;         (* arm_UMLAL_VEC Q8 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48228;         (* arm_UMLAL_VEC Q8 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef78506;         (* arm_SUB_VEC Q6 Q8 Q23 64 128 *)
  w 0x6ef88608;         (* arm_SUB_VEC Q8 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641588;         (* arm_USRA_VEC Q8 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f641509;         (* arm_USRA_VEC Q9 Q8 28 64 128 *)
  w 0x6f641507;         (* arm_USRA_VEC Q7 Q8 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e881987;         (* arm_UZP1 Q7 Q12 Q8 32 *)
  w 0xad0007e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  w 0xad010fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  w 0xad0217e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&64))) *)
  w 0xad031fe6;         (* arm_STP Q6 Q7 SP (Immediate_Offset (iword (&96))) *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0xad462408;         (* arm_LDP Q8 Q9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xad472c0a;         (* arm_LDP Q10 Q11 X0 (Immediate_Offset (iword (&224))) *)
  w 0x4ea48400;         (* arm_ADD_VEC Q0 Q0 Q4 32 128 *)
  w 0x4ea58421;         (* arm_ADD_VEC Q1 Q1 Q5 32 128 *)
  w 0x4ea68442;         (* arm_ADD_VEC Q2 Q2 Q6 32 128 *)
  w 0x4ea78463;         (* arm_ADD_VEC Q3 Q3 Q7 32 128 *)
  w 0x4e803904;         (* arm_ZIP1 Q4 Q8 Q0 32 128 *)
  w 0x4e807900;         (* arm_ZIP2 Q0 Q8 Q0 32 128 *)
  w 0x4e813925;         (* arm_ZIP1 Q5 Q9 Q1 32 128 *)
  w 0x4e817921;         (* arm_ZIP2 Q1 Q9 Q1 32 128 *)
  w 0x4e823946;         (* arm_ZIP1 Q6 Q10 Q2 32 128 *)
  w 0x4e827942;         (* arm_ZIP2 Q2 Q10 Q2 32 128 *)
  w 0x4e833967;         (* arm_ZIP1 Q7 Q11 Q3 32 128 *)
  w 0x4e837963;         (* arm_ZIP2 Q3 Q11 Q3 32 128 *)
  w 0x3cd900a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c089;         (* arm_UMULL_VEC Q9 Q4 Q8 32 *)
  w 0x6ea8c08a;         (* arm_UMULL2_VEC Q10 Q4 Q8 32 *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8c00b;         (* arm_UMULL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea880ab;         (* arm_UMLAL_VEC Q11 Q5 Q8 32 *)
  w 0x6ea8c0ac;         (* arm_UMULL2_VEC Q12 Q5 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdd00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c0cd;         (* arm_UMULL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8c0ce;         (* arm_UMULL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea8804e;         (* arm_UMLAL_VEC Q14 Q2 Q8 32 *)
  w 0x6ea8c04f;         (* arm_UMULL2_VEC Q15 Q2 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea8c0f0;         (* arm_UMULL2_VEC Q16 Q7 Q8 32 *)
  w 0x2ea88070;         (* arm_UMLAL_VEC Q16 Q3 Q8 32 *)
  w 0x3dc000a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 0)) *)
  w 0x6ea88089;         (* arm_UMLAL2_VEC Q9 Q4 Q8 32 *)
  w 0x2ea88009;         (* arm_UMLAL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8800a;         (* arm_UMLAL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea880aa;         (* arm_UMLAL_VEC Q10 Q5 Q8 32 *)
  w 0x6ea880ab;         (* arm_UMLAL2_VEC Q11 Q5 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x3dc014a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 80)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea8804d;         (* arm_UMLAL_VEC Q13 Q2 Q8 32 *)
  w 0x6ea8804e;         (* arm_UMLAL2_VEC Q14 Q2 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x2ea8806f;         (* arm_UMLAL_VEC Q15 Q3 Q8 32 *)
  w 0x6ea88070;         (* arm_UMLAL2_VEC Q16 Q3 Q8 32 *)
  w 0x3cdf00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea880a9;         (* arm_UMLAL_VEC Q9 Q5 Q8 32 *)
  w 0x6ea880aa;         (* arm_UMLAL2_VEC Q10 Q5 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8802b;         (* arm_UMLAL2_VEC Q11 Q1 Q8 32 *)
  w 0x6ea880d0;         (* arm_UMLAL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea88050;         (* arm_UMLAL_VEC Q16 Q2 Q8 32 *)
  w 0x3dc010a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 64)) *)
  w 0x6ea8804d;         (* arm_UMLAL2_VEC Q13 Q2 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x2ea8806e;         (* arm_UMLAL_VEC Q14 Q3 Q8 32 *)
  w 0x6ea8806f;         (* arm_UMLAL2_VEC Q15 Q3 Q8 32 *)
  w 0x3cde00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea880a9;         (* arm_UMLAL2_VEC Q9 Q5 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea8804f;         (* arm_UMLAL_VEC Q15 Q2 Q8 32 *)
  w 0x6ea88050;         (* arm_UMLAL2_VEC Q16 Q2 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00ca8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 48)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x2ea8806d;         (* arm_UMLAL_VEC Q13 Q3 Q8 32 *)
  w 0x6ea8806e;         (* arm_UMLAL2_VEC Q14 Q3 Q8 32 *)
  w 0x3dc008a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 32)) *)
  w 0x6ea8806d;         (* arm_UMLAL2_VEC Q13 Q3 Q8 32 *)
  w 0x3cda00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8808a;         (* arm_UMLAL_VEC Q10 Q4 Q8 32 *)
  w 0x6ea8808b;         (* arm_UMLAL2_VEC Q11 Q4 Q8 32 *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea880ac;         (* arm_UMLAL_VEC Q12 Q5 Q8 32 *)
  w 0x3cdb00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8808b;         (* arm_UMLAL_VEC Q11 Q4 Q8 32 *)
  w 0x6ea8808c;         (* arm_UMLAL2_VEC Q12 Q4 Q8 32 *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x3cdc00a8;         (* arm_LDR Q8 X5 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8808c;         (* arm_UMLAL_VEC Q12 Q4 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc008b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 32)) *)
  w 0x4ea68491;         (* arm_ADD_VEC Q17 Q4 Q6 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea784b3;         (* arm_ADD_VEC Q19 Q5 Q7 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc028b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc024b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc020b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01cb0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00cb0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc010b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc014b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd980b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c095;         (* arm_UMULL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb0c096;         (* arm_UMULL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb080b7;         (* arm_UMLAL_VEC Q23 Q5 Q16 32 *)
  w 0x6eb0c0b8;         (* arm_UMULL2_VEC Q24 Q5 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0d9;         (* arm_UMULL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0da;         (* arm_UMULL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x6eb0c0fc;         (* arm_UMULL2_VEC Q28 Q7 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd880b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb080b7;         (* arm_UMLAL2_VEC Q23 Q5 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080d9;         (* arm_UMLAL2_VEC Q25 Q6 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x2eb08098;         (* arm_UMLAL_VEC Q24 Q4 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc080b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb080b6;         (* arm_UMLAL_VEC Q22 Q5 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc580b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb080b5;         (* arm_UMLAL_VEC Q21 Q5 Q16 32 *)
  w 0x6eb080b6;         (* arm_UMLAL2_VEC Q22 Q5 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080dc;         (* arm_UMLAL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc480b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080f9;         (* arm_UMLAL_VEC Q25 Q7 Q16 32 *)
  w 0x6eb080fa;         (* arm_UMLAL2_VEC Q26 Q7 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde80b0;         (* arm_LDR Q16 X5 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb080b5;         (* arm_UMLAL2_VEC Q21 Q5 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cc380a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 56)) *)
  w 0x6ea180f9;         (* arm_UMLAL2_VEC Q25 Q7 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc280a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda80a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18096;         (* arm_UMLAL_VEC Q22 Q4 Q1 32 *)
  w 0x6ea18097;         (* arm_UMLAL2_VEC Q23 Q4 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea180b8;         (* arm_UMLAL_VEC Q24 Q5 Q1 32 *)
  w 0x3cdb80a1;         (* arm_LDR Q1 X5 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18097;         (* arm_UMLAL_VEC Q23 Q4 Q1 32 *)
  w 0x6ea18098;         (* arm_UMLAL2_VEC Q24 Q4 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc280a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc180a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca80a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc980a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc880a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc780a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc380a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc480a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc580a4;         (* arm_LDR Q4 X5 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0xad4027e8;         (* arm_LDP Q8 Q9 SP (Immediate_Offset (iword (&0))) *)
  w 0xad412fea;         (* arm_LDP Q10 Q11 SP (Immediate_Offset (iword (&32))) *)
  w 0xad4237ec;         (* arm_LDP Q12 Q13 SP (Immediate_Offset (iword (&64))) *)
  w 0xad433fee;         (* arm_LDP Q14 Q15 SP (Immediate_Offset (iword (&96))) *)
  w 0xad444410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad454c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&160))) *)
  w 0x6f07e7f4;         (* arm_MOVI Q20 (word 18446744073709551615) *)
  w 0x6f3c0695;         (* arm_USHR_VEC Q21 Q20 4 32 128 *)
  w 0x4f2156b5;         (* arm_SHL_VEC Q21 Q21 1 32 128 *)
  w 0x6f3b0694;         (* arm_USHR_VEC Q20 Q20 5 32 128 *)
  w 0x4f225694;         (* arm_SHL_VEC Q20 Q20 2 32 128 *)
  w 0x4ed53a94;         (* arm_ZIP1 Q20 Q20 Q21 64 128 *)
  w 0x4f2156b6;         (* arm_SHL_VEC Q22 Q21 1 32 128 *)
  w 0x4f215697;         (* arm_SHL_VEC Q23 Q20 1 32 128 *)
  w 0x4e903a18;         (* arm_ZIP1 Q24 Q16 Q16 32 128 *)
  w 0x4e886b19;         (* arm_TRN2 Q25 Q24 Q8 32 128 *)
  w 0x4e88281a;         (* arm_TRN1 Q26 Q0 Q8 32 128 *)
  w 0x4eb58739;         (* arm_ADD_VEC Q25 Q25 Q21 32 128 *)
  w 0x6eba8739;         (* arm_SUB_VEC Q25 Q25 Q26 32 128 *)
  w 0x4ea0091a;         (* arm_REV64_VEC Q26 Q8 32 *)
  w 0x4eba8508;         (* arm_ADD_VEC Q8 Q8 Q26 32 128 *)
  w 0x6ea886c8;         (* arm_SUB_VEC Q8 Q22 Q8 32 128 *)
  w 0x4e802908;         (* arm_TRN1 Q8 Q8 Q0 32 128 *)
  w 0x4e986800;         (* arm_TRN2 Q0 Q0 Q24 32 128 *)
  w 0x4ea88400;         (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  w 0x4e907a08;         (* arm_ZIP2 Q8 Q16 Q16 32 128 *)
  w 0x4e896910;         (* arm_TRN2 Q16 Q8 Q9 32 128 *)
  w 0x4e892838;         (* arm_TRN1 Q24 Q1 Q9 32 128 *)
  w 0x4eb58610;         (* arm_ADD_VEC Q16 Q16 Q21 32 128 *)
  w 0x6eb88610;         (* arm_SUB_VEC Q16 Q16 Q24 32 128 *)
  w 0x4ea00938;         (* arm_REV64_VEC Q24 Q9 32 *)
  w 0x4eb88529;         (* arm_ADD_VEC Q9 Q9 Q24 32 128 *)
  w 0x6ea986c9;         (* arm_SUB_VEC Q9 Q22 Q9 32 128 *)
  w 0x4e812929;         (* arm_TRN1 Q9 Q9 Q1 32 128 *)
  w 0x4e886821;         (* arm_TRN2 Q1 Q1 Q8 32 128 *)
  w 0x4ea98421;         (* arm_ADD_VEC Q1 Q1 Q9 32 128 *)
  w 0x4e913a28;         (* arm_ZIP1 Q8 Q17 Q17 32 128 *)
  w 0x4e8a6909;         (* arm_TRN2 Q9 Q8 Q10 32 128 *)
  w 0x4e8a2858;         (* arm_TRN1 Q24 Q2 Q10 32 128 *)
  w 0x4eb58529;         (* arm_ADD_VEC Q9 Q9 Q21 32 128 *)
  w 0x6eb88529;         (* arm_SUB_VEC Q9 Q9 Q24 32 128 *)
  w 0x4ea00958;         (* arm_REV64_VEC Q24 Q10 32 *)
  w 0x4eb8854a;         (* arm_ADD_VEC Q10 Q10 Q24 32 128 *)
  w 0x6eaa86ca;         (* arm_SUB_VEC Q10 Q22 Q10 32 128 *)
  w 0x4e82294a;         (* arm_TRN1 Q10 Q10 Q2 32 128 *)
  w 0x4e886842;         (* arm_TRN2 Q2 Q2 Q8 32 128 *)
  w 0x4eaa8442;         (* arm_ADD_VEC Q2 Q2 Q10 32 128 *)
  w 0x4e917a28;         (* arm_ZIP2 Q8 Q17 Q17 32 128 *)
  w 0x4e8b690a;         (* arm_TRN2 Q10 Q8 Q11 32 128 *)
  w 0x4e8b2871;         (* arm_TRN1 Q17 Q3 Q11 32 128 *)
  w 0x4eb5854a;         (* arm_ADD_VEC Q10 Q10 Q21 32 128 *)
  w 0x6eb1854a;         (* arm_SUB_VEC Q10 Q10 Q17 32 128 *)
  w 0x4ea00971;         (* arm_REV64_VEC Q17 Q11 32 *)
  w 0x4eb1856b;         (* arm_ADD_VEC Q11 Q11 Q17 32 128 *)
  w 0x6eab86cb;         (* arm_SUB_VEC Q11 Q22 Q11 32 128 *)
  w 0x4e83296b;         (* arm_TRN1 Q11 Q11 Q3 32 128 *)
  w 0x4e886863;         (* arm_TRN2 Q3 Q3 Q8 32 128 *)
  w 0x4eab8463;         (* arm_ADD_VEC Q3 Q3 Q11 32 128 *)
  w 0x4e923a48;         (* arm_ZIP1 Q8 Q18 Q18 32 128 *)
  w 0x4e8c690b;         (* arm_TRN2 Q11 Q8 Q12 32 128 *)
  w 0x4e8c2891;         (* arm_TRN1 Q17 Q4 Q12 32 128 *)
  w 0x4eb4856b;         (* arm_ADD_VEC Q11 Q11 Q20 32 128 *)
  w 0x6eb1856b;         (* arm_SUB_VEC Q11 Q11 Q17 32 128 *)
  w 0x4ea00991;         (* arm_REV64_VEC Q17 Q12 32 *)
  w 0x4eb1858c;         (* arm_ADD_VEC Q12 Q12 Q17 32 128 *)
  w 0x6eac86ec;         (* arm_SUB_VEC Q12 Q23 Q12 32 128 *)
  w 0x4e84298c;         (* arm_TRN1 Q12 Q12 Q4 32 128 *)
  w 0x4e886884;         (* arm_TRN2 Q4 Q4 Q8 32 128 *)
  w 0x4eac8484;         (* arm_ADD_VEC Q4 Q4 Q12 32 128 *)
  w 0x4e927a48;         (* arm_ZIP2 Q8 Q18 Q18 32 128 *)
  w 0x4e8d690c;         (* arm_TRN2 Q12 Q8 Q13 32 128 *)
  w 0x4e8d28b1;         (* arm_TRN1 Q17 Q5 Q13 32 128 *)
  w 0x4eb5858c;         (* arm_ADD_VEC Q12 Q12 Q21 32 128 *)
  w 0x6eb1858c;         (* arm_SUB_VEC Q12 Q12 Q17 32 128 *)
  w 0x4ea009b1;         (* arm_REV64_VEC Q17 Q13 32 *)
  w 0x4eb185ad;         (* arm_ADD_VEC Q13 Q13 Q17 32 128 *)
  w 0x6ead86cd;         (* arm_SUB_VEC Q13 Q22 Q13 32 128 *)
  w 0x4e8529ad;         (* arm_TRN1 Q13 Q13 Q5 32 128 *)
  w 0x4e8868a5;         (* arm_TRN2 Q5 Q5 Q8 32 128 *)
  w 0x4ead84a5;         (* arm_ADD_VEC Q5 Q5 Q13 32 128 *)
  w 0x4e933a68;         (* arm_ZIP1 Q8 Q19 Q19 32 128 *)
  w 0x4e8e690d;         (* arm_TRN2 Q13 Q8 Q14 32 128 *)
  w 0x4e8e28d1;         (* arm_TRN1 Q17 Q6 Q14 32 128 *)
  w 0x4eb585ad;         (* arm_ADD_VEC Q13 Q13 Q21 32 128 *)
  w 0x6eb185ad;         (* arm_SUB_VEC Q13 Q13 Q17 32 128 *)
  w 0x4ea009d1;         (* arm_REV64_VEC Q17 Q14 32 *)
  w 0x4eb185ce;         (* arm_ADD_VEC Q14 Q14 Q17 32 128 *)
  w 0x6eae86ce;         (* arm_SUB_VEC Q14 Q22 Q14 32 128 *)
  w 0x4e8629ce;         (* arm_TRN1 Q14 Q14 Q6 32 128 *)
  w 0x4e8868c6;         (* arm_TRN2 Q6 Q6 Q8 32 128 *)
  w 0x4eae84c6;         (* arm_ADD_VEC Q6 Q6 Q14 32 128 *)
  w 0x4e937a68;         (* arm_ZIP2 Q8 Q19 Q19 32 128 *)
  w 0x4e8f690e;         (* arm_TRN2 Q14 Q8 Q15 32 128 *)
  w 0x4e8f28f1;         (* arm_TRN1 Q17 Q7 Q15 32 128 *)
  w 0x4eb585ce;         (* arm_ADD_VEC Q14 Q14 Q21 32 128 *)
  w 0x6eb185ce;         (* arm_SUB_VEC Q14 Q14 Q17 32 128 *)
  w 0x4ea009f1;         (* arm_REV64_VEC Q17 Q15 32 *)
  w 0x4eb185ef;         (* arm_ADD_VEC Q15 Q15 Q17 32 128 *)
  w 0x6eaf86cf;         (* arm_SUB_VEC Q15 Q22 Q15 32 128 *)
  w 0x4e8729ef;         (* arm_TRN1 Q15 Q15 Q7 32 128 *)
  w 0x4e8868e7;         (* arm_TRN2 Q7 Q7 Q8 32 128 *)
  w 0x4eaf84e7;         (* arm_ADD_VEC Q7 Q7 Q15 32 128 *)
  w 0x911e83e4;         (* arm_ADD X4 SP (rvalue (word 1952)) *)
  w 0x4eab8728;         (* arm_ADD_VEC Q8 Q25 Q11 32 128 *)
  w 0x4eac860f;         (* arm_ADD_VEC Q15 Q16 Q12 32 128 *)
  w 0x4ead8531;         (* arm_ADD_VEC Q17 Q9 Q13 32 128 *)
  w 0x4eae8552;         (* arm_ADD_VEC Q18 Q10 Q14 32 128 *)
  w 0x4eab8513;         (* arm_ADD_VEC Q19 Q8 Q11 32 128 *)
  w 0x4eac85f4;         (* arm_ADD_VEC Q20 Q15 Q12 32 128 *)
  w 0x4ead8635;         (* arm_ADD_VEC Q21 Q17 Q13 32 128 *)
  w 0x4eae8656;         (* arm_ADD_VEC Q22 Q18 Q14 32 128 *)
  w 0xad3cc099;         (* arm_STP Q25 Q16 X4 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3da889;         (* arm_STP Q9 Q10 X4 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3eb08b;         (* arm_STP Q11 Q12 X4 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3fb88d;         (* arm_STP Q13 Q14 X4 (Immediate_Offset (iword (-- &16))) *)
  w 0xad013c88;         (* arm_STP Q8 Q15 X4 (Immediate_Offset (iword (&32))) *)
  w 0xad024891;         (* arm_STP Q17 Q18 X4 (Immediate_Offset (iword (&64))) *)
  w 0xad03d093;         (* arm_STP Q19 Q20 X4 (Immediate_Offset (iword (&112))) *)
  w 0xad04d895;         (* arm_STP Q21 Q22 X4 (Immediate_Offset (iword (&144))) *)
  w 0x6f07e7e8;         (* arm_MOVI Q8 (word 18446744073709551615) *)
  w 0x6f3c0508;         (* arm_USHR_VEC Q8 Q8 4 32 128 *)
  w 0x6f240409;         (* arm_USHR_VEC Q9 Q0 28 32 128 *)
  w 0x6f24042a;         (* arm_USHR_VEC Q10 Q1 28 32 128 *)
  w 0x6f24044b;         (* arm_USHR_VEC Q11 Q2 28 32 128 *)
  w 0x6f24046c;         (* arm_USHR_VEC Q12 Q3 28 32 128 *)
  w 0x6f24048d;         (* arm_USHR_VEC Q13 Q4 28 32 128 *)
  w 0x6f2404ae;         (* arm_USHR_VEC Q14 Q5 28 32 128 *)
  w 0x6f2404cf;         (* arm_USHR_VEC Q15 Q6 28 32 128 *)
  w 0x6f2404f0;         (* arm_USHR_VEC Q16 Q7 28 32 128 *)
  w 0x4e281c00;         (* arm_AND_VEC Q0 Q0 Q8 128 *)
  w 0x4e281c21;         (* arm_AND_VEC Q1 Q1 Q8 128 *)
  w 0x4e281c42;         (* arm_AND_VEC Q2 Q2 Q8 128 *)
  w 0x4e281c63;         (* arm_AND_VEC Q3 Q3 Q8 128 *)
  w 0x4e281c84;         (* arm_AND_VEC Q4 Q4 Q8 128 *)
  w 0x4e281ca5;         (* arm_AND_VEC Q5 Q5 Q8 128 *)
  w 0x4e281cc6;         (* arm_AND_VEC Q6 Q6 Q8 128 *)
  w 0x4e281ce7;         (* arm_AND_VEC Q7 Q7 Q8 128 *)
  w 0x6e094208;         (* arm_EXT Q8 Q16 Q9 64 *)
  w 0x4ea88400;         (* arm_ADD_VEC Q0 Q0 Q8 32 128 *)
  w 0x6e0a4128;         (* arm_EXT Q8 Q9 Q10 64 *)
  w 0x4ea88421;         (* arm_ADD_VEC Q1 Q1 Q8 32 128 *)
  w 0x6e0b4148;         (* arm_EXT Q8 Q10 Q11 64 *)
  w 0x4ea88442;         (* arm_ADD_VEC Q2 Q2 Q8 32 128 *)
  w 0x6e0c4168;         (* arm_EXT Q8 Q11 Q12 64 *)
  w 0x4ea88463;         (* arm_ADD_VEC Q3 Q3 Q8 32 128 *)
  w 0x4eb08588;         (* arm_ADD_VEC Q8 Q12 Q16 32 128 *)
  w 0x6e0d4108;         (* arm_EXT Q8 Q8 Q13 64 *)
  w 0x4ea88484;         (* arm_ADD_VEC Q4 Q4 Q8 32 128 *)
  w 0x6e0e41a8;         (* arm_EXT Q8 Q13 Q14 64 *)
  w 0x4ea884a5;         (* arm_ADD_VEC Q5 Q5 Q8 32 128 *)
  w 0x6e0f41c8;         (* arm_EXT Q8 Q14 Q15 64 *)
  w 0x4ea884c6;         (* arm_ADD_VEC Q6 Q6 Q8 32 128 *)
  w 0x6e1041e8;         (* arm_EXT Q8 Q15 Q16 64 *)
  w 0x4ea884e7;         (* arm_ADD_VEC Q7 Q7 Q8 32 128 *)
  w 0xad0407e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad050fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad0617e4;         (* arm_STP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad071fe6;         (* arm_STP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0x3cd90088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c009;         (* arm_UMULL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8c00a;         (* arm_UMULL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x6ea8c02b;         (* arm_UMULL2_VEC Q11 Q1 Q8 32 *)
  w 0x2ea8804b;         (* arm_UMLAL_VEC Q11 Q2 Q8 32 *)
  w 0x6ea8c04c;         (* arm_UMULL2_VEC Q12 Q2 Q8 32 *)
  w 0x2ea8806c;         (* arm_UMLAL_VEC Q12 Q3 Q8 32 *)
  w 0x3cdd0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c08d;         (* arm_UMULL_VEC Q13 Q4 Q8 32 *)
  w 0x6ea88069;         (* arm_UMLAL2_VEC Q9 Q3 Q8 32 *)
  w 0x6ea8c08e;         (* arm_UMULL2_VEC Q14 Q4 Q8 32 *)
  w 0x2ea880ae;         (* arm_UMLAL_VEC Q14 Q5 Q8 32 *)
  w 0x6ea8c0af;         (* arm_UMULL2_VEC Q15 Q5 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x2ea8804a;         (* arm_UMLAL_VEC Q10 Q2 Q8 32 *)
  w 0x6ea8804b;         (* arm_UMLAL2_VEC Q11 Q2 Q8 32 *)
  w 0x2ea8806b;         (* arm_UMLAL_VEC Q11 Q3 Q8 32 *)
  w 0x2ea88090;         (* arm_UMLAL_VEC Q16 Q4 Q8 32 *)
  w 0x6ea8806c;         (* arm_UMLAL2_VEC Q12 Q3 Q8 32 *)
  w 0x3dc01488;         (* arm_LDR Q8 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea8808d;         (* arm_UMLAL2_VEC Q13 Q4 Q8 32 *)
  w 0x2ea880ad;         (* arm_UMLAL_VEC Q13 Q5 Q8 32 *)
  w 0x6ea880ae;         (* arm_UMLAL2_VEC Q14 Q5 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea880f0;         (* arm_UMLAL2_VEC Q16 Q7 Q8 32 *)
  w 0x3cdf0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x2ea88049;         (* arm_UMLAL_VEC Q9 Q2 Q8 32 *)
  w 0x6ea8804a;         (* arm_UMLAL2_VEC Q10 Q2 Q8 32 *)
  w 0x2ea8806a;         (* arm_UMLAL_VEC Q10 Q3 Q8 32 *)
  w 0x2ea8808f;         (* arm_UMLAL_VEC Q15 Q4 Q8 32 *)
  w 0x6ea8806b;         (* arm_UMLAL2_VEC Q11 Q3 Q8 32 *)
  w 0x6ea88090;         (* arm_UMLAL2_VEC Q16 Q4 Q8 32 *)
  w 0x2ea880b0;         (* arm_UMLAL_VEC Q16 Q5 Q8 32 *)
  w 0x3dc01088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea880ad;         (* arm_UMLAL2_VEC Q13 Q5 Q8 32 *)
  w 0x2ea880cd;         (* arm_UMLAL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea880ce;         (* arm_UMLAL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x3cde0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea88049;         (* arm_UMLAL2_VEC Q9 Q2 Q8 32 *)
  w 0x2ea88069;         (* arm_UMLAL_VEC Q9 Q3 Q8 32 *)
  w 0x2ea8808e;         (* arm_UMLAL_VEC Q14 Q4 Q8 32 *)
  w 0x6ea8806a;         (* arm_UMLAL2_VEC Q10 Q3 Q8 32 *)
  w 0x6ea8808f;         (* arm_UMLAL2_VEC Q15 Q4 Q8 32 *)
  w 0x2ea880af;         (* arm_UMLAL_VEC Q15 Q5 Q8 32 *)
  w 0x6ea880b0;         (* arm_UMLAL2_VEC Q16 Q5 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x3dc00c88;         (* arm_LDR Q8 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x3dc00888;         (* arm_LDR Q8 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x3cda0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8800b;         (* arm_UMLAL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x2ea8804c;         (* arm_UMLAL_VEC Q12 Q2 Q8 32 *)
  w 0x3cdb0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdc0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea48411;         (* arm_ADD_VEC Q17 Q0 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea78474;         (* arm_ADD_VEC Q20 Q3 Q7 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c015;         (* arm_UMULL_VEC Q21 Q0 Q16 32 *)
  w 0x6eb0c016;         (* arm_UMULL2_VEC Q22 Q0 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08018;         (* arm_UMLAL_VEC Q24 Q0 Q16 32 *)
  w 0x6eb080fc;         (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea380f9;         (* arm_UMLAL_VEC Q25 Q7 Q3 32 *)
  w 0x6ea380fa;         (* arm_UMLAL2_VEC Q26 Q7 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea380f9;         (* arm_UMLAL2_VEC Q25 Q7 Q3 32 *)
  w 0x3cda8083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea38016;         (* arm_UMLAL_VEC Q22 Q0 Q3 32 *)
  w 0x6ea38017;         (* arm_UMLAL2_VEC Q23 Q0 Q3 32 *)
  w 0x2ea38037;         (* arm_UMLAL_VEC Q23 Q1 Q3 32 *)
  w 0x6ea38038;         (* arm_UMLAL2_VEC Q24 Q1 Q3 32 *)
  w 0x2ea38058;         (* arm_UMLAL_VEC Q24 Q2 Q3 32 *)
  w 0x3cdb8082;         (* arm_LDR Q2 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea28017;         (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  w 0x6ea28018;         (* arm_UMLAL2_VEC Q24 Q0 Q2 32 *)
  w 0x2ea28038;         (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad002408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad012c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&32))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad020400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad030c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&96))) *)
  w 0xad4407e0;         (* arm_LDP Q0 Q1 SP (Immediate_Offset (iword (&128))) *)
  w 0xad450fe2;         (* arm_LDP Q2 Q3 SP (Immediate_Offset (iword (&160))) *)
  w 0xad4617e4;         (* arm_LDP Q4 Q5 SP (Immediate_Offset (iword (&192))) *)
  w 0xad471fe6;         (* arm_LDP Q6 Q7 SP (Immediate_Offset (iword (&224))) *)
  w 0x4ea00800;         (* arm_REV64_VEC Q0 Q0 32 *)
  w 0x4ea00821;         (* arm_REV64_VEC Q1 Q1 32 *)
  w 0x4ea00842;         (* arm_REV64_VEC Q2 Q2 32 *)
  w 0x4ea00863;         (* arm_REV64_VEC Q3 Q3 32 *)
  w 0x4ea00884;         (* arm_REV64_VEC Q4 Q4 32 *)
  w 0x4ea008a5;         (* arm_REV64_VEC Q5 Q5 32 *)
  w 0x4ea008c6;         (* arm_REV64_VEC Q6 Q6 32 *)
  w 0x4ea008e7;         (* arm_REV64_VEC Q7 Q7 32 *)
  w 0x3cd90088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea8c009;         (* arm_UMULL_VEC Q9 Q0 Q8 32 *)
  w 0x6ea8c00a;         (* arm_UMULL2_VEC Q10 Q0 Q8 32 *)
  w 0x2ea8802a;         (* arm_UMLAL_VEC Q10 Q1 Q8 32 *)
  w 0x6ea8c02b;         (* arm_UMULL2_VEC Q11 Q1 Q8 32 *)
  w 0x2ea8804b;         (* arm_UMLAL_VEC Q11 Q2 Q8 32 *)
  w 0x6ea8c04c;         (* arm_UMULL2_VEC Q12 Q2 Q8 32 *)
  w 0x2ea8806c;         (* arm_UMLAL_VEC Q12 Q3 Q8 32 *)
  w 0x3cdd0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea8c08d;         (* arm_UMULL_VEC Q13 Q4 Q8 32 *)
  w 0x6ea88069;         (* arm_UMLAL2_VEC Q9 Q3 Q8 32 *)
  w 0x6ea8c08e;         (* arm_UMULL2_VEC Q14 Q4 Q8 32 *)
  w 0x2ea880ae;         (* arm_UMLAL_VEC Q14 Q5 Q8 32 *)
  w 0x6ea8c0af;         (* arm_UMULL2_VEC Q15 Q5 Q8 32 *)
  w 0x2ea880cf;         (* arm_UMLAL_VEC Q15 Q6 Q8 32 *)
  w 0x6ea8c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q8 32 *)
  w 0x2ea880f0;         (* arm_UMLAL_VEC Q16 Q7 Q8 32 *)
  w 0x3dc00088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 0)) *)
  w 0x6ea88009;         (* arm_UMLAL2_VEC Q9 Q0 Q8 32 *)
  w 0x2ea88029;         (* arm_UMLAL_VEC Q9 Q1 Q8 32 *)
  w 0x6ea8802a;         (* arm_UMLAL2_VEC Q10 Q1 Q8 32 *)
  w 0x2ea8804a;         (* arm_UMLAL_VEC Q10 Q2 Q8 32 *)
  w 0x6ea8804b;         (* arm_UMLAL2_VEC Q11 Q2 Q8 32 *)
  w 0x2ea8806b;         (* arm_UMLAL_VEC Q11 Q3 Q8 32 *)
  w 0x2ea88090;         (* arm_UMLAL_VEC Q16 Q4 Q8 32 *)
  w 0x6ea8806c;         (* arm_UMLAL2_VEC Q12 Q3 Q8 32 *)
  w 0x3dc01488;         (* arm_LDR Q8 X4 (Immediate_Offset (word 80)) *)
  w 0x6ea8808d;         (* arm_UMLAL2_VEC Q13 Q4 Q8 32 *)
  w 0x2ea880ad;         (* arm_UMLAL_VEC Q13 Q5 Q8 32 *)
  w 0x6ea880ae;         (* arm_UMLAL2_VEC Q14 Q5 Q8 32 *)
  w 0x2ea880ce;         (* arm_UMLAL_VEC Q14 Q6 Q8 32 *)
  w 0x6ea880cf;         (* arm_UMLAL2_VEC Q15 Q6 Q8 32 *)
  w 0x2ea880ef;         (* arm_UMLAL_VEC Q15 Q7 Q8 32 *)
  w 0x6ea880f0;         (* arm_UMLAL2_VEC Q16 Q7 Q8 32 *)
  w 0x3cdf0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea88029;         (* arm_UMLAL2_VEC Q9 Q1 Q8 32 *)
  w 0x2ea88049;         (* arm_UMLAL_VEC Q9 Q2 Q8 32 *)
  w 0x6ea8804a;         (* arm_UMLAL2_VEC Q10 Q2 Q8 32 *)
  w 0x2ea8806a;         (* arm_UMLAL_VEC Q10 Q3 Q8 32 *)
  w 0x2ea8808f;         (* arm_UMLAL_VEC Q15 Q4 Q8 32 *)
  w 0x6ea8806b;         (* arm_UMLAL2_VEC Q11 Q3 Q8 32 *)
  w 0x6ea88090;         (* arm_UMLAL2_VEC Q16 Q4 Q8 32 *)
  w 0x2ea880b0;         (* arm_UMLAL_VEC Q16 Q5 Q8 32 *)
  w 0x3dc01088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 64)) *)
  w 0x6ea880ad;         (* arm_UMLAL2_VEC Q13 Q5 Q8 32 *)
  w 0x2ea880cd;         (* arm_UMLAL_VEC Q13 Q6 Q8 32 *)
  w 0x6ea880ce;         (* arm_UMLAL2_VEC Q14 Q6 Q8 32 *)
  w 0x2ea880ee;         (* arm_UMLAL_VEC Q14 Q7 Q8 32 *)
  w 0x6ea880ef;         (* arm_UMLAL2_VEC Q15 Q7 Q8 32 *)
  w 0x3cde0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea88049;         (* arm_UMLAL2_VEC Q9 Q2 Q8 32 *)
  w 0x2ea88069;         (* arm_UMLAL_VEC Q9 Q3 Q8 32 *)
  w 0x2ea8808e;         (* arm_UMLAL_VEC Q14 Q4 Q8 32 *)
  w 0x6ea8806a;         (* arm_UMLAL2_VEC Q10 Q3 Q8 32 *)
  w 0x6ea8808f;         (* arm_UMLAL2_VEC Q15 Q4 Q8 32 *)
  w 0x2ea880af;         (* arm_UMLAL_VEC Q15 Q5 Q8 32 *)
  w 0x6ea880b0;         (* arm_UMLAL2_VEC Q16 Q5 Q8 32 *)
  w 0x2ea880d0;         (* arm_UMLAL_VEC Q16 Q6 Q8 32 *)
  w 0x3dc00c88;         (* arm_LDR Q8 X4 (Immediate_Offset (word 48)) *)
  w 0x6ea880cd;         (* arm_UMLAL2_VEC Q13 Q6 Q8 32 *)
  w 0x2ea880ed;         (* arm_UMLAL_VEC Q13 Q7 Q8 32 *)
  w 0x6ea880ee;         (* arm_UMLAL2_VEC Q14 Q7 Q8 32 *)
  w 0x3dc00888;         (* arm_LDR Q8 X4 (Immediate_Offset (word 32)) *)
  w 0x6ea880ed;         (* arm_UMLAL2_VEC Q13 Q7 Q8 32 *)
  w 0x3cda0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea8800a;         (* arm_UMLAL_VEC Q10 Q0 Q8 32 *)
  w 0x6ea8800b;         (* arm_UMLAL2_VEC Q11 Q0 Q8 32 *)
  w 0x2ea8802b;         (* arm_UMLAL_VEC Q11 Q1 Q8 32 *)
  w 0x6ea8802c;         (* arm_UMLAL2_VEC Q12 Q1 Q8 32 *)
  w 0x2ea8804c;         (* arm_UMLAL_VEC Q12 Q2 Q8 32 *)
  w 0x3cdb0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea8800b;         (* arm_UMLAL_VEC Q11 Q0 Q8 32 *)
  w 0x6ea8800c;         (* arm_UMLAL2_VEC Q12 Q0 Q8 32 *)
  w 0x2ea8802c;         (* arm_UMLAL_VEC Q12 Q1 Q8 32 *)
  w 0x3cdc0088;         (* arm_LDR Q8 X4 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea8800c;         (* arm_UMLAL_VEC Q12 Q0 Q8 32 *)
  w 0x4ee985a8;         (* arm_ADD_VEC Q8 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 32)) *)
  w 0x4ea48411;         (* arm_ADD_VEC Q17 Q0 Q4 32 128 *)
  w 0x4ea58432;         (* arm_ADD_VEC Q18 Q1 Q5 32 128 *)
  w 0x4ea68453;         (* arm_ADD_VEC Q19 Q2 Q6 32 128 *)
  w 0x4ea78474;         (* arm_ADD_VEC Q20 Q3 Q7 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02890;         (* arm_LDR Q16 X4 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c90;         (* arm_LDR Q16 X4 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01490;         (* arm_LDR Q16 X4 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c015;         (* arm_UMULL_VEC Q21 Q0 Q16 32 *)
  w 0x6eb0c016;         (* arm_UMULL2_VEC Q22 Q0 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x6eb0c037;         (* arm_UMULL2_VEC Q23 Q1 Q16 32 *)
  w 0x2eb08057;         (* arm_UMLAL_VEC Q23 Q2 Q16 32 *)
  w 0x6eb0c058;         (* arm_UMULL2_VEC Q24 Q2 Q16 32 *)
  w 0x2eb08078;         (* arm_UMLAL_VEC Q24 Q3 Q16 32 *)
  w 0x3cdd8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c099;         (* arm_UMULL_VEC Q25 Q4 Q16 32 *)
  w 0x6eb08075;         (* arm_UMLAL2_VEC Q21 Q3 Q16 32 *)
  w 0x6eb0c09a;         (* arm_UMULL2_VEC Q26 Q4 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb0c0bb;         (* arm_UMULL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb080fc;         (* arm_UMLAL_VEC Q28 Q7 Q16 32 *)
  w 0x3cd88090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb08057;         (* arm_UMLAL2_VEC Q23 Q2 Q16 32 *)
  w 0x6eb08078;         (* arm_UMLAL2_VEC Q24 Q3 Q16 32 *)
  w 0x3cdc8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb08099;         (* arm_UMLAL2_VEC Q25 Q4 Q16 32 *)
  w 0x6eb080ba;         (* arm_UMLAL2_VEC Q26 Q5 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08018;         (* arm_UMLAL_VEC Q24 Q0 Q16 32 *)
  w 0x6eb080fc;         (* arm_UMLAL2_VEC Q28 Q7 Q16 32 *)
  w 0x3cc08090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 8)) *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08056;         (* arm_UMLAL_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08077;         (* arm_UMLAL_VEC Q23 Q3 Q16 32 *)
  w 0x2eb0809c;         (* arm_UMLAL_VEC Q28 Q4 Q16 32 *)
  w 0x3cc58090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 88)) *)
  w 0x2eb080b9;         (* arm_UMLAL_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fb;         (* arm_UMLAL_VEC Q27 Q7 Q16 32 *)
  w 0x3cdf8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x2eb08055;         (* arm_UMLAL_VEC Q21 Q2 Q16 32 *)
  w 0x6eb08056;         (* arm_UMLAL2_VEC Q22 Q2 Q16 32 *)
  w 0x2eb08076;         (* arm_UMLAL_VEC Q22 Q3 Q16 32 *)
  w 0x2eb0809b;         (* arm_UMLAL_VEC Q27 Q4 Q16 32 *)
  w 0x6eb08077;         (* arm_UMLAL2_VEC Q23 Q3 Q16 32 *)
  w 0x6eb0809c;         (* arm_UMLAL2_VEC Q28 Q4 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc48090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 72)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb080fa;         (* arm_UMLAL_VEC Q26 Q7 Q16 32 *)
  w 0x6eb080fb;         (* arm_UMLAL2_VEC Q27 Q7 Q16 32 *)
  w 0x3cde8090;         (* arm_LDR Q16 X4 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08055;         (* arm_UMLAL2_VEC Q21 Q2 Q16 32 *)
  w 0x2eb08075;         (* arm_UMLAL_VEC Q21 Q3 Q16 32 *)
  w 0x2eb0809a;         (* arm_UMLAL_VEC Q26 Q4 Q16 32 *)
  w 0x6eb08076;         (* arm_UMLAL2_VEC Q22 Q3 Q16 32 *)
  w 0x6eb0809b;         (* arm_UMLAL2_VEC Q27 Q4 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 56)) *)
  w 0x6ea380d9;         (* arm_UMLAL2_VEC Q25 Q6 Q3 32 *)
  w 0x2ea380f9;         (* arm_UMLAL_VEC Q25 Q7 Q3 32 *)
  w 0x6ea380fa;         (* arm_UMLAL2_VEC Q26 Q7 Q3 32 *)
  w 0x3cc28083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 40)) *)
  w 0x6ea380f9;         (* arm_UMLAL2_VEC Q25 Q7 Q3 32 *)
  w 0x3cda8083;         (* arm_LDR Q3 X4 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea38016;         (* arm_UMLAL_VEC Q22 Q0 Q3 32 *)
  w 0x6ea38017;         (* arm_UMLAL2_VEC Q23 Q0 Q3 32 *)
  w 0x2ea38037;         (* arm_UMLAL_VEC Q23 Q1 Q3 32 *)
  w 0x6ea38038;         (* arm_UMLAL2_VEC Q24 Q1 Q3 32 *)
  w 0x2ea38058;         (* arm_UMLAL_VEC Q24 Q2 Q3 32 *)
  w 0x3cdb8082;         (* arm_LDR Q2 X4 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea28017;         (* arm_UMLAL_VEC Q23 Q0 Q2 32 *)
  w 0x6ea28018;         (* arm_UMLAL2_VEC Q24 Q0 Q2 32 *)
  w 0x2ea28038;         (* arm_UMLAL_VEC Q24 Q1 Q2 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c247;         (* arm_UMULL2_VEC Q7 Q18 Q4 32 *)
  w 0x2ea48267;         (* arm_UMLAL_VEC Q7 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48267;         (* arm_UMLAL2_VEC Q7 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48287;         (* arm_UMLAL_VEC Q7 Q20 Q4 32 *)
  w 0x3cc98084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48287;         (* arm_UMLAL2_VEC Q7 Q20 Q4 32 *)
  w 0x3cc88084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48227;         (* arm_UMLAL2_VEC Q7 Q17 Q4 32 *)
  w 0x2ea48247;         (* arm_UMLAL_VEC Q7 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 72)) *)
  w 0x2ea48227;         (* arm_UMLAL_VEC Q7 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58084;         (* arm_LDR Q4 X4 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef784e6;         (* arm_SUB_VEC Q6 Q7 Q23 64 128 *)
  w 0x6ef88607;         (* arm_SUB_VEC Q7 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641587;         (* arm_USRA_VEC Q7 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f6414e9;         (* arm_USRA_VEC Q9 Q7 28 64 128 *)
  w 0x6f6414e8;         (* arm_USRA_VEC Q8 Q7 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641500;         (* arm_USRA_VEC Q0 Q8 28 64 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e801900;         (* arm_UZP1 Q0 Q8 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e871987;         (* arm_UZP1 Q7 Q12 Q7 32 *)
  w 0x4e811808;         (* arm_UZP1 Q8 Q0 Q1 32 *)
  w 0x4e831849;         (* arm_UZP1 Q9 Q2 Q3 32 *)
  w 0x4e85188a;         (* arm_UZP1 Q10 Q4 Q5 32 *)
  w 0x4e8718cb;         (* arm_UZP1 Q11 Q6 Q7 32 *)
  w 0xad042408;         (* arm_STP Q8 Q9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xad052c0a;         (* arm_STP Q10 Q11 X0 (Immediate_Offset (iword (&160))) *)
  w 0x4e815800;         (* arm_UZP2 Q0 Q0 Q1 32 *)
  w 0x4e835841;         (* arm_UZP2 Q1 Q2 Q3 32 *)
  w 0x4e855882;         (* arm_UZP2 Q2 Q4 Q5 32 *)
  w 0x4e8758c3;         (* arm_UZP2 Q3 Q6 Q7 32 *)
  w 0xad060400;         (* arm_STP Q0 Q1 X0 (Immediate_Offset (iword (&192))) *)
  w 0xad070c02;         (* arm_STP Q2 Q3 X0 (Immediate_Offset (iword (&224))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xad400420;         (* arm_LDP Q0 Q1 X1 (Immediate_Offset (iword (&0))) *)
  w 0xad410c22;         (* arm_LDP Q2 Q3 X1 (Immediate_Offset (iword (&32))) *)
  w 0xad401444;         (* arm_LDP Q4 Q5 X2 (Immediate_Offset (iword (&0))) *)
  w 0xad411c46;         (* arm_LDP Q6 Q7 X2 (Immediate_Offset (iword (&32))) *)
  w 0x4e803888;         (* arm_ZIP1 Q8 Q4 Q0 32 128 *)
  w 0x4e807889;         (* arm_ZIP2 Q9 Q4 Q0 32 128 *)
  w 0x4e8138aa;         (* arm_ZIP1 Q10 Q5 Q1 32 128 *)
  w 0x4e8178ab;         (* arm_ZIP2 Q11 Q5 Q1 32 128 *)
  w 0x4e8238cc;         (* arm_ZIP1 Q12 Q6 Q2 32 128 *)
  w 0x4e8278cd;         (* arm_ZIP2 Q13 Q6 Q2 32 128 *)
  w 0x4e8338ee;         (* arm_ZIP1 Q14 Q7 Q3 32 128 *)
  w 0x4e8378ef;         (* arm_ZIP2 Q15 Q7 Q3 32 128 *)
  w 0x911483e1;         (* arm_ADD X1 SP (rvalue (word 1312)) *)
  w 0x4eac8510;         (* arm_ADD_VEC Q16 Q8 Q12 32 128 *)
  w 0x4ead8531;         (* arm_ADD_VEC Q17 Q9 Q13 32 128 *)
  w 0x4eae8552;         (* arm_ADD_VEC Q18 Q10 Q14 32 128 *)
  w 0x4eaf8573;         (* arm_ADD_VEC Q19 Q11 Q15 32 128 *)
  w 0x4eac8614;         (* arm_ADD_VEC Q20 Q16 Q12 32 128 *)
  w 0x4ead8635;         (* arm_ADD_VEC Q21 Q17 Q13 32 128 *)
  w 0x4eae8656;         (* arm_ADD_VEC Q22 Q18 Q14 32 128 *)
  w 0x4eaf8677;         (* arm_ADD_VEC Q23 Q19 Q15 32 128 *)
  w 0xad3ca428;         (* arm_STP Q8 Q9 X1 (Immediate_Offset (iword (-- &112))) *)
  w 0xad3dac2a;         (* arm_STP Q10 Q11 X1 (Immediate_Offset (iword (-- &80))) *)
  w 0xad3eb42c;         (* arm_STP Q12 Q13 X1 (Immediate_Offset (iword (-- &48))) *)
  w 0xad3fbc2e;         (* arm_STP Q14 Q15 X1 (Immediate_Offset (iword (-- &16))) *)
  w 0xad014430;         (* arm_STP Q16 Q17 X1 (Immediate_Offset (iword (&32))) *)
  w 0xad024c32;         (* arm_STP Q18 Q19 X1 (Immediate_Offset (iword (&64))) *)
  w 0xad03d434;         (* arm_STP Q20 Q21 X1 (Immediate_Offset (iword (&112))) *)
  w 0xad04dc36;         (* arm_STP Q22 Q23 X1 (Immediate_Offset (iword (&144))) *)
  w 0x4e843808;         (* arm_ZIP1 Q8 Q0 Q4 32 128 *)
  w 0x4e847800;         (* arm_ZIP2 Q0 Q0 Q4 32 128 *)
  w 0x4e853824;         (* arm_ZIP1 Q4 Q1 Q5 32 128 *)
  w 0x4e857821;         (* arm_ZIP2 Q1 Q1 Q5 32 128 *)
  w 0x4e863845;         (* arm_ZIP1 Q5 Q2 Q6 32 128 *)
  w 0x4e867842;         (* arm_ZIP2 Q2 Q2 Q6 32 128 *)
  w 0x4e873866;         (* arm_ZIP1 Q6 Q3 Q7 32 128 *)
  w 0x4e877863;         (* arm_ZIP2 Q3 Q3 Q7 32 128 *)
  w 0x3cd90027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551504)) *)
  w 0x2ea7c109;         (* arm_UMULL_VEC Q9 Q8 Q7 32 *)
  w 0x6ea7c10a;         (* arm_UMULL2_VEC Q10 Q8 Q7 32 *)
  w 0x2ea7800a;         (* arm_UMLAL_VEC Q10 Q0 Q7 32 *)
  w 0x6ea7c00b;         (* arm_UMULL2_VEC Q11 Q0 Q7 32 *)
  w 0x2ea7808b;         (* arm_UMLAL_VEC Q11 Q4 Q7 32 *)
  w 0x6ea7c08c;         (* arm_UMULL2_VEC Q12 Q4 Q7 32 *)
  w 0x2ea7802c;         (* arm_UMLAL_VEC Q12 Q1 Q7 32 *)
  w 0x3cdd0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551568)) *)
  w 0x2ea7c0ad;         (* arm_UMULL_VEC Q13 Q5 Q7 32 *)
  w 0x6ea78029;         (* arm_UMLAL2_VEC Q9 Q1 Q7 32 *)
  w 0x6ea7c0ae;         (* arm_UMULL2_VEC Q14 Q5 Q7 32 *)
  w 0x2ea7804e;         (* arm_UMLAL_VEC Q14 Q2 Q7 32 *)
  w 0x6ea7c04f;         (* arm_UMULL2_VEC Q15 Q2 Q7 32 *)
  w 0x2ea780cf;         (* arm_UMLAL_VEC Q15 Q6 Q7 32 *)
  w 0x6ea7c0d0;         (* arm_UMULL2_VEC Q16 Q6 Q7 32 *)
  w 0x2ea78070;         (* arm_UMLAL_VEC Q16 Q3 Q7 32 *)
  w 0x3dc00027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 0)) *)
  w 0x6ea78109;         (* arm_UMLAL2_VEC Q9 Q8 Q7 32 *)
  w 0x2ea78009;         (* arm_UMLAL_VEC Q9 Q0 Q7 32 *)
  w 0x6ea7800a;         (* arm_UMLAL2_VEC Q10 Q0 Q7 32 *)
  w 0x2ea7808a;         (* arm_UMLAL_VEC Q10 Q4 Q7 32 *)
  w 0x6ea7808b;         (* arm_UMLAL2_VEC Q11 Q4 Q7 32 *)
  w 0x2ea7802b;         (* arm_UMLAL_VEC Q11 Q1 Q7 32 *)
  w 0x2ea780b0;         (* arm_UMLAL_VEC Q16 Q5 Q7 32 *)
  w 0x6ea7802c;         (* arm_UMLAL2_VEC Q12 Q1 Q7 32 *)
  w 0x3dc01427;         (* arm_LDR Q7 X1 (Immediate_Offset (word 80)) *)
  w 0x6ea780ad;         (* arm_UMLAL2_VEC Q13 Q5 Q7 32 *)
  w 0x2ea7804d;         (* arm_UMLAL_VEC Q13 Q2 Q7 32 *)
  w 0x6ea7804e;         (* arm_UMLAL2_VEC Q14 Q2 Q7 32 *)
  w 0x2ea780ce;         (* arm_UMLAL_VEC Q14 Q6 Q7 32 *)
  w 0x6ea780cf;         (* arm_UMLAL2_VEC Q15 Q6 Q7 32 *)
  w 0x2ea7806f;         (* arm_UMLAL_VEC Q15 Q3 Q7 32 *)
  w 0x6ea78070;         (* arm_UMLAL2_VEC Q16 Q3 Q7 32 *)
  w 0x3cdf0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551600)) *)
  w 0x6ea78009;         (* arm_UMLAL2_VEC Q9 Q0 Q7 32 *)
  w 0x2ea78089;         (* arm_UMLAL_VEC Q9 Q4 Q7 32 *)
  w 0x6ea7808a;         (* arm_UMLAL2_VEC Q10 Q4 Q7 32 *)
  w 0x2ea7802a;         (* arm_UMLAL_VEC Q10 Q1 Q7 32 *)
  w 0x2ea780af;         (* arm_UMLAL_VEC Q15 Q5 Q7 32 *)
  w 0x6ea7802b;         (* arm_UMLAL2_VEC Q11 Q1 Q7 32 *)
  w 0x6ea780b0;         (* arm_UMLAL2_VEC Q16 Q5 Q7 32 *)
  w 0x2ea78050;         (* arm_UMLAL_VEC Q16 Q2 Q7 32 *)
  w 0x3dc01027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 64)) *)
  w 0x6ea7804d;         (* arm_UMLAL2_VEC Q13 Q2 Q7 32 *)
  w 0x2ea780cd;         (* arm_UMLAL_VEC Q13 Q6 Q7 32 *)
  w 0x6ea780ce;         (* arm_UMLAL2_VEC Q14 Q6 Q7 32 *)
  w 0x2ea7806e;         (* arm_UMLAL_VEC Q14 Q3 Q7 32 *)
  w 0x6ea7806f;         (* arm_UMLAL2_VEC Q15 Q3 Q7 32 *)
  w 0x3cde0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551584)) *)
  w 0x6ea78089;         (* arm_UMLAL2_VEC Q9 Q4 Q7 32 *)
  w 0x2ea78029;         (* arm_UMLAL_VEC Q9 Q1 Q7 32 *)
  w 0x2ea780ae;         (* arm_UMLAL_VEC Q14 Q5 Q7 32 *)
  w 0x6ea7802a;         (* arm_UMLAL2_VEC Q10 Q1 Q7 32 *)
  w 0x6ea780af;         (* arm_UMLAL2_VEC Q15 Q5 Q7 32 *)
  w 0x2ea7804f;         (* arm_UMLAL_VEC Q15 Q2 Q7 32 *)
  w 0x6ea78050;         (* arm_UMLAL2_VEC Q16 Q2 Q7 32 *)
  w 0x2ea780d0;         (* arm_UMLAL_VEC Q16 Q6 Q7 32 *)
  w 0x3dc00c27;         (* arm_LDR Q7 X1 (Immediate_Offset (word 48)) *)
  w 0x6ea780cd;         (* arm_UMLAL2_VEC Q13 Q6 Q7 32 *)
  w 0x2ea7806d;         (* arm_UMLAL_VEC Q13 Q3 Q7 32 *)
  w 0x6ea7806e;         (* arm_UMLAL2_VEC Q14 Q3 Q7 32 *)
  w 0x3dc00827;         (* arm_LDR Q7 X1 (Immediate_Offset (word 32)) *)
  w 0x6ea7806d;         (* arm_UMLAL2_VEC Q13 Q3 Q7 32 *)
  w 0x3cda0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551520)) *)
  w 0x2ea7810a;         (* arm_UMLAL_VEC Q10 Q8 Q7 32 *)
  w 0x6ea7810b;         (* arm_UMLAL2_VEC Q11 Q8 Q7 32 *)
  w 0x2ea7800b;         (* arm_UMLAL_VEC Q11 Q0 Q7 32 *)
  w 0x6ea7800c;         (* arm_UMLAL2_VEC Q12 Q0 Q7 32 *)
  w 0x2ea7808c;         (* arm_UMLAL_VEC Q12 Q4 Q7 32 *)
  w 0x3cdb0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551536)) *)
  w 0x2ea7810b;         (* arm_UMLAL_VEC Q11 Q8 Q7 32 *)
  w 0x6ea7810c;         (* arm_UMLAL2_VEC Q12 Q8 Q7 32 *)
  w 0x2ea7800c;         (* arm_UMLAL_VEC Q12 Q0 Q7 32 *)
  w 0x3cdc0027;         (* arm_LDR Q7 X1 (Immediate_Offset (word 18446744073709551552)) *)
  w 0x2ea7810c;         (* arm_UMLAL_VEC Q12 Q8 Q7 32 *)
  w 0x4ee985a7;         (* arm_ADD_VEC Q7 Q13 Q9 64 128 *)
  w 0x4eea85cd;         (* arm_ADD_VEC Q13 Q14 Q10 64 128 *)
  w 0x4eeb85ee;         (* arm_ADD_VEC Q14 Q15 Q11 64 128 *)
  w 0x4eec860f;         (* arm_ADD_VEC Q15 Q16 Q12 64 128 *)
  w 0x3dc00830;         (* arm_LDR Q16 X1 (Immediate_Offset (word 32)) *)
  w 0x4ea58511;         (* arm_ADD_VEC Q17 Q8 Q5 32 128 *)
  w 0x4ea28412;         (* arm_ADD_VEC Q18 Q0 Q2 32 128 *)
  w 0x4ea68493;         (* arm_ADD_VEC Q19 Q4 Q6 32 128 *)
  w 0x4ea38434;         (* arm_ADD_VEC Q20 Q1 Q3 32 128 *)
  w 0x2eb0c235;         (* arm_UMULL_VEC Q21 Q17 Q16 32 *)
  w 0x6eb0c236;         (* arm_UMULL2_VEC Q22 Q17 Q16 32 *)
  w 0x2eb08256;         (* arm_UMLAL_VEC Q22 Q18 Q16 32 *)
  w 0x6eb0c257;         (* arm_UMULL2_VEC Q23 Q18 Q16 32 *)
  w 0x2eb08277;         (* arm_UMLAL_VEC Q23 Q19 Q16 32 *)
  w 0x6eb0c278;         (* arm_UMULL2_VEC Q24 Q19 Q16 32 *)
  w 0x2eb08298;         (* arm_UMLAL_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02830;         (* arm_LDR Q16 X1 (Immediate_Offset (word 160)) *)
  w 0x6eb08235;         (* arm_UMLAL2_VEC Q21 Q17 Q16 32 *)
  w 0x2eb08255;         (* arm_UMLAL_VEC Q21 Q18 Q16 32 *)
  w 0x6eb08256;         (* arm_UMLAL2_VEC Q22 Q18 Q16 32 *)
  w 0x2eb08276;         (* arm_UMLAL_VEC Q22 Q19 Q16 32 *)
  w 0x6eb08277;         (* arm_UMLAL2_VEC Q23 Q19 Q16 32 *)
  w 0x2eb08297;         (* arm_UMLAL_VEC Q23 Q20 Q16 32 *)
  w 0x6eb08298;         (* arm_UMLAL2_VEC Q24 Q20 Q16 32 *)
  w 0x3dc02430;         (* arm_LDR Q16 X1 (Immediate_Offset (word 144)) *)
  w 0x6eb08255;         (* arm_UMLAL2_VEC Q21 Q18 Q16 32 *)
  w 0x2eb08275;         (* arm_UMLAL_VEC Q21 Q19 Q16 32 *)
  w 0x6eb08276;         (* arm_UMLAL2_VEC Q22 Q19 Q16 32 *)
  w 0x2eb08296;         (* arm_UMLAL_VEC Q22 Q20 Q16 32 *)
  w 0x6eb08297;         (* arm_UMLAL2_VEC Q23 Q20 Q16 32 *)
  w 0x3dc02030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 128)) *)
  w 0x6eb08275;         (* arm_UMLAL2_VEC Q21 Q19 Q16 32 *)
  w 0x2eb08295;         (* arm_UMLAL_VEC Q21 Q20 Q16 32 *)
  w 0x6eb08296;         (* arm_UMLAL2_VEC Q22 Q20 Q16 32 *)
  w 0x3dc01c30;         (* arm_LDR Q16 X1 (Immediate_Offset (word 112)) *)
  w 0x6eb08295;         (* arm_UMLAL2_VEC Q21 Q20 Q16 32 *)
  w 0x3dc00c30;         (* arm_LDR Q16 X1 (Immediate_Offset (word 48)) *)
  w 0x2eb08236;         (* arm_UMLAL_VEC Q22 Q17 Q16 32 *)
  w 0x6eb08237;         (* arm_UMLAL2_VEC Q23 Q17 Q16 32 *)
  w 0x2eb08257;         (* arm_UMLAL_VEC Q23 Q18 Q16 32 *)
  w 0x6eb08258;         (* arm_UMLAL2_VEC Q24 Q18 Q16 32 *)
  w 0x2eb08278;         (* arm_UMLAL_VEC Q24 Q19 Q16 32 *)
  w 0x3dc01030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 64)) *)
  w 0x2eb08237;         (* arm_UMLAL_VEC Q23 Q17 Q16 32 *)
  w 0x6eb08238;         (* arm_UMLAL2_VEC Q24 Q17 Q16 32 *)
  w 0x2eb08258;         (* arm_UMLAL_VEC Q24 Q18 Q16 32 *)
  w 0x3dc01430;         (* arm_LDR Q16 X1 (Immediate_Offset (word 80)) *)
  w 0x2eb08238;         (* arm_UMLAL_VEC Q24 Q17 Q16 32 *)
  w 0x6ee986a9;         (* arm_SUB_VEC Q9 Q21 Q9 64 128 *)
  w 0x6eea86ca;         (* arm_SUB_VEC Q10 Q22 Q10 64 128 *)
  w 0x6eeb86eb;         (* arm_SUB_VEC Q11 Q23 Q11 64 128 *)
  w 0x6eec870c;         (* arm_SUB_VEC Q12 Q24 Q12 64 128 *)
  w 0x3cd98030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551512)) *)
  w 0x2eb0c115;         (* arm_UMULL_VEC Q21 Q8 Q16 32 *)
  w 0x6eb0c116;         (* arm_UMULL2_VEC Q22 Q8 Q16 32 *)
  w 0x2eb08016;         (* arm_UMLAL_VEC Q22 Q0 Q16 32 *)
  w 0x6eb0c017;         (* arm_UMULL2_VEC Q23 Q0 Q16 32 *)
  w 0x2eb08097;         (* arm_UMLAL_VEC Q23 Q4 Q16 32 *)
  w 0x6eb0c098;         (* arm_UMULL2_VEC Q24 Q4 Q16 32 *)
  w 0x2eb08038;         (* arm_UMLAL_VEC Q24 Q1 Q16 32 *)
  w 0x3cdd8030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551576)) *)
  w 0x2eb0c0b9;         (* arm_UMULL_VEC Q25 Q5 Q16 32 *)
  w 0x6eb08035;         (* arm_UMLAL2_VEC Q21 Q1 Q16 32 *)
  w 0x6eb0c0ba;         (* arm_UMULL2_VEC Q26 Q5 Q16 32 *)
  w 0x2eb0805a;         (* arm_UMLAL_VEC Q26 Q2 Q16 32 *)
  w 0x6eb0c05b;         (* arm_UMULL2_VEC Q27 Q2 Q16 32 *)
  w 0x2eb080db;         (* arm_UMLAL_VEC Q27 Q6 Q16 32 *)
  w 0x6eb0c0dc;         (* arm_UMULL2_VEC Q28 Q6 Q16 32 *)
  w 0x2eb0807c;         (* arm_UMLAL_VEC Q28 Q3 Q16 32 *)
  w 0x3cd88030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551496)) *)
  w 0x6eb08115;         (* arm_UMLAL2_VEC Q21 Q8 Q16 32 *)
  w 0x6eb08016;         (* arm_UMLAL2_VEC Q22 Q0 Q16 32 *)
  w 0x6eb08097;         (* arm_UMLAL2_VEC Q23 Q4 Q16 32 *)
  w 0x6eb08038;         (* arm_UMLAL2_VEC Q24 Q1 Q16 32 *)
  w 0x3cdc8030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551560)) *)
  w 0x6eb080b9;         (* arm_UMLAL2_VEC Q25 Q5 Q16 32 *)
  w 0x6eb0805a;         (* arm_UMLAL2_VEC Q26 Q2 Q16 32 *)
  w 0x6eb080db;         (* arm_UMLAL2_VEC Q27 Q6 Q16 32 *)
  w 0x2eb08118;         (* arm_UMLAL_VEC Q24 Q8 Q16 32 *)
  w 0x6eb0807c;         (* arm_UMLAL2_VEC Q28 Q3 Q16 32 *)
  w 0x3cc08030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 8)) *)
  w 0x2eb08015;         (* arm_UMLAL_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08096;         (* arm_UMLAL_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08037;         (* arm_UMLAL_VEC Q23 Q1 Q16 32 *)
  w 0x2eb080bc;         (* arm_UMLAL_VEC Q28 Q5 Q16 32 *)
  w 0x3cc58030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 88)) *)
  w 0x2eb08059;         (* arm_UMLAL_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080da;         (* arm_UMLAL_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807b;         (* arm_UMLAL_VEC Q27 Q3 Q16 32 *)
  w 0x3cdf8030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551608)) *)
  w 0x6eb08015;         (* arm_UMLAL2_VEC Q21 Q0 Q16 32 *)
  w 0x2eb08095;         (* arm_UMLAL_VEC Q21 Q4 Q16 32 *)
  w 0x6eb08096;         (* arm_UMLAL2_VEC Q22 Q4 Q16 32 *)
  w 0x2eb08036;         (* arm_UMLAL_VEC Q22 Q1 Q16 32 *)
  w 0x2eb080bb;         (* arm_UMLAL_VEC Q27 Q5 Q16 32 *)
  w 0x6eb08037;         (* arm_UMLAL2_VEC Q23 Q1 Q16 32 *)
  w 0x6eb080bc;         (* arm_UMLAL2_VEC Q28 Q5 Q16 32 *)
  w 0x2eb0805c;         (* arm_UMLAL_VEC Q28 Q2 Q16 32 *)
  w 0x3cc48030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 72)) *)
  w 0x6eb08059;         (* arm_UMLAL2_VEC Q25 Q2 Q16 32 *)
  w 0x2eb080d9;         (* arm_UMLAL_VEC Q25 Q6 Q16 32 *)
  w 0x6eb080da;         (* arm_UMLAL2_VEC Q26 Q6 Q16 32 *)
  w 0x2eb0807a;         (* arm_UMLAL_VEC Q26 Q3 Q16 32 *)
  w 0x6eb0807b;         (* arm_UMLAL2_VEC Q27 Q3 Q16 32 *)
  w 0x3cde8030;         (* arm_LDR Q16 X1 (Immediate_Offset (word 18446744073709551592)) *)
  w 0x6eb08095;         (* arm_UMLAL2_VEC Q21 Q4 Q16 32 *)
  w 0x2eb08035;         (* arm_UMLAL_VEC Q21 Q1 Q16 32 *)
  w 0x2eb080ba;         (* arm_UMLAL_VEC Q26 Q5 Q16 32 *)
  w 0x6eb08036;         (* arm_UMLAL2_VEC Q22 Q1 Q16 32 *)
  w 0x6eb080bb;         (* arm_UMLAL2_VEC Q27 Q5 Q16 32 *)
  w 0x2eb0805b;         (* arm_UMLAL_VEC Q27 Q2 Q16 32 *)
  w 0x6eb0805c;         (* arm_UMLAL2_VEC Q28 Q2 Q16 32 *)
  w 0x2eb080dc;         (* arm_UMLAL_VEC Q28 Q6 Q16 32 *)
  w 0x3cc38021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 56)) *)
  w 0x6ea180d9;         (* arm_UMLAL2_VEC Q25 Q6 Q1 32 *)
  w 0x2ea18079;         (* arm_UMLAL_VEC Q25 Q3 Q1 32 *)
  w 0x6ea1807a;         (* arm_UMLAL2_VEC Q26 Q3 Q1 32 *)
  w 0x3cc28021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 40)) *)
  w 0x6ea18079;         (* arm_UMLAL2_VEC Q25 Q3 Q1 32 *)
  w 0x3cda8021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 18446744073709551528)) *)
  w 0x2ea18116;         (* arm_UMLAL_VEC Q22 Q8 Q1 32 *)
  w 0x6ea18117;         (* arm_UMLAL2_VEC Q23 Q8 Q1 32 *)
  w 0x2ea18017;         (* arm_UMLAL_VEC Q23 Q0 Q1 32 *)
  w 0x6ea18018;         (* arm_UMLAL2_VEC Q24 Q0 Q1 32 *)
  w 0x2ea18098;         (* arm_UMLAL_VEC Q24 Q4 Q1 32 *)
  w 0x3cdb8021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 18446744073709551544)) *)
  w 0x2ea18117;         (* arm_UMLAL_VEC Q23 Q8 Q1 32 *)
  w 0x6ea18118;         (* arm_UMLAL2_VEC Q24 Q8 Q1 32 *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0x4ef58720;         (* arm_ADD_VEC Q0 Q25 Q21 64 128 *)
  w 0x4ef68741;         (* arm_ADD_VEC Q1 Q26 Q22 64 128 *)
  w 0x4ef78762;         (* arm_ADD_VEC Q2 Q27 Q23 64 128 *)
  w 0x4ef88783;         (* arm_ADD_VEC Q3 Q28 Q24 64 128 *)
  w 0x3cc28024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 40)) *)
  w 0x2ea4c225;         (* arm_UMULL_VEC Q5 Q17 Q4 32 *)
  w 0x6ea4c226;         (* arm_UMULL2_VEC Q6 Q17 Q4 32 *)
  w 0x2ea48246;         (* arm_UMLAL_VEC Q6 Q18 Q4 32 *)
  w 0x6ea4c248;         (* arm_UMULL2_VEC Q8 Q18 Q4 32 *)
  w 0x2ea48268;         (* arm_UMLAL_VEC Q8 Q19 Q4 32 *)
  w 0x6ea4c270;         (* arm_UMULL2_VEC Q16 Q19 Q4 32 *)
  w 0x2ea48290;         (* arm_UMLAL_VEC Q16 Q20 Q4 32 *)
  w 0x3cc18024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 24)) *)
  w 0x6ea48225;         (* arm_UMLAL2_VEC Q5 Q17 Q4 32 *)
  w 0x6ea48246;         (* arm_UMLAL2_VEC Q6 Q18 Q4 32 *)
  w 0x6ea48268;         (* arm_UMLAL2_VEC Q8 Q19 Q4 32 *)
  w 0x6ea48290;         (* arm_UMLAL2_VEC Q16 Q20 Q4 32 *)
  w 0x3cca8024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 168)) *)
  w 0x2ea48245;         (* arm_UMLAL_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48266;         (* arm_UMLAL_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48288;         (* arm_UMLAL_VEC Q8 Q20 Q4 32 *)
  w 0x3cc98024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 152)) *)
  w 0x6ea48245;         (* arm_UMLAL2_VEC Q5 Q18 Q4 32 *)
  w 0x2ea48265;         (* arm_UMLAL_VEC Q5 Q19 Q4 32 *)
  w 0x6ea48266;         (* arm_UMLAL2_VEC Q6 Q19 Q4 32 *)
  w 0x2ea48286;         (* arm_UMLAL_VEC Q6 Q20 Q4 32 *)
  w 0x6ea48288;         (* arm_UMLAL2_VEC Q8 Q20 Q4 32 *)
  w 0x3cc88024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 136)) *)
  w 0x6ea48265;         (* arm_UMLAL2_VEC Q5 Q19 Q4 32 *)
  w 0x2ea48285;         (* arm_UMLAL_VEC Q5 Q20 Q4 32 *)
  w 0x6ea48286;         (* arm_UMLAL2_VEC Q6 Q20 Q4 32 *)
  w 0x3cc78024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 120)) *)
  w 0x6ea48285;         (* arm_UMLAL2_VEC Q5 Q20 Q4 32 *)
  w 0x3cc38024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 56)) *)
  w 0x2ea48226;         (* arm_UMLAL_VEC Q6 Q17 Q4 32 *)
  w 0x6ea48228;         (* arm_UMLAL2_VEC Q8 Q17 Q4 32 *)
  w 0x2ea48248;         (* arm_UMLAL_VEC Q8 Q18 Q4 32 *)
  w 0x6ea48250;         (* arm_UMLAL2_VEC Q16 Q18 Q4 32 *)
  w 0x2ea48270;         (* arm_UMLAL_VEC Q16 Q19 Q4 32 *)
  w 0x3cc48024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 72)) *)
  w 0x2ea48228;         (* arm_UMLAL_VEC Q8 Q17 Q4 32 *)
  w 0x6ea48230;         (* arm_UMLAL2_VEC Q16 Q17 Q4 32 *)
  w 0x2ea48250;         (* arm_UMLAL_VEC Q16 Q18 Q4 32 *)
  w 0x3cc58024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 88)) *)
  w 0x2ea48230;         (* arm_UMLAL_VEC Q16 Q17 Q4 32 *)
  w 0x6ef584a4;         (* arm_SUB_VEC Q4 Q5 Q21 64 128 *)
  w 0x6ef684c5;         (* arm_SUB_VEC Q5 Q6 Q22 64 128 *)
  w 0x6ef78506;         (* arm_SUB_VEC Q6 Q8 Q23 64 128 *)
  w 0x6ef88608;         (* arm_SUB_VEC Q8 Q16 Q24 64 128 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0x6f7c0610;         (* arm_USHR_VEC Q16 Q16 4 64 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x6f64140d;         (* arm_USRA_VEC Q13 Q0 28 64 128 *)
  w 0x4e301c00;         (* arm_AND_VEC Q0 Q0 Q16 128 *)
  w 0x6f64148a;         (* arm_USRA_VEC Q10 Q4 28 64 128 *)
  w 0x4e301c84;         (* arm_AND_VEC Q4 Q4 Q16 128 *)
  w 0x6f6415a1;         (* arm_USRA_VEC Q1 Q13 28 64 128 *)
  w 0x4e301dad;         (* arm_AND_VEC Q13 Q13 Q16 128 *)
  w 0x6f641545;         (* arm_USRA_VEC Q5 Q10 28 64 128 *)
  w 0x4e301d4a;         (* arm_AND_VEC Q10 Q10 Q16 128 *)
  w 0x6f64142e;         (* arm_USRA_VEC Q14 Q1 28 64 128 *)
  w 0x4e301c21;         (* arm_AND_VEC Q1 Q1 Q16 128 *)
  w 0x6f6414ab;         (* arm_USRA_VEC Q11 Q5 28 64 128 *)
  w 0x4e301ca5;         (* arm_AND_VEC Q5 Q5 Q16 128 *)
  w 0x6f6415c2;         (* arm_USRA_VEC Q2 Q14 28 64 128 *)
  w 0x4e301dce;         (* arm_AND_VEC Q14 Q14 Q16 128 *)
  w 0x6f641566;         (* arm_USRA_VEC Q6 Q11 28 64 128 *)
  w 0x4e301d6b;         (* arm_AND_VEC Q11 Q11 Q16 128 *)
  w 0x6f64144f;         (* arm_USRA_VEC Q15 Q2 28 64 128 *)
  w 0x4e301c42;         (* arm_AND_VEC Q2 Q2 Q16 128 *)
  w 0x6f6414cc;         (* arm_USRA_VEC Q12 Q6 28 64 128 *)
  w 0x4e301cc6;         (* arm_AND_VEC Q6 Q6 Q16 128 *)
  w 0x6f6415e3;         (* arm_USRA_VEC Q3 Q15 28 64 128 *)
  w 0x4e301def;         (* arm_AND_VEC Q15 Q15 Q16 128 *)
  w 0x6f641588;         (* arm_USRA_VEC Q8 Q12 28 64 128 *)
  w 0x4e301d8c;         (* arm_AND_VEC Q12 Q12 Q16 128 *)
  w 0x6f641469;         (* arm_USRA_VEC Q9 Q3 28 64 128 *)
  w 0x6f641509;         (* arm_USRA_VEC Q9 Q8 28 64 128 *)
  w 0x6f641507;         (* arm_USRA_VEC Q7 Q8 28 64 128 *)
  w 0x4e301c63;         (* arm_AND_VEC Q3 Q3 Q16 128 *)
  w 0x4e301d08;         (* arm_AND_VEC Q8 Q8 Q16 128 *)
  w 0x6f6414e0;         (* arm_USRA_VEC Q0 Q7 28 64 128 *)
  w 0x4e301ce7;         (* arm_AND_VEC Q7 Q7 Q16 128 *)
  w 0x6f641524;         (* arm_USRA_VEC Q4 Q9 28 64 128 *)
  w 0x4e301d29;         (* arm_AND_VEC Q9 Q9 Q16 128 *)
  w 0x4e8018e0;         (* arm_UZP1 Q0 Q7 Q0 32 *)
  w 0x4e8119a1;         (* arm_UZP1 Q1 Q13 Q1 32 *)
  w 0x4e8219c2;         (* arm_UZP1 Q2 Q14 Q2 32 *)
  w 0x4e8319e3;         (* arm_UZP1 Q3 Q15 Q3 32 *)
  w 0x4e841924;         (* arm_UZP1 Q4 Q9 Q4 32 *)
  w 0x4e851945;         (* arm_UZP1 Q5 Q10 Q5 32 *)
  w 0x4e861966;         (* arm_UZP1 Q6 Q11 Q6 32 *)
  w 0x4e881987;         (* arm_UZP1 Q7 Q12 Q8 32 *)
  w 0x4e811800;         (* arm_UZP1 Q0 Q0 Q1 32 *)
  w 0x4e831841;         (* arm_UZP1 Q1 Q2 Q3 32 *)
  w 0x4e851882;         (* arm_UZP1 Q2 Q4 Q5 32 *)
  w 0x4e8718c3;         (* arm_UZP1 Q3 Q6 Q7 32 *)
  w 0xad0807e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&256))) *)
  w 0xad090fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&288))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0xa9401022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xd29fffc5;         (* arm_MOV X5 (rvalue (word 65534)) *)
  w 0xf2a3ffe5;         (* arm_MOVK X5 (word 8191) 16 *)
  w 0xf2dfffc5;         (* arm_MOVK X5 (word 65534) 32 *)
  w 0xf2e3ffe5;         (* arm_MOVK X5 (word 8191) 48 *)
  w 0xcb0200a6;         (* arm_SUB X6 X5 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa9101002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9411022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&16))) *)
  w 0xcb0200a6;         (* arm_SUB X6 X5 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa9111002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9421022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&32))) *)
  w 0xd29fff86;         (* arm_MOV X6 (rvalue (word 65532)) *)
  w 0xf2a3ffe6;         (* arm_MOVK X6 (word 8191) 16 *)
  w 0xf2dfffc6;         (* arm_MOVK X6 (word 65534) 32 *)
  w 0xf2e3ffe6;         (* arm_MOVK X6 (word 8191) 48 *)
  w 0xcb0200c7;         (* arm_SUB X7 X6 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9121002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9431022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&48))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9131002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9441022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9141002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9451022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9151002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9461022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9161002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9471022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa9171002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9481022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&128))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9181002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9491022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&144))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9191002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94a1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&160))) *)
  w 0xcb0200c6;         (* arm_SUB X6 X6 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa91a1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94b1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&176))) *)
  w 0xcb0200a6;         (* arm_SUB X6 X5 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a5;         (* arm_SUB X5 X5 X4 *)
  w 0x9a8410a4;         (* arm_CSEL X4 X5 X4 Condition_NE *)
  w 0xa91b1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa94c1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa91c1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa94d1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa91d1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa94e1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa91e1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94f0821;         (* arm_LDP X1 X2 X1 (Immediate_Offset (iword (&240))) *)
  w 0xa91f0801;         (* arm_STP X1 X2 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0xa9401022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xd29fffc5;         (* arm_MOV X5 (rvalue (word 65534)) *)
  w 0xf2a3ffe5;         (* arm_MOVK X5 (word 8191) 16 *)
  w 0xf2dfffc5;         (* arm_MOVK X5 (word 65534) 32 *)
  w 0xf2e3ffe5;         (* arm_MOVK X5 (word 8191) 48 *)
  w 0xcb0200a6;         (* arm_SUB X6 X5 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa9101002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9411022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&16))) *)
  w 0xcb0200a6;         (* arm_SUB X6 X5 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa9111002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9421022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&32))) *)
  w 0xd29fff86;         (* arm_MOV X6 (rvalue (word 65532)) *)
  w 0xf2a3ffe6;         (* arm_MOVK X6 (word 8191) 16 *)
  w 0xf2dfffc6;         (* arm_MOVK X6 (word 65534) 32 *)
  w 0xf2e3ffe6;         (* arm_MOVK X6 (word 8191) 48 *)
  w 0xcb0200c7;         (* arm_SUB X7 X6 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9121002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9431022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&48))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9131002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9441022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9141002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9451022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9151002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9461022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9161002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9471022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa9171002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9481022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&128))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9181002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9491022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&144))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb0400a7;         (* arm_SUB X7 X5 X4 *)
  w 0x9a8410e4;         (* arm_CSEL X4 X7 X4 Condition_NE *)
  w 0xa9191002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94a1022;         (* arm_LDP X2 X4 X1 (Immediate_Offset (iword (&160))) *)
  w 0xcb0200c6;         (* arm_SUB X6 X6 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0x9a8410c4;         (* arm_CSEL X4 X6 X4 Condition_NE *)
  w 0xa91a1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94b0821;         (* arm_LDP X1 X2 X1 (Immediate_Offset (iword (&176))) *)
  w 0xcb0100a4;         (* arm_SUB X4 X5 X1 *)
  w 0x9a811081;         (* arm_CSEL X1 X4 X1 Condition_NE *)
  w 0xcb0200a4;         (* arm_SUB X4 X5 X2 *)
  w 0x9a821082;         (* arm_CSEL X2 X4 X2 Condition_NE *)
  w 0xa91b0801;         (* arm_STP X1 X2 X0 (Immediate_Offset (iword (&432))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10403ff;         (* arm_SUB SP SP (rvalue (word 256)) *)
  w 0xaa0003f4;         (* arm_MOV X20 X0 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0x92c0002b;         (* arm_MOVN X11 (word 1) 32 *)
  w 0xa9002bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9037fea;         (* arm_STP X10 XZR SP (Immediate_Offset (iword (&48))) *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xeb0a004c;         (* arm_SUBS X12 X2 X10 *)
  w 0xfa0a006d;         (* arm_SBCS X13 X3 X10 *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa0a008e;         (* arm_SBCS X14 X4 X10 *)
  w 0xfa0b00af;         (* arm_SBCS X15 X5 X11 *)
  w 0xa9421c26;         (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  w 0xfa0a00d0;         (* arm_SBCS X16 X6 X10 *)
  w 0xfa0a00f1;         (* arm_SBCS X17 X7 X10 *)
  w 0xf9401828;         (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  w 0xfa0a0109;         (* arm_SBCS X9 X8 X10 *)
  w 0x9a8c3042;         (* arm_CSEL X2 X2 X12 Condition_CC *)
  w 0x9a8d3063;         (* arm_CSEL X3 X3 X13 Condition_CC *)
  w 0x9a8e3084;         (* arm_CSEL X4 X4 X14 Condition_CC *)
  w 0x9a8f30a5;         (* arm_CSEL X5 X5 X15 Condition_CC *)
  w 0x9a9030c6;         (* arm_CSEL X6 X6 X16 Condition_CC *)
  w 0x9a9130e7;         (* arm_CSEL X7 X7 X17 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xa9040fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9061fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fe8;         (* arm_STP X8 XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xa9097fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  w 0xf9005bff;         (* arm_STR XZR SP (Immediate_Offset (word 176)) *)
  w 0xd2a0800a;         (* arm_MOVZ X10 (word 1024) 16 *)
  w 0xa90c2bff;         (* arm_STP XZR X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&224))) *)
  w 0xf9007bff;         (* arm_STR XZR SP (Immediate_Offset (word 240)) *)
  w 0xd2800255;         (* arm_MOV X21 (rvalue (word 18)) *)
  w 0xd2800036;         (* arm_MOV X22 (rvalue (word 1)) *)
  w 0x140001c3;         (* arm_B (word 1804) *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0x8a100180;         (* arm_AND X0 X12 X16 *)
  w 0x8a1101a1;         (* arm_AND X1 X13 X17 *)
  w 0x8b010013;         (* arm_ADD X19 X0 X1 *)
  w 0xf94003e7;         (* arm_LDR X7 SP (Immediate_Offset (word 0)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94023e8;         (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94007e7;         (* arm_LDR X7 SP (Immediate_Offset (word 8)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94027e8;         (* arm_LDR X8 SP (Immediate_Offset (word 72)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90003e4;         (* arm_STR X4 SP (Immediate_Offset (word 0)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf90023e5;         (* arm_STR X5 SP (Immediate_Offset (word 64)) *)
  w 0xf9400be7;         (* arm_LDR X7 SP (Immediate_Offset (word 16)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9402be8;         (* arm_LDR X8 SP (Immediate_Offset (word 80)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf90007e2;         (* arm_STR X2 SP (Immediate_Offset (word 8)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf90027e3;         (* arm_STR X3 SP (Immediate_Offset (word 72)) *)
  w 0xf9400fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 24)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9402fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 88)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf9000be6;         (* arm_STR X6 SP (Immediate_Offset (word 16)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf9002be4;         (* arm_STR X4 SP (Immediate_Offset (word 80)) *)
  w 0xf94013e7;         (* arm_LDR X7 SP (Immediate_Offset (word 32)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94033e8;         (* arm_LDR X8 SP (Immediate_Offset (word 96)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf9000fe5;         (* arm_STR X5 SP (Immediate_Offset (word 24)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf9002fe2;         (* arm_STR X2 SP (Immediate_Offset (word 88)) *)
  w 0xf94017e7;         (* arm_LDR X7 SP (Immediate_Offset (word 40)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94037e8;         (* arm_LDR X8 SP (Immediate_Offset (word 104)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf90013e3;         (* arm_STR X3 SP (Immediate_Offset (word 32)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf90033e6;         (* arm_STR X6 SP (Immediate_Offset (word 96)) *)
  w 0xf9401be7;         (* arm_LDR X7 SP (Immediate_Offset (word 48)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0xf9401ff7;         (* arm_LDR X23 SP (Immediate_Offset (word 56)) *)
  w 0xca0e02e6;         (* arm_EOR X6 X23 X14 *)
  w 0x8a0a00c6;         (* arm_AND X6 X6 X10 *)
  w 0xcb0603e6;         (* arm_NEG X6 X6 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9403be8;         (* arm_LDR X8 SP (Immediate_Offset (word 112)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0xf9403ff8;         (* arm_LDR X24 SP (Immediate_Offset (word 120)) *)
  w 0xca0f0300;         (* arm_EOR X0 X24 X15 *)
  w 0x8a0b0000;         (* arm_AND X0 X0 X11 *)
  w 0xcb0000c6;         (* arm_SUB X6 X6 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90017e4;         (* arm_STR X4 SP (Immediate_Offset (word 40)) *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf9001be2;         (* arm_STR X2 SP (Immediate_Offset (word 48)) *)
  w 0x937bfcc6;         (* arm_ASR X6 X6 59 *)
  w 0xf9001fe6;         (* arm_STR X6 SP (Immediate_Offset (word 56)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0xca1002e4;         (* arm_EOR X4 X23 X16 *)
  w 0x8a0c0084;         (* arm_AND X4 X4 X12 *)
  w 0xcb0403e4;         (* arm_NEG X4 X4 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0xca110300;         (* arm_EOR X0 X24 X17 *)
  w 0x8a0d0000;         (* arm_AND X0 X0 X13 *)
  w 0xcb000084;         (* arm_SUB X4 X4 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf90037e5;         (* arm_STR X5 SP (Immediate_Offset (word 104)) *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf9003be3;         (* arm_STR X3 SP (Immediate_Offset (word 112)) *)
  w 0x937bfc84;         (* arm_ASR X4 X4 59 *)
  w 0xf9003fe4;         (* arm_STR X4 SP (Immediate_Offset (word 120)) *)
  w 0xf94043e7;         (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94063e8;         (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90043e4;         (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90063e5;         (* arm_STR X5 SP (Immediate_Offset (word 192)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94047e7;         (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94067e8;         (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90047e2;         (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90067e3;         (* arm_STR X3 SP (Immediate_Offset (word 200)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9406be8;         (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf9004be6;         (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9006be4;         (* arm_STR X4 SP (Immediate_Offset (word 208)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf9004fe5;         (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9006fe2;         (* arm_STR X2 SP (Immediate_Offset (word 216)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90053e3;         (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90073e6;         (* arm_STR X6 SP (Immediate_Offset (word 224)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90057e4;         (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90077e5;         (* arm_STR X5 SP (Immediate_Offset (word 232)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf9405be7;         (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c6;         (* arm_AND X6 X14 X10 *)
  w 0xcb0603e6;         (* arm_NEG X6 X6 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9407be8;         (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb0000c6;         (* arm_SUB X6 X6 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9005be2;         (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9005fe6;         (* arm_STR X6 SP (Immediate_Offset (word 184)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x8a0c0204;         (* arm_AND X4 X16 X12 *)
  w 0xcb0403e4;         (* arm_NEG X4 X4 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x8a0d0220;         (* arm_AND X0 X17 X13 *)
  w 0xcb000084;         (* arm_SUB X4 X4 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf9007be3;         (* arm_STR X3 SP (Immediate_Offset (word 240)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf9007fe4;         (* arm_STR X4 SP (Immediate_Offset (word 248)) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9490fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&176))) *)
  w 0x937ffce8;         (* arm_ASR X8 X7 63 *)
  w 0xd360fc09;         (* arm_LSR X9 X0 32 *)
  w 0xeb008063;         (* arm_SUBS X3 X3 (Shiftedreg X0 LSL 32) *)
  w 0xfa090084;         (* arm_SBCS X4 X4 X9 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xab0000e7;         (* arm_ADDS X7 X7 X0 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x937ffd09;         (* arm_ASR X9 X8 63 *)
  w 0x8b08812a;         (* arm_ADD X10 X9 (Shiftedreg X8 LSL 32) *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba0a0084;         (* arm_ADCS X4 X4 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9080be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xf9005be7;         (* arm_STR X7 SP (Immediate_Offset (word 176)) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&240))) *)
  w 0x937ffce8;         (* arm_ASR X8 X7 63 *)
  w 0xd360fc09;         (* arm_LSR X9 X0 32 *)
  w 0xeb008063;         (* arm_SUBS X3 X3 (Shiftedreg X0 LSL 32) *)
  w 0xfa090084;         (* arm_SBCS X4 X4 X9 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xda1f0108;         (* arm_SBC X8 X8 XZR *)
  w 0xab0000e7;         (* arm_ADDS X7 X7 X0 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x937ffd09;         (* arm_ASR X9 X8 63 *)
  w 0x8b08812a;         (* arm_ADD X10 X9 (Shiftedreg X8 LSL 32) *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba0a0084;         (* arm_ADCS X4 X4 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa90c0be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xf9007be7;         (* arm_STR X7 SP (Immediate_Offset (word 240)) *)
  w 0xaa1603e1;         (* arm_MOV X1 X22 *)
  w 0xf94003e2;         (* arm_LDR X2 SP (Immediate_Offset (word 0)) *)
  w 0xf94023e3;         (* arm_LDR X3 SP (Immediate_Offset (word 64)) *)
  w 0x9341fc21;         (* arm_ASR X1 X1 1 *)
  w 0xd2a00111;         (* arm_MOVZ X17 (word 8) 16 *)
  w 0x8b115631;         (* arm_ADD X17 X17 (Shiftedreg X17 LSL 21) *)
  w 0xd3414c44;         (* arm_UBFM X4 X2 1 19 *)
  w 0xb2585c84;         (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  w 0x91420088;         (* arm_ADD X8 X4 (rvalue (word 524288)) *)
  w 0x9354a108;         (* arm_SBFM X8 X8 20 40 *)
  w 0x8b110089;         (* arm_ADD X9 X4 X17 *)
  w 0x9369fd29;         (* arm_ASR X9 X9 41 *)
  w 0x914400aa;         (* arm_ADD X10 X5 (rvalue (word 1048576)) *)
  w 0x9355a54a;         (* arm_SBFM X10 X10 21 41 *)
  w 0x8b1104ab;         (* arm_ADD X11 X5 (Shiftedreg X17 LSL 1) *)
  w 0x936afd6b;         (* arm_ASR X11 X11 42 *)
  w 0x9b027d06;         (* arm_MUL X6 X8 X2 *)
  w 0x9b037d27;         (* arm_MUL X7 X9 X3 *)
  w 0x9b027d42;         (* arm_MUL X2 X10 X2 *)
  w 0x9b037d63;         (* arm_MUL X3 X11 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0xd3414c44;         (* arm_UBFM X4 X2 1 19 *)
  w 0xb2585c84;         (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  w 0x9142008c;         (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  w 0x9354a18c;         (* arm_SBFM X12 X12 20 40 *)
  w 0x8b11008d;         (* arm_ADD X13 X4 X17 *)
  w 0x9369fdad;         (* arm_ASR X13 X13 41 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9355a5ce;         (* arm_SBFM X14 X14 21 41 *)
  w 0x8b1104af;         (* arm_ADD X15 X5 (Shiftedreg X17 LSL 1) *)
  w 0x936afdef;         (* arm_ASR X15 X15 42 *)
  w 0x9b027d86;         (* arm_MUL X6 X12 X2 *)
  w 0x9b037da7;         (* arm_MUL X7 X13 X3 *)
  w 0x9b027dc2;         (* arm_MUL X2 X14 X2 *)
  w 0x9b037de3;         (* arm_MUL X3 X15 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0xd3414c44;         (* arm_UBFM X4 X2 1 19 *)
  w 0xb2585c84;         (* arm_ORR X4 X4 (rvalue (word 18446742974197923840)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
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
  w 0x9b087d82;         (* arm_MUL X2 X12 X8 *)
  w 0x9b097d83;         (* arm_MUL X3 X12 X9 *)
  w 0x9b087dc6;         (* arm_MUL X6 X14 X8 *)
  w 0x9b097dc7;         (* arm_MUL X7 X14 X9 *)
  w 0x9b0a09a8;         (* arm_MADD X8 X13 X10 X2 *)
  w 0x9b0b0da9;         (* arm_MADD X9 X13 X11 X3 *)
  w 0x9b0a19f0;         (* arm_MADD X16 X15 X10 X6 *)
  w 0x9b0b1df1;         (* arm_MADD X17 X15 X11 X7 *)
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
  w 0x9142008c;         (* arm_ADD X12 X4 (rvalue (word 524288)) *)
  w 0x9355a58c;         (* arm_SBFM X12 X12 21 41 *)
  w 0xd2a0010f;         (* arm_MOVZ X15 (word 8) 16 *)
  w 0x8b0f55ef;         (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  w 0x8b0f008d;         (* arm_ADD X13 X4 X15 *)
  w 0x936afdad;         (* arm_ASR X13 X13 42 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9356a9ce;         (* arm_SBFM X14 X14 22 42 *)
  w 0x8b0f04af;         (* arm_ADD X15 X5 (Shiftedreg X15 LSL 1) *)
  w 0x936bfdef;         (* arm_ASR X15 X15 43 *)
  w 0x9b08fd82;         (* arm_MNEG X2 X12 X8 *)
  w 0x9b09fd83;         (* arm_MNEG X3 X12 X9 *)
  w 0x9b08fdc4;         (* arm_MNEG X4 X14 X8 *)
  w 0x9b09fdc5;         (* arm_MNEG X5 X14 X9 *)
  w 0x9b1089aa;         (* arm_MSUB X10 X13 X16 X2 *)
  w 0x9b118dab;         (* arm_MSUB X11 X13 X17 X3 *)
  w 0x9b1091ec;         (* arm_MSUB X12 X15 X16 X4 *)
  w 0x9b1195ed;         (* arm_MSUB X13 X15 X17 X5 *)
  w 0x9a010021;         (* arm_ADC X1 X1 X1 *)
  w 0xaa0103f6;         (* arm_MOV X22 X1 *)
  w 0xf10006b5;         (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  w 0x54ff7b81;         (* arm_BNE (word 2092912) *)
  w 0xf94003e0;         (* arm_LDR X0 SP (Immediate_Offset (word 0)) *)
  w 0xf94023e1;         (* arm_LDR X1 SP (Immediate_Offset (word 64)) *)
  w 0x9b0a7c00;         (* arm_MUL X0 X0 X10 *)
  w 0x9b0b0021;         (* arm_MADD X1 X1 X11 X0 *)
  w 0x937ffc20;         (* arm_ASR X0 X1 63 *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xca0001ce;         (* arm_EOR X14 X14 X0 *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xca0001ef;         (* arm_EOR X15 X15 X0 *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xca000210;         (* arm_EOR X16 X16 X0 *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0xca000231;         (* arm_EOR X17 X17 X0 *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0xf94043e7;         (* arm_LDR X7 SP (Immediate_Offset (word 128)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94063e8;         (* arm_LDR X8 SP (Immediate_Offset (word 192)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90043e4;         (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94047e7;         (* arm_LDR X7 SP (Immediate_Offset (word 136)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94067e8;         (* arm_LDR X8 SP (Immediate_Offset (word 200)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90047e2;         (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9406be8;         (* arm_LDR X8 SP (Immediate_Offset (word 208)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf9004be6;         (* arm_STR X6 SP (Immediate_Offset (word 144)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf9004fe5;         (* arm_STR X5 SP (Immediate_Offset (word 152)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90053e3;         (* arm_STR X3 SP (Immediate_Offset (word 160)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90057e4;         (* arm_STR X4 SP (Immediate_Offset (word 168)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9405be7;         (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c6;         (* arm_AND X6 X14 X10 *)
  w 0xcb0603e6;         (* arm_NEG X6 X6 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9407be8;         (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb0000c6;         (* arm_SUB X6 X6 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9005be2;         (* arm_STR X2 SP (Immediate_Offset (word 176)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9005fe6;         (* arm_STR X6 SP (Immediate_Offset (word 184)) *)
  w 0xa94803ea;         (* arm_LDP X10 X0 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9490be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0x937ffcc7;         (* arm_ASR X7 X6 63 *)
  w 0xd360fd48;         (* arm_LSR X8 X10 32 *)
  w 0xeb0a8042;         (* arm_SUBS X2 X2 (Shiftedreg X10 LSL 32) *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0xfa1f0084;         (* arm_SBCS X4 X4 XZR *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xda1f00e7;         (* arm_SBC X7 X7 XZR *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x937ffce8;         (* arm_ASR X8 X7 63 *)
  w 0x8b078109;         (* arm_ADD X9 X8 (Shiftedreg X7 LSL 32) *)
  w 0xab070000;         (* arm_ADDS X0 X0 X7 *)
  w 0xba080021;         (* arm_ADCS X1 X1 X8 *)
  w 0xba080042;         (* arm_ADCS X2 X2 X8 *)
  w 0xba090063;         (* arm_ADCS X3 X3 X9 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0x92c0002b;         (* arm_MOVN X11 (word 1) 32 *)
  w 0xeb0a000c;         (* arm_SUBS X12 X0 X10 *)
  w 0xfa0a002d;         (* arm_SBCS X13 X1 X10 *)
  w 0xfa0a004e;         (* arm_SBCS X14 X2 X10 *)
  w 0xfa0b006f;         (* arm_SBCS X15 X3 X11 *)
  w 0xfa0a0090;         (* arm_SBCS X16 X4 X10 *)
  w 0xfa0a00b1;         (* arm_SBCS X17 X5 X10 *)
  w 0xfa0a00c9;         (* arm_SBCS X9 X6 X10 *)
  w 0x9a8c3000;         (* arm_CSEL X0 X0 X12 Condition_CC *)
  w 0x9a8d3021;         (* arm_CSEL X1 X1 X13 Condition_CC *)
  w 0x9a8e3042;         (* arm_CSEL X2 X2 X14 Condition_CC *)
  w 0x9a8f3063;         (* arm_CSEL X3 X3 X15 Condition_CC *)
  w 0x9a903084;         (* arm_CSEL X4 X4 X16 Condition_CC *)
  w 0x9a9130a5;         (* arm_CSEL X5 X5 X17 Condition_CC *)
  w 0x9a8930c6;         (* arm_CSEL X6 X6 X9 Condition_CC *)
  w 0xa9000680;         (* arm_STP X0 X1 X20 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e82;         (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&16))) *)
  w 0xa9021684;         (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&32))) *)
  w 0xf9001a86;         (* arm_STR X6 X20 (Immediate_Offset (word 48)) *)
  w 0x910403ff;         (* arm_ADD SP SP (rvalue (word 256)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let edwards448_scalarmuldouble_VARIABLE_TIME_table_data =
  last edwards448_scalarmuldouble_VARIABLE_TIME_const_data_list;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_EXEC =
  ARM_MK_EXEC_RULE edwards448_scalarmuldouble_VARIABLE_TIME_mc;;

let d28_x = EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Layout. After the prologue (saving X19..X30 and D8..D15 in 160 bytes,     *)
(* then reserving 4080 bytes) SP = stackpointer + 304 in the statements      *)
(* below, where the frame, relative to stackpointer, has                     *)
(*                                                                           *)
(*   304   scratch of the point operations (256 bytes)                       *)
(*   560   the product of pmul (8 words)                                     *)
(*   816   (= X0) the accumulator X, Y, Z, T at X0, ..., X0 + 192 and        *)
(*         the selected entry SX, SY, SK, SZ at X0 + 256, ..., X0 + 448      *)
(*         (8 words each, word j holding the radix-2^28 limbs 2 j and        *)
(*         2 j + 1 in its halves)                                            *)
(*   1328  the point pointer, 1336 the table address, 1344 the digit         *)
(*         index, 1400 the result pointer, 1424 Z as 7 words and then        *)
(*         its inverse                                                       *)
(*   1488  more scratch of the point operations (960 bytes)                  *)
(*   2448  the 449 digits of the width-4 wNAF of n (bytes)                   *)
(*   2904  the 449 digits of the width-8 wNAF of m                           *)
(*   3360  the table of P, 3 P, 5 P, 7 P, entries X, Y, K = d * T, Z of      *)
(*         256 bytes (first the 8-word copies of n and m for the recoding)   *)
(*                                                                           *)
(* with the 304 bytes below SP used by the inverse. The main code (0x0 ..    *)
(* 0x1574: the copies of the scalars and their recoding 0x2c .. 0x9c, the    *)
(* table of P 0xac .. 0x710, the main loop 0x710 .. 0x7d4, the conversion    *)
(* to affine 0x7d4 .. 0x1544) is followed by the local subroutines recode    *)
(* (0x1574), dbl (0x15e0), add (0x2a18), madd (0x46ec), pmul (0x5ecc, the    *)
(* product of two field elements), selp (0x6430, the selection of a          *)
(* P-table entry), selb (0x6558, of a B-table entry) and a copy of           *)
(* bignum_inv_p448 (0x6660).                                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pieces of the code proved separately, as byte lists taken from the    *)
(* object file (ARM_SUBROUTINE_SIM_TAC checks that they are the bytes of the *)
(* code at the offsets where they are used): the load of the input point,    *)
(* the copies into the table of P, the conversions at the end and the local  *)
(* subroutines.                                                              *)
(* ------------------------------------------------------------------------- *)

let d28_text,_,_ =
  load_elf_arm
    (load_file "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME.o");;

let d28_piece p off len =
  define_word_list ("edwards448_scalarmuldouble_VARIABLE_TIME_" ^ p ^ "_mc")
    (term_of_bytes (Bytes.sub d28_text off len));;

let d28_loadpt_mc = d28_piece "loadpt" 0xac 392;;
let d28_kt_to_t_mc = d28_piece "kt_to_t" 0x240 32;;
let d28_sel_from_acc_mc = d28_piece "sel_from_acc" 0x308 128;;
let d28_to56_mc = d28_piece "to56" 0x7d4 384;;
let d28_tozinv_mc = d28_piece "tozinv" 0x954 176;;
let d28_final_mc = d28_piece "final" 0xa14 2864;;
let d28_recode_mc = d28_piece "recode" 0x1574 108;;
let d28_dbl_mc = d28_piece "dbl" 0x15e0 5176;;
let d28_add_mc = d28_piece "add" 0x2a18 7380;;
let d28_madd_mc = d28_piece "madd" 0x46ec 6112;;
let d28_pmul_mc = d28_piece "pmul" 0x5ecc 1380;;
let d28_selp_mc = d28_piece "selp" 0x6430 296;;
let d28_selb_mc = d28_piece "selb" 0x6558 264;;

let d28_entry_mcs =
  map (fun (i,off,len) ->
         d28_piece ("entry" ^ string_of_int i) off len)
    [0,0x270,132; 1,0x550,136; 2,0x5ec,136; 3,0x688,136];;

let D28_LOADPT_EXEC = ARM_MK_EXEC_RULE d28_loadpt_mc;;
let D28_KT_TO_T_EXEC = ARM_MK_EXEC_RULE d28_kt_to_t_mc;;
let D28_SEL_FROM_ACC_EXEC = ARM_MK_EXEC_RULE d28_sel_from_acc_mc;;
let D28_TO56_EXEC = ARM_MK_EXEC_RULE d28_to56_mc;;
let D28_TOZINV_EXEC = ARM_MK_EXEC_RULE d28_tozinv_mc;;
let D28_FINAL_EXEC = ARM_MK_EXEC_RULE d28_final_mc;;
let D28_RECODE_EXEC = ARM_MK_EXEC_RULE d28_recode_mc;;
let D28_DBL_EXEC = ARM_MK_EXEC_RULE d28_dbl_mc;;
let D28_ADD_EXEC = ARM_MK_EXEC_RULE d28_add_mc;;
let D28_MADD_EXEC = ARM_MK_EXEC_RULE d28_madd_mc;;
let D28_PMUL_EXEC = ARM_MK_EXEC_RULE d28_pmul_mc;;
let D28_SELP_EXEC = ARM_MK_EXEC_RULE d28_selp_mc;;
let D28_SELB_EXEC = ARM_MK_EXEC_RULE d28_selb_mc;;
let D28_ENTRY_EXECS = map ARM_MK_EXEC_RULE d28_entry_mcs;;

(* ------------------------------------------------------------------------- *)
(* The proof hints emitted by the code generator for the field arithmetic of *)
(* the subroutines dbl, add, madd and pmul and of the final multiplications. *)
(* ------------------------------------------------------------------------- *)

let d28_dbl_hints = [
  ("NM", 0, ["X0"], [0; 16], "");
  ("NM", 1, ["X0"], [32; 48], "");
  ("NM", 2, ["X0"], [64; 80], "");
  ("NM", 3, ["X0"], [96; 112], "");
  ("NH", 5, ["Q8"], [1; 0], "LIN");
  ("NH", 6, ["Q0"], [1; 1], "LIN");
  ("NH", 7, ["Q4"], [1; 2], "LIN");
  ("NH", 8, ["Q1"], [1; 3], "LIN");
  ("NH", 9, ["Q5"], [1; 4], "LIN");
  ("NH", 10, ["Q2"], [1; 5], "LIN");
  ("NH", 11, ["Q6"], [1; 6], "LIN");
  ("NH", 12, ["Q3"], [1; 7], "LIN");
  ("NLIN28", 12, [], [1], "");
  ("NBEG", 12, [], [1; 1; 1], "");
  ("NCOL", 104, ["Q12"], [0], "");
  ("NCOL", 104, ["Q13"], [8], "");
  ("NCOL", 104, ["Q14"], [2], "");
  ("NCOL", 104, ["Q15"], [10], "");
  ("NCOL", 104, ["Q16"], [4], "");
  ("NCOL", 104, ["Q17"], [12], "");
  ("NCOL", 104, ["Q19"], [6], "");
  ("NCOL", 104, ["Q18"], [14], "");
  ("NCOL", 188, ["Q0"], [1], "");
  ("NCOL", 188, ["Q1"], [9], "");
  ("NCOL", 188, ["Q2"], [3], "");
  ("NCOL", 188, ["Q3"], [11], "");
  ("NCOL", 188, ["Q4"], [5], "");
  ("NCOL", 188, ["Q5"], [13], "");
  ("NCOL", 188, ["Q7"], [7], "");
  ("NCOL", 188, ["Q6"], [15], "");
  ("NCR", 192, ["Q9"], [0], "");
  ("NCR", 194, ["Q10"], [8], "");
  ("NCR", 196, ["Q0"], [1], "");
  ("NCR", 198, ["Q1"], [9], "");
  ("NCR", 200, ["Q11"], [2], "");
  ("NCR", 202, ["Q12"], [10], "");
  ("NCR", 204, ["Q2"], [3], "");
  ("NCR", 206, ["Q3"], [11], "");
  ("NCR", 208, ["Q13"], [4], "");
  ("NCR", 210, ["Q14"], [12], "");
  ("NCR", 212, ["Q4"], [5], "");
  ("NCR", 214, ["Q5"], [13], "");
  ("NCR", 216, ["Q15"], [6], "");
  ("NCR", 218, ["Q16"], [14], "");
  ("NCR", 222, ["Q7"], [7], "");
  ("NCR", 223, ["Q6"], [15], "");
  ("NCR", 225, ["Q9"], [0], "");
  ("NCR", 227, ["Q8"], [8], "");
  ("NEND", 227, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8"; "Q1";
                 "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [2], "");
  ("NS", 236, ["SP"], [0; 16], "");
  ("NS", 237, ["SP"], [32; 48], "");
  ("NS", 238, ["SP"], [64; 80], "");
  ("NS", 239, ["SP"], [96; 112], "");
  ("NM", 239, ["X0"], [0; 16], "");
  ("NM", 240, ["X0"], [32; 48], "");
  ("NM", 241, ["X0"], [64; 80], "");
  ("NM", 242, ["X0"], [96; 112], "");
  ("NM", 243, ["X0"], [128; 144], "");
  ("NM", 244, ["X0"], [160; 176], "");
  ("NH", 250, ["Q4"], [3; 0], "LIN");
  ("NH", 251, ["Q0"], [3; 1], "LIN");
  ("NH", 252, ["Q5"], [3; 2], "LIN");
  ("NH", 253, ["Q1"], [3; 3], "LIN");
  ("NH", 254, ["Q6"], [3; 4], "LIN");
  ("NH", 255, ["Q2"], [3; 5], "LIN");
  ("NH", 256, ["Q7"], [3; 6], "LIN");
  ("NH", 257, ["Q3"], [3; 7], "LIN");
  ("NLIN28", 257, [], [3], "");
  ("NBEG", 257, [], [3; 3; 1], "");
  ("NCOL", 349, ["Q12"], [0], "");
  ("NCOL", 349, ["Q13"], [8], "");
  ("NCOL", 349, ["Q14"], [2], "");
  ("NCOL", 349, ["Q15"], [10], "");
  ("NCOL", 349, ["Q16"], [4], "");
  ("NCOL", 349, ["Q17"], [12], "");
  ("NCOL", 349, ["Q19"], [6], "");
  ("NCOL", 349, ["Q18"], [14], "");
  ("NCOL", 433, ["Q0"], [1], "");
  ("NCOL", 433, ["Q1"], [9], "");
  ("NCOL", 433, ["Q2"], [3], "");
  ("NCOL", 433, ["Q3"], [11], "");
  ("NCOL", 433, ["Q4"], [5], "");
  ("NCOL", 433, ["Q5"], [13], "");
  ("NCOL", 433, ["Q7"], [7], "");
  ("NCOL", 433, ["Q6"], [15], "");
  ("NCR", 437, ["Q9"], [0], "");
  ("NCR", 439, ["Q10"], [8], "");
  ("NCR", 441, ["Q0"], [1], "");
  ("NCR", 443, ["Q1"], [9], "");
  ("NCR", 445, ["Q11"], [2], "");
  ("NCR", 447, ["Q12"], [10], "");
  ("NCR", 449, ["Q2"], [3], "");
  ("NCR", 451, ["Q3"], [11], "");
  ("NCR", 453, ["Q13"], [4], "");
  ("NCR", 455, ["Q14"], [12], "");
  ("NCR", 457, ["Q4"], [5], "");
  ("NCR", 459, ["Q5"], [13], "");
  ("NCR", 461, ["Q15"], [6], "");
  ("NCR", 463, ["Q16"], [14], "");
  ("NCR", 467, ["Q7"], [7], "");
  ("NCR", 468, ["Q6"], [15], "");
  ("NCR", 470, ["Q9"], [0], "");
  ("NCR", 472, ["Q8"], [8], "");
  ("NEND", 472, ["Q9"; "Q0"; "Q11"; "Q2"; "Q13"; "Q4"; "Q15"; "Q7"; "Q8"; "Q1";
                 "Q12"; "Q3"; "Q14"; "Q5"; "Q16"; "Q6"], [4], "");
  ("NM", 480, ["SP"], [0; 16], "");
  ("NM", 481, ["SP"], [32; 48], "");
  ("NM", 482, ["SP"], [64; 80], "");
  ("NM", 483, ["SP"], [96; 112], "");
  ("NH", 599, ["Q0"], [5; 0], "LIN");
  ("NH", 599, ["Q2"], [5; 1], "LIN");
  ("NH", 599, ["Q4"], [5; 2], "LIN");
  ("NH", 599, ["Q7"], [5; 3], "LIN");
  ("NH", 599, ["Q1"], [5; 4], "LIN");
  ("NH", 599, ["Q3"], [5; 5], "LIN");
  ("NH", 599, ["Q5"], [5; 6], "LIN");
  ("NH", 599, ["Q6"], [5; 7], "LIN");
  ("NLIN28", 599, [], [5], "");
  ("NS", 609, ["X4"], [-112; -96], "");
  ("NS", 610, ["X4"], [-80; -64], "");
  ("NS", 611, ["X4"], [-48; -32], "");
  ("NS", 612, ["X4"], [-16; 0], "");
  ("NS", 613, ["X4"], [32; 48], "");
  ("NS", 614, ["X4"], [64; 80], "");
  ("NS", 615, ["X4"], [112; 128], "");
  ("NS", 616, ["X4"], [144; 160], "");
  ("NH", 651, ["Q14"], [6; 0], "LIN");
  ("NH", 651, ["Q1"], [6; 1], "LIN");
  ("NH", 651, ["Q2"], [6; 2], "LIN");
  ("NH", 651, ["Q3"], [6; 3], "LIN");
  ("NH", 651, ["Q4"], [6; 4], "LIN");
  ("NH", 651, ["Q5"], [6; 5], "LIN");
  ("NH", 651, ["Q6"], [6; 6], "LIN");
  ("NH", 651, ["Q0"], [6; 7], "LIN");
  ("NLIN28", 651, [], [6], "");
  ("NS", 652, ["SP"], [128; 144], "");
  ("NS", 653, ["SP"], [160; 176], "");
  ("NS", 654, ["SP"], [192; 208], "");
  ("NS", 655, ["SP"], [224; 240], "");
  ("NKEEP", 655, [], [6; 5], "");
  ("NBEG", 655, [], [6; 5; 0], "");
  ("NM", 655, ["X4"], [-112], "");
  ("NM", 663, ["X4"], [-48], "");
  ("NM", 672, ["X4"], [0], "");
  ("NM", 681, ["X4"], [80], "");
  ("NM", 689, ["X4"], [-16], "");
  ("NM", 698, ["X4"], [64], "");
  ("NM", 704, ["X4"], [-32], "");
  ("NM", 713, ["X4"], [48], "");
  ("NM", 717, ["X4"], [32], "");
  ("NM", 719, ["X4"], [-96], "");
  ("NM", 725, ["X4"], [-80], "");
  ("NM", 729, ["X4"], [-64], "");
  ("NCOL", 732, ["Q7"], [0], "");
  ("NCOL", 733, ["Q12"], [2], "");
  ("NCOL", 734, ["Q13"], [4], "");
  ("NCOL", 735, ["Q15"], [6], "");
  ("NM", 735, ["X4"], [32], "");
  ("NM", 747, ["X4"], [160], "");
  ("NM", 755, ["X4"], [144], "");
  ("NM", 761, ["X4"], [128], "");
  ("NM", 765, ["X4"], [112], "");
  ("NM", 767, ["X4"], [48], "");
  ("NM", 773, ["X4"], [64], "");
  ("NM", 777, ["X4"], [80], "");
  ("NCOL", 780, ["Q8"], [8], "");
  ("NCOL", 781, ["Q9"], [10], "");
  ("NCOL", 782, ["Q10"], [12], "");
  ("NCOL", 783, ["Q11"], [14], "");
  ("NM", 783, ["X4"], [-104], "");
  ("NM", 791, ["X4"], [-40], "");
  ("NM", 800, ["X4"], [-120], "");
  ("NM", 805, ["X4"], [-56], "");
  ("NM", 811, ["X4"], [8], "");
  ("NM", 816, ["X4"], [88], "");
  ("NM", 820, ["X4"], [-8], "");
  ("NM", 829, ["X4"], [72], "");
  ("NM", 835, ["X4"], [-24], "");
  ("NM", 844, ["X4"], [56], "");
  ("NM", 848, ["X4"], [40], "");
  ("NM", 850, ["X4"], [-88], "");
  ("NM", 856, ["X4"], [-72], "");
  ("NCOL", 861, ["Q0"], [1], "");
  ("NCOL", 862, ["Q1"], [3], "");
  ("NCOL", 863, ["Q2"], [5], "");
  ("NCOL", 864, ["Q3"], [7], "");
  ("NM", 864, ["X4"], [40], "");
  ("NM", 872, ["X4"], [24], "");
  ("NM", 877, ["X4"], [168], "");
  ("NM", 881, ["X4"], [152], "");
  ("NM", 887, ["X4"], [136], "");
  ("NM", 891, ["X4"], [120], "");
  ("NM", 893, ["X4"], [56], "");
  ("NM", 899, ["X4"], [72], "");
  ("NM", 903, ["X4"], [88], "");
  ("NCOL", 906, ["Q4"], [9], "");
  ("NCOL", 907, ["Q5"], [11], "");
  ("NCOL", 908, ["Q6"], [13], "");
  ("NCOL", 909, ["Q14"], [15], "");
  ("NCR", 913, ["Q7"], [0], "");
  ("NCR", 915, ["Q8"], [8], "");
  ("NCR", 917, ["Q0"], [1], "");
  ("NCR", 919, ["Q4"], [9], "");
  ("NCR", 921, ["Q12"], [2], "");
  ("NCR", 923, ["Q9"], [10], "");
  ("NCR", 925, ["Q1"], [3], "");
  ("NCR", 927, ["Q5"], [11], "");
  ("NCR", 929, ["Q13"], [4], "");
  ("NCR", 931, ["Q10"], [12], "");
  ("NCR", 933, ["Q2"], [5], "");
  ("NCR", 935, ["Q6"], [13], "");
  ("NCR", 937, ["Q15"], [6], "");
  ("NCR", 939, ["Q11"], [14], "");
  ("NCR", 943, ["Q3"], [7], "");
  ("NCR", 944, ["Q14"], [15], "");
  ("NCR", 946, ["Q7"], [0], "");
  ("NCR", 948, ["Q8"], [8], "");
  ("NEND", 948, ["Q7"; "Q0"; "Q12"; "Q1"; "Q13"; "Q2"; "Q15"; "Q3"; "Q8"; "Q4";
                 "Q9"; "Q5"; "Q10"; "Q6"; "Q11"; "Q14"], [7], "");
  ("S32", 961, ["X0"], [128; 0; 16], "");
  ("S32", 962, ["X0"], [128; 32; 48], "");
  ("NOUT28", 962, [], [0; 0], "X");
  ("S32", 967, ["X0"], [128; 64; 80], "");
  ("S32", 968, ["X0"], [128; 96; 112], "");
  ("NOUT28", 968, [], [0; 64], "Y");
  ("NM", 968, ["SP"], [128; 144], "");
  ("NM", 969, ["SP"], [160; 176], "");
  ("NM", 970, ["SP"], [192; 208], "");
  ("NM", 971, ["SP"], [224; 240], "");
  ("NH", 973, ["Q0"], [8; 0], "LIN");
  ("NH", 974, ["Q1"], [8; 1], "LIN");
  ("NH", 975, ["Q2"], [8; 2], "LIN");
  ("NH", 976, ["Q3"], [8; 3], "LIN");
  ("NH", 977, ["Q4"], [8; 4], "LIN");
  ("NH", 978, ["Q5"], [8; 5], "LIN");
  ("NH", 979, ["Q6"], [8; 6], "LIN");
  ("NH", 980, ["Q7"], [8; 7], "LIN");
  ("NLIN28", 980, [], [8], "");
  ("NBEG", 980, [], [8; 5; 0], "");
  ("NM", 980, ["X4"], [-112], "");
  ("NM", 988, ["X4"], [-48], "");
  ("NM", 997, ["X4"], [0], "");
  ("NM", 1006, ["X4"], [80], "");
  ("NM", 1014, ["X4"], [-16], "");
  ("NM", 1023, ["X4"], [64], "");
  ("NM", 1029, ["X4"], [-32], "");
  ("NM", 1038, ["X4"], [48], "");
  ("NM", 1042, ["X4"], [32], "");
  ("NM", 1044, ["X4"], [-96], "");
  ("NM", 1050, ["X4"], [-80], "");
  ("NM", 1054, ["X4"], [-64], "");
  ("NCOL", 1057, ["Q8"], [0], "");
  ("NCOL", 1058, ["Q13"], [2], "");
  ("NCOL", 1059, ["Q14"], [4], "");
  ("NCOL", 1060, ["Q15"], [6], "");
  ("NM", 1060, ["X4"], [32], "");
  ("NM", 1072, ["X4"], [160], "");
  ("NM", 1080, ["X4"], [144], "");
  ("NM", 1086, ["X4"], [128], "");
  ("NM", 1090, ["X4"], [112], "");
  ("NM", 1092, ["X4"], [48], "");
  ("NM", 1098, ["X4"], [64], "");
  ("NM", 1102, ["X4"], [80], "");
  ("NCOL", 1105, ["Q9"], [8], "");
  ("NCOL", 1106, ["Q10"], [10], "");
  ("NCOL", 1107, ["Q11"], [12], "");
  ("NCOL", 1108, ["Q12"], [14], "");
  ("NM", 1108, ["X4"], [-104], "");
  ("NM", 1116, ["X4"], [-40], "");
  ("NM", 1125, ["X4"], [-120], "");
  ("NM", 1130, ["X4"], [-56], "");
  ("NM", 1136, ["X4"], [8], "");
  ("NM", 1141, ["X4"], [88], "");
  ("NM", 1145, ["X4"], [-8], "");
  ("NM", 1154, ["X4"], [72], "");
  ("NM", 1160, ["X4"], [-24], "");
  ("NM", 1169, ["X4"], [56], "");
  ("NM", 1173, ["X4"], [40], "");
  ("NM", 1175, ["X4"], [-88], "");
  ("NM", 1181, ["X4"], [-72], "");
  ("NCOL", 1186, ["Q0"], [1], "");
  ("NCOL", 1187, ["Q1"], [3], "");
  ("NCOL", 1188, ["Q2"], [5], "");
  ("NCOL", 1189, ["Q3"], [7], "");
  ("NM", 1189, ["X4"], [40], "");
  ("NM", 1197, ["X4"], [24], "");
  ("NM", 1202, ["X4"], [168], "");
  ("NM", 1206, ["X4"], [152], "");
  ("NM", 1212, ["X4"], [136], "");
  ("NM", 1216, ["X4"], [120], "");
  ("NM", 1218, ["X4"], [56], "");
  ("NM", 1224, ["X4"], [72], "");
  ("NM", 1228, ["X4"], [88], "");
  ("NCOL", 1231, ["Q4"], [9], "");
  ("NCOL", 1232, ["Q5"], [11], "");
  ("NCOL", 1233, ["Q6"], [13], "");
  ("NCOL", 1234, ["Q7"], [15], "");
  ("NCR", 1238, ["Q8"], [0], "");
  ("NCR", 1240, ["Q9"], [8], "");
  ("NCR", 1242, ["Q0"], [1], "");
  ("NCR", 1244, ["Q4"], [9], "");
  ("NCR", 1246, ["Q13"], [2], "");
  ("NCR", 1248, ["Q10"], [10], "");
  ("NCR", 1250, ["Q1"], [3], "");
  ("NCR", 1252, ["Q5"], [11], "");
  ("NCR", 1254, ["Q14"], [4], "");
  ("NCR", 1256, ["Q11"], [12], "");
  ("NCR", 1258, ["Q2"], [5], "");
  ("NCR", 1260, ["Q6"], [13], "");
  ("NCR", 1262, ["Q15"], [6], "");
  ("NCR", 1264, ["Q12"], [14], "");
  ("NCR", 1268, ["Q3"], [7], "");
  ("NCR", 1269, ["Q7"], [15], "");
  ("NCR", 1271, ["Q8"], [0], "");
  ("NCR", 1273, ["Q9"], [8], "");
  ("NEND", 1273, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [9], "");
  ("S32", 1286, ["X0"], [128; 128; 144], "");
  ("S32", 1287, ["X0"], [128; 160; 176], "");
  ("NOUT28", 1287, [], [0; 128], "Z");
  ("S32", 1292, ["X0"], [128; 192; 208], "");
  ("S32", 1293, ["X0"], [128; 224; 240], "");
  ("NOUT28", 1293, [], [0; 192], "T")
];;

let d28_add_hints = [
  ("NM", 0, ["X0"], [256; 272], "");
  ("NM", 1, ["X0"], [288; 304], "");
  ("NM", 2, ["X0"], [320; 336], "");
  ("NM", 3, ["X0"], [352; 368], "");
  ("NH", 5, ["Q8"], [10; 0], "LIN");
  ("NH", 6, ["Q0"], [10; 1], "LIN");
  ("NH", 7, ["Q4"], [10; 2], "LIN");
  ("NH", 8, ["Q1"], [10; 3], "LIN");
  ("NH", 9, ["Q5"], [10; 4], "LIN");
  ("NH", 10, ["Q2"], [10; 5], "LIN");
  ("NH", 11, ["Q6"], [10; 6], "LIN");
  ("NH", 12, ["Q3"], [10; 7], "LIN");
  ("NLIN28", 12, [], [10], "");
  ("NS", 22, ["X4"], [-112; -96], "");
  ("NS", 23, ["X4"], [-80; -64], "");
  ("NS", 24, ["X4"], [-48; -32], "");
  ("NS", 25, ["X4"], [-16; 0], "");
  ("NS", 26, ["X4"], [32; 48], "");
  ("NS", 27, ["X4"], [64; 80], "");
  ("NS", 28, ["X4"], [112; 128], "");
  ("NS", 29, ["X4"], [144; 160], "");
  ("NM", 29, ["X0"], [384; 400], "");
  ("NM", 30, ["X0"], [416; 432], "");
  ("NM", 31, ["X0"], [448; 464], "");
  ("NM", 32, ["X0"], [480; 496], "");
  ("NH", 34, ["Q8"], [11; 0], "LIN");
  ("NH", 35, ["Q0"], [11; 1], "LIN");
  ("NH", 36, ["Q4"], [11; 2], "LIN");
  ("NH", 37, ["Q1"], [11; 3], "LIN");
  ("NH", 38, ["Q5"], [11; 4], "LIN");
  ("NH", 39, ["Q2"], [11; 5], "LIN");
  ("NH", 40, ["Q6"], [11; 6], "LIN");
  ("NH", 41, ["Q3"], [11; 7], "LIN");
  ("NLIN28", 41, [], [11], "");
  ("NS", 51, ["X5"], [-112; -96], "");
  ("NS", 52, ["X5"], [-80; -64], "");
  ("NS", 53, ["X5"], [-48; -32], "");
  ("NS", 54, ["X5"], [-16; 0], "");
  ("NS", 55, ["X5"], [32; 48], "");
  ("NS", 56, ["X5"], [64; 80], "");
  ("NS", 57, ["X5"], [112; 128], "");
  ("NS", 58, ["X5"], [144; 160], "");
  ("NM", 58, ["X0"], [0; 16], "");
  ("NM", 59, ["X0"], [32; 48], "");
  ("NM", 60, ["X0"], [64; 80], "");
  ("NM", 61, ["X0"], [96; 112], "");
  ("NKEEP", 62, [], [10], "");
  ("NH", 63, ["Q8"], [12; 0], "LIN");
  ("NH", 64, ["Q0"], [12; 1], "LIN");
  ("NH", 65, ["Q4"], [12; 2], "LIN");
  ("NH", 66, ["Q1"], [12; 3], "LIN");
  ("NH", 67, ["Q5"], [12; 4], "LIN");
  ("NH", 68, ["Q2"], [12; 5], "LIN");
  ("NH", 69, ["Q6"], [12; 6], "LIN");
  ("NH", 70, ["Q3"], [12; 7], "LIN");
  ("NLIN28", 70, [], [12], "");
  ("NBEG", 70, [], [12; 10; 0], "");
  ("NM", 70, ["X4"], [-112], "");
  ("NM", 78, ["X4"], [-48], "");
  ("NM", 87, ["X4"], [0], "");
  ("NM", 96, ["X4"], [80], "");
  ("NM", 104, ["X4"], [-16], "");
  ("NM", 113, ["X4"], [64], "");
  ("NM", 119, ["X4"], [-32], "");
  ("NM", 128, ["X4"], [48], "");
  ("NM", 132, ["X4"], [32], "");
  ("NM", 134, ["X4"], [-96], "");
  ("NM", 140, ["X4"], [-80], "");
  ("NM", 144, ["X4"], [-64], "");
  ("NCOL", 147, ["Q7"], [0], "");
  ("NCOL", 148, ["Q13"], [2], "");
  ("NCOL", 149, ["Q14"], [4], "");
  ("NCOL", 150, ["Q15"], [6], "");
  ("NM", 150, ["X4"], [32], "");
  ("NM", 162, ["X4"], [160], "");
  ("NM", 170, ["X4"], [144], "");
  ("NM", 176, ["X4"], [128], "");
  ("NM", 180, ["X4"], [112], "");
  ("NM", 182, ["X4"], [48], "");
  ("NM", 188, ["X4"], [64], "");
  ("NM", 192, ["X4"], [80], "");
  ("NCOL", 195, ["Q9"], [8], "");
  ("NCOL", 196, ["Q10"], [10], "");
  ("NCOL", 197, ["Q11"], [12], "");
  ("NCOL", 198, ["Q12"], [14], "");
  ("NM", 198, ["X4"], [-104], "");
  ("NM", 206, ["X4"], [-40], "");
  ("NM", 215, ["X4"], [-120], "");
  ("NM", 220, ["X4"], [-56], "");
  ("NM", 226, ["X4"], [8], "");
  ("NM", 231, ["X4"], [88], "");
  ("NM", 235, ["X4"], [-8], "");
  ("NM", 244, ["X4"], [72], "");
  ("NM", 250, ["X4"], [-24], "");
  ("NM", 259, ["X4"], [56], "");
  ("NM", 263, ["X4"], [40], "");
  ("NM", 265, ["X4"], [-88], "");
  ("NM", 271, ["X4"], [-72], "");
  ("NCOL", 276, ["Q0"], [1], "");
  ("NCOL", 277, ["Q1"], [3], "");
  ("NCOL", 278, ["Q2"], [5], "");
  ("NCOL", 279, ["Q3"], [7], "");
  ("NM", 279, ["X4"], [40], "");
  ("NM", 287, ["X4"], [24], "");
  ("NM", 292, ["X4"], [168], "");
  ("NM", 296, ["X4"], [152], "");
  ("NM", 302, ["X4"], [136], "");
  ("NM", 306, ["X4"], [120], "");
  ("NM", 308, ["X4"], [56], "");
  ("NM", 314, ["X4"], [72], "");
  ("NM", 318, ["X4"], [88], "");
  ("NCOL", 321, ["Q4"], [9], "");
  ("NCOL", 322, ["Q5"], [11], "");
  ("NCOL", 323, ["Q6"], [13], "");
  ("NCOL", 324, ["Q8"], [15], "");
  ("NCR", 328, ["Q7"], [0], "");
  ("NCR", 330, ["Q9"], [8], "");
  ("NCR", 332, ["Q0"], [1], "");
  ("NCR", 334, ["Q4"], [9], "");
  ("NCR", 336, ["Q13"], [2], "");
  ("NCR", 338, ["Q10"], [10], "");
  ("NCR", 340, ["Q1"], [3], "");
  ("NCR", 342, ["Q5"], [11], "");
  ("NCR", 344, ["Q14"], [4], "");
  ("NCR", 346, ["Q11"], [12], "");
  ("NCR", 348, ["Q2"], [5], "");
  ("NCR", 350, ["Q6"], [13], "");
  ("NCR", 352, ["Q15"], [6], "");
  ("NCR", 354, ["Q12"], [14], "");
  ("NCR", 358, ["Q3"], [7], "");
  ("NCR", 359, ["Q8"], [15], "");
  ("NCR", 361, ["Q7"], [0], "");
  ("NCR", 363, ["Q9"], [8], "");
  ("NEND", 363, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [13], "");
  ("NS", 372, ["SP"], [0; 16], "");
  ("NS", 373, ["SP"], [32; 48], "");
  ("NS", 374, ["SP"], [64; 80], "");
  ("NS", 375, ["SP"], [96; 112], "");
  ("NM", 375, ["X0"], [0; 16], "");
  ("NM", 376, ["X0"], [32; 48], "");
  ("NM", 377, ["X0"], [64; 80], "");
  ("NM", 378, ["X0"], [96; 112], "");
  ("NH", 380, ["Q8"], [14; 0], "LIN");
  ("NH", 381, ["Q0"], [14; 1], "LIN");
  ("NH", 382, ["Q4"], [14; 2], "LIN");
  ("NH", 383, ["Q1"], [14; 3], "LIN");
  ("NH", 384, ["Q5"], [14; 4], "LIN");
  ("NH", 385, ["Q2"], [14; 5], "LIN");
  ("NH", 386, ["Q6"], [14; 6], "LIN");
  ("NH", 387, ["Q3"], [14; 7], "LIN");
  ("NLIN28", 387, [], [14], "");
  ("NBEG", 387, [], [14; 10; 0], "");
  ("NM", 387, ["X4"], [-112], "");
  ("NM", 395, ["X4"], [-48], "");
  ("NM", 404, ["X4"], [0], "");
  ("NM", 413, ["X4"], [80], "");
  ("NM", 421, ["X4"], [-16], "");
  ("NM", 430, ["X4"], [64], "");
  ("NM", 436, ["X4"], [-32], "");
  ("NM", 445, ["X4"], [48], "");
  ("NM", 449, ["X4"], [32], "");
  ("NM", 451, ["X4"], [-96], "");
  ("NM", 457, ["X4"], [-80], "");
  ("NM", 461, ["X4"], [-64], "");
  ("NCOL", 464, ["Q7"], [0], "");
  ("NCOL", 465, ["Q13"], [2], "");
  ("NCOL", 466, ["Q14"], [4], "");
  ("NCOL", 467, ["Q15"], [6], "");
  ("NM", 467, ["X4"], [32], "");
  ("NM", 479, ["X4"], [160], "");
  ("NM", 487, ["X4"], [144], "");
  ("NM", 493, ["X4"], [128], "");
  ("NM", 497, ["X4"], [112], "");
  ("NM", 499, ["X4"], [48], "");
  ("NM", 505, ["X4"], [64], "");
  ("NM", 509, ["X4"], [80], "");
  ("NCOL", 512, ["Q9"], [8], "");
  ("NCOL", 513, ["Q10"], [10], "");
  ("NCOL", 514, ["Q11"], [12], "");
  ("NCOL", 515, ["Q12"], [14], "");
  ("NM", 515, ["X4"], [-104], "");
  ("NM", 523, ["X4"], [-40], "");
  ("NM", 532, ["X4"], [-120], "");
  ("NM", 537, ["X4"], [-56], "");
  ("NM", 543, ["X4"], [8], "");
  ("NM", 548, ["X4"], [88], "");
  ("NM", 552, ["X4"], [-8], "");
  ("NM", 561, ["X4"], [72], "");
  ("NM", 567, ["X4"], [-24], "");
  ("NM", 576, ["X4"], [56], "");
  ("NM", 580, ["X4"], [40], "");
  ("NM", 582, ["X4"], [-88], "");
  ("NM", 588, ["X4"], [-72], "");
  ("NCOL", 593, ["Q0"], [1], "");
  ("NCOL", 594, ["Q1"], [3], "");
  ("NCOL", 595, ["Q2"], [5], "");
  ("NCOL", 596, ["Q3"], [7], "");
  ("NM", 596, ["X4"], [40], "");
  ("NM", 604, ["X4"], [24], "");
  ("NM", 609, ["X4"], [168], "");
  ("NM", 613, ["X4"], [152], "");
  ("NM", 619, ["X4"], [136], "");
  ("NM", 623, ["X4"], [120], "");
  ("NM", 625, ["X4"], [56], "");
  ("NM", 631, ["X4"], [72], "");
  ("NM", 635, ["X4"], [88], "");
  ("NCOL", 638, ["Q4"], [9], "");
  ("NCOL", 639, ["Q5"], [11], "");
  ("NCOL", 640, ["Q6"], [13], "");
  ("NCOL", 641, ["Q8"], [15], "");
  ("NCR", 645, ["Q7"], [0], "");
  ("NCR", 647, ["Q9"], [8], "");
  ("NCR", 649, ["Q0"], [1], "");
  ("NCR", 651, ["Q4"], [9], "");
  ("NCR", 653, ["Q13"], [2], "");
  ("NCR", 655, ["Q10"], [10], "");
  ("NCR", 657, ["Q1"], [3], "");
  ("NCR", 659, ["Q5"], [11], "");
  ("NCR", 661, ["Q14"], [4], "");
  ("NCR", 663, ["Q11"], [12], "");
  ("NCR", 665, ["Q2"], [5], "");
  ("NCR", 667, ["Q6"], [13], "");
  ("NCR", 669, ["Q15"], [6], "");
  ("NCR", 671, ["Q12"], [14], "");
  ("NCR", 675, ["Q3"], [7], "");
  ("NCR", 676, ["Q8"], [15], "");
  ("NCR", 678, ["Q7"], [0], "");
  ("NCR", 680, ["Q9"], [8], "");
  ("NEND", 680, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [15], "");
  ("NS", 689, ["SP"], [128; 144], "");
  ("NS", 690, ["SP"], [160; 176], "");
  ("NS", 691, ["SP"], [192; 208], "");
  ("NS", 692, ["SP"], [224; 240], "");
  ("NM", 692, ["X0"], [192; 208], "");
  ("NM", 693, ["X0"], [224; 240], "");
  ("NM", 694, ["X0"], [128; 144], "");
  ("NM", 695, ["X0"], [160; 176], "");
  ("NH", 697, ["Q8"], [16; 0], "LIN");
  ("NH", 698, ["Q0"], [16; 1], "LIN");
  ("NH", 699, ["Q4"], [16; 2], "LIN");
  ("NH", 700, ["Q1"], [16; 3], "LIN");
  ("NH", 701, ["Q5"], [16; 4], "LIN");
  ("NH", 702, ["Q2"], [16; 5], "LIN");
  ("NH", 703, ["Q6"], [16; 6], "LIN");
  ("NH", 704, ["Q3"], [16; 7], "LIN");
  ("NLIN28", 704, [], [16], "");
  ("NBEG", 704, [], [16; 11; 0], "");
  ("NM", 704, ["X5"], [-112], "");
  ("NM", 712, ["X5"], [-48], "");
  ("NM", 721, ["X5"], [0], "");
  ("NM", 730, ["X5"], [80], "");
  ("NM", 738, ["X5"], [-16], "");
  ("NM", 747, ["X5"], [64], "");
  ("NM", 753, ["X5"], [-32], "");
  ("NM", 762, ["X5"], [48], "");
  ("NM", 766, ["X5"], [32], "");
  ("NM", 768, ["X5"], [-96], "");
  ("NM", 774, ["X5"], [-80], "");
  ("NM", 778, ["X5"], [-64], "");
  ("NCOL", 781, ["Q7"], [0], "");
  ("NCOL", 782, ["Q13"], [2], "");
  ("NCOL", 783, ["Q14"], [4], "");
  ("NCOL", 784, ["Q15"], [6], "");
  ("NM", 784, ["X5"], [32], "");
  ("NM", 796, ["X5"], [160], "");
  ("NM", 804, ["X5"], [144], "");
  ("NM", 810, ["X5"], [128], "");
  ("NM", 814, ["X5"], [112], "");
  ("NM", 816, ["X5"], [48], "");
  ("NM", 822, ["X5"], [64], "");
  ("NM", 826, ["X5"], [80], "");
  ("NCOL", 829, ["Q9"], [8], "");
  ("NCOL", 830, ["Q10"], [10], "");
  ("NCOL", 831, ["Q11"], [12], "");
  ("NCOL", 832, ["Q12"], [14], "");
  ("NM", 832, ["X5"], [-104], "");
  ("NM", 840, ["X5"], [-40], "");
  ("NM", 849, ["X5"], [-120], "");
  ("NM", 854, ["X5"], [-56], "");
  ("NM", 860, ["X5"], [8], "");
  ("NM", 865, ["X5"], [88], "");
  ("NM", 869, ["X5"], [-8], "");
  ("NM", 878, ["X5"], [72], "");
  ("NM", 884, ["X5"], [-24], "");
  ("NM", 893, ["X5"], [56], "");
  ("NM", 897, ["X5"], [40], "");
  ("NM", 899, ["X5"], [-88], "");
  ("NM", 905, ["X5"], [-72], "");
  ("NCOL", 910, ["Q0"], [1], "");
  ("NCOL", 911, ["Q1"], [3], "");
  ("NCOL", 912, ["Q2"], [5], "");
  ("NCOL", 913, ["Q3"], [7], "");
  ("NM", 913, ["X5"], [40], "");
  ("NM", 921, ["X5"], [24], "");
  ("NM", 926, ["X5"], [168], "");
  ("NM", 930, ["X5"], [152], "");
  ("NM", 936, ["X5"], [136], "");
  ("NM", 940, ["X5"], [120], "");
  ("NM", 942, ["X5"], [56], "");
  ("NM", 948, ["X5"], [72], "");
  ("NM", 952, ["X5"], [88], "");
  ("NCOL", 955, ["Q4"], [9], "");
  ("NCOL", 956, ["Q5"], [11], "");
  ("NCOL", 957, ["Q6"], [13], "");
  ("NCOL", 958, ["Q8"], [15], "");
  ("NCR", 962, ["Q7"], [0], "");
  ("NCR", 964, ["Q9"], [8], "");
  ("NCR", 966, ["Q0"], [1], "");
  ("NCR", 968, ["Q4"], [9], "");
  ("NCR", 970, ["Q13"], [2], "");
  ("NCR", 972, ["Q10"], [10], "");
  ("NCR", 974, ["Q1"], [3], "");
  ("NCR", 976, ["Q5"], [11], "");
  ("NCR", 978, ["Q14"], [4], "");
  ("NCR", 980, ["Q11"], [12], "");
  ("NCR", 982, ["Q2"], [5], "");
  ("NCR", 984, ["Q6"], [13], "");
  ("NCR", 986, ["Q15"], [6], "");
  ("NCR", 988, ["Q12"], [14], "");
  ("NCR", 992, ["Q3"], [7], "");
  ("NCR", 993, ["Q8"], [15], "");
  ("NCR", 995, ["Q7"], [0], "");
  ("NCR", 997, ["Q9"], [8], "");
  ("NEND", 997, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [17], "");
  ("NM", 1011, ["SP"], [0; 16], "");
  ("NM", 1012, ["SP"], [32; 48], "");
  ("NM", 1013, ["SP"], [64; 80], "");
  ("NM", 1014, ["SP"], [96; 112], "");
  ("NH", 1106, ["Q10"], [18; 0], "LIN");
  ("NH", 1106, ["Q11"], [18; 1], "LIN");
  ("NH", 1106, ["Q12"], [18; 2], "LIN");
  ("NH", 1106, ["Q13"], [18; 3], "LIN");
  ("NH", 1106, ["Q8"], [18; 4], "LIN");
  ("NH", 1106, ["Q14"], [18; 5], "LIN");
  ("NH", 1106, ["Q15"], [18; 6], "LIN");
  ("NH", 1106, ["Q9"], [18; 7], "LIN");
  ("NLIN28", 1106, [], [18], "");
  ("NS", 1116, ["X4"], [-112; -96], "");
  ("NS", 1117, ["X4"], [-80; -64], "");
  ("NS", 1118, ["X4"], [-48; -32], "");
  ("NS", 1119, ["X4"], [-16; 0], "");
  ("NS", 1120, ["X4"], [32; 48], "");
  ("NS", 1121, ["X4"], [64; 80], "");
  ("NS", 1122, ["X4"], [112; 128], "");
  ("NS", 1123, ["X4"], [144; 160], "");
  ("NM", 1123, ["SP"], [128; 144], "");
  ("NM", 1124, ["SP"], [160; 176], "");
  ("NM", 1125, ["SP"], [192; 208], "");
  ("NM", 1126, ["SP"], [224; 240], "");
  ("NH", 1202, ["Q0"], [19; 0], "LIN");
  ("NH", 1202, ["Q1"], [19; 1], "LIN");
  ("NH", 1202, ["Q2"], [19; 2], "LIN");
  ("NH", 1202, ["Q3"], [19; 3], "LIN");
  ("NH", 1202, ["Q4"], [19; 4], "LIN");
  ("NH", 1202, ["Q5"], [19; 5], "LIN");
  ("NH", 1202, ["Q6"], [19; 6], "LIN");
  ("NH", 1202, ["Q7"], [19; 7], "LIN");
  ("NLIN28", 1202, [], [19], "");
  ("NS", 1203, ["SP"], [128; 144], "");
  ("NS", 1204, ["SP"], [160; 176], "");
  ("NS", 1205, ["SP"], [192; 208], "");
  ("NS", 1206, ["SP"], [224; 240], "");
  ("NKEEP", 1206, [], [19; 18], "");
  ("NBEG", 1206, [], [19; 18; 0], "");
  ("NM", 1206, ["X4"], [-112], "");
  ("NM", 1214, ["X4"], [-48], "");
  ("NM", 1223, ["X4"], [0], "");
  ("NM", 1232, ["X4"], [80], "");
  ("NM", 1240, ["X4"], [-16], "");
  ("NM", 1249, ["X4"], [64], "");
  ("NM", 1255, ["X4"], [-32], "");
  ("NM", 1264, ["X4"], [48], "");
  ("NM", 1268, ["X4"], [32], "");
  ("NM", 1270, ["X4"], [-96], "");
  ("NM", 1276, ["X4"], [-80], "");
  ("NM", 1280, ["X4"], [-64], "");
  ("NCOL", 1283, ["Q8"], [0], "");
  ("NCOL", 1284, ["Q13"], [2], "");
  ("NCOL", 1285, ["Q14"], [4], "");
  ("NCOL", 1286, ["Q15"], [6], "");
  ("NM", 1286, ["X4"], [32], "");
  ("NM", 1298, ["X4"], [160], "");
  ("NM", 1306, ["X4"], [144], "");
  ("NM", 1312, ["X4"], [128], "");
  ("NM", 1316, ["X4"], [112], "");
  ("NM", 1318, ["X4"], [48], "");
  ("NM", 1324, ["X4"], [64], "");
  ("NM", 1328, ["X4"], [80], "");
  ("NCOL", 1331, ["Q9"], [8], "");
  ("NCOL", 1332, ["Q10"], [10], "");
  ("NCOL", 1333, ["Q11"], [12], "");
  ("NCOL", 1334, ["Q12"], [14], "");
  ("NM", 1334, ["X4"], [-104], "");
  ("NM", 1342, ["X4"], [-40], "");
  ("NM", 1351, ["X4"], [-120], "");
  ("NM", 1356, ["X4"], [-56], "");
  ("NM", 1362, ["X4"], [8], "");
  ("NM", 1367, ["X4"], [88], "");
  ("NM", 1371, ["X4"], [-8], "");
  ("NM", 1380, ["X4"], [72], "");
  ("NM", 1386, ["X4"], [-24], "");
  ("NM", 1395, ["X4"], [56], "");
  ("NM", 1399, ["X4"], [40], "");
  ("NM", 1401, ["X4"], [-88], "");
  ("NM", 1407, ["X4"], [-72], "");
  ("NCOL", 1412, ["Q0"], [1], "");
  ("NCOL", 1413, ["Q1"], [3], "");
  ("NCOL", 1414, ["Q2"], [5], "");
  ("NCOL", 1415, ["Q3"], [7], "");
  ("NM", 1415, ["X4"], [40], "");
  ("NM", 1423, ["X4"], [24], "");
  ("NM", 1428, ["X4"], [168], "");
  ("NM", 1432, ["X4"], [152], "");
  ("NM", 1438, ["X4"], [136], "");
  ("NM", 1442, ["X4"], [120], "");
  ("NM", 1444, ["X4"], [56], "");
  ("NM", 1450, ["X4"], [72], "");
  ("NM", 1454, ["X4"], [88], "");
  ("NCOL", 1457, ["Q4"], [9], "");
  ("NCOL", 1458, ["Q5"], [11], "");
  ("NCOL", 1459, ["Q6"], [13], "");
  ("NCOL", 1460, ["Q7"], [15], "");
  ("NCR", 1464, ["Q8"], [0], "");
  ("NCR", 1466, ["Q9"], [8], "");
  ("NCR", 1468, ["Q0"], [1], "");
  ("NCR", 1470, ["Q4"], [9], "");
  ("NCR", 1472, ["Q13"], [2], "");
  ("NCR", 1474, ["Q10"], [10], "");
  ("NCR", 1476, ["Q1"], [3], "");
  ("NCR", 1478, ["Q5"], [11], "");
  ("NCR", 1480, ["Q14"], [4], "");
  ("NCR", 1482, ["Q11"], [12], "");
  ("NCR", 1484, ["Q2"], [5], "");
  ("NCR", 1486, ["Q6"], [13], "");
  ("NCR", 1488, ["Q15"], [6], "");
  ("NCR", 1490, ["Q12"], [14], "");
  ("NCR", 1494, ["Q3"], [7], "");
  ("NCR", 1495, ["Q7"], [15], "");
  ("NCR", 1497, ["Q8"], [0], "");
  ("NCR", 1499, ["Q9"], [8], "");
  ("NEND", 1499, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [20], "");
  ("S32", 1512, ["X0"], [128; 0; 16], "");
  ("S32", 1513, ["X0"], [128; 32; 48], "");
  ("NOUT28", 1513, [], [0; 0], "X");
  ("S32", 1518, ["X0"], [128; 64; 80], "");
  ("S32", 1519, ["X0"], [128; 96; 112], "");
  ("NOUT28", 1519, [], [0; 64], "Y");
  ("NM", 1519, ["SP"], [128; 144], "");
  ("NM", 1520, ["SP"], [160; 176], "");
  ("NM", 1521, ["SP"], [192; 208], "");
  ("NM", 1522, ["SP"], [224; 240], "");
  ("NH", 1524, ["Q0"], [21; 0], "LIN");
  ("NH", 1525, ["Q1"], [21; 1], "LIN");
  ("NH", 1526, ["Q2"], [21; 2], "LIN");
  ("NH", 1527, ["Q3"], [21; 3], "LIN");
  ("NH", 1528, ["Q4"], [21; 4], "LIN");
  ("NH", 1529, ["Q5"], [21; 5], "LIN");
  ("NH", 1530, ["Q6"], [21; 6], "LIN");
  ("NH", 1531, ["Q7"], [21; 7], "LIN");
  ("NLIN28", 1531, [], [21], "");
  ("NBEG", 1531, [], [21; 18; 0], "");
  ("NM", 1531, ["X4"], [-112], "");
  ("NM", 1539, ["X4"], [-48], "");
  ("NM", 1548, ["X4"], [0], "");
  ("NM", 1557, ["X4"], [80], "");
  ("NM", 1565, ["X4"], [-16], "");
  ("NM", 1574, ["X4"], [64], "");
  ("NM", 1580, ["X4"], [-32], "");
  ("NM", 1589, ["X4"], [48], "");
  ("NM", 1593, ["X4"], [32], "");
  ("NM", 1595, ["X4"], [-96], "");
  ("NM", 1601, ["X4"], [-80], "");
  ("NM", 1605, ["X4"], [-64], "");
  ("NCOL", 1608, ["Q8"], [0], "");
  ("NCOL", 1609, ["Q13"], [2], "");
  ("NCOL", 1610, ["Q14"], [4], "");
  ("NCOL", 1611, ["Q15"], [6], "");
  ("NM", 1611, ["X4"], [32], "");
  ("NM", 1623, ["X4"], [160], "");
  ("NM", 1631, ["X4"], [144], "");
  ("NM", 1637, ["X4"], [128], "");
  ("NM", 1641, ["X4"], [112], "");
  ("NM", 1643, ["X4"], [48], "");
  ("NM", 1649, ["X4"], [64], "");
  ("NM", 1653, ["X4"], [80], "");
  ("NCOL", 1656, ["Q9"], [8], "");
  ("NCOL", 1657, ["Q10"], [10], "");
  ("NCOL", 1658, ["Q11"], [12], "");
  ("NCOL", 1659, ["Q12"], [14], "");
  ("NM", 1659, ["X4"], [-104], "");
  ("NM", 1667, ["X4"], [-40], "");
  ("NM", 1676, ["X4"], [-120], "");
  ("NM", 1681, ["X4"], [-56], "");
  ("NM", 1687, ["X4"], [8], "");
  ("NM", 1692, ["X4"], [88], "");
  ("NM", 1696, ["X4"], [-8], "");
  ("NM", 1705, ["X4"], [72], "");
  ("NM", 1711, ["X4"], [-24], "");
  ("NM", 1720, ["X4"], [56], "");
  ("NM", 1724, ["X4"], [40], "");
  ("NM", 1726, ["X4"], [-88], "");
  ("NM", 1732, ["X4"], [-72], "");
  ("NCOL", 1737, ["Q0"], [1], "");
  ("NCOL", 1738, ["Q1"], [3], "");
  ("NCOL", 1739, ["Q2"], [5], "");
  ("NCOL", 1740, ["Q3"], [7], "");
  ("NM", 1740, ["X4"], [40], "");
  ("NM", 1748, ["X4"], [24], "");
  ("NM", 1753, ["X4"], [168], "");
  ("NM", 1757, ["X4"], [152], "");
  ("NM", 1763, ["X4"], [136], "");
  ("NM", 1767, ["X4"], [120], "");
  ("NM", 1769, ["X4"], [56], "");
  ("NM", 1775, ["X4"], [72], "");
  ("NM", 1779, ["X4"], [88], "");
  ("NCOL", 1782, ["Q4"], [9], "");
  ("NCOL", 1783, ["Q5"], [11], "");
  ("NCOL", 1784, ["Q6"], [13], "");
  ("NCOL", 1785, ["Q7"], [15], "");
  ("NCR", 1789, ["Q8"], [0], "");
  ("NCR", 1791, ["Q9"], [8], "");
  ("NCR", 1793, ["Q0"], [1], "");
  ("NCR", 1795, ["Q4"], [9], "");
  ("NCR", 1797, ["Q13"], [2], "");
  ("NCR", 1799, ["Q10"], [10], "");
  ("NCR", 1801, ["Q1"], [3], "");
  ("NCR", 1803, ["Q5"], [11], "");
  ("NCR", 1805, ["Q14"], [4], "");
  ("NCR", 1807, ["Q11"], [12], "");
  ("NCR", 1809, ["Q2"], [5], "");
  ("NCR", 1811, ["Q6"], [13], "");
  ("NCR", 1813, ["Q15"], [6], "");
  ("NCR", 1815, ["Q12"], [14], "");
  ("NCR", 1819, ["Q3"], [7], "");
  ("NCR", 1820, ["Q7"], [15], "");
  ("NCR", 1822, ["Q8"], [0], "");
  ("NCR", 1824, ["Q9"], [8], "");
  ("NEND", 1824, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [22], "");
  ("S32", 1837, ["X0"], [128; 128; 144], "");
  ("S32", 1838, ["X0"], [128; 160; 176], "");
  ("NOUT28", 1838, [], [0; 128], "Z");
  ("S32", 1843, ["X0"], [128; 192; 208], "");
  ("S32", 1844, ["X0"], [128; 224; 240], "");
  ("NOUT28", 1844, [], [0; 192], "T")
];;

let d28_madd_hints = [
  ("NM", 0, ["X0"], [256; 272], "");
  ("NM", 1, ["X0"], [288; 304], "");
  ("NM", 2, ["X0"], [320; 336], "");
  ("NM", 3, ["X0"], [352; 368], "");
  ("NH", 9, ["Q12"], [23; 0], "LIN");
  ("NH", 10, ["Q0"], [23; 1], "LIN");
  ("NH", 11, ["Q4"], [23; 2], "LIN");
  ("NH", 12, ["Q1"], [23; 3], "LIN");
  ("NH", 13, ["Q5"], [23; 4], "LIN");
  ("NH", 14, ["Q2"], [23; 5], "LIN");
  ("NH", 15, ["Q6"], [23; 6], "LIN");
  ("NH", 16, ["Q3"], [23; 7], "LIN");
  ("NLIN28", 16, [], [23], "");
  ("NS", 26, ["X4"], [-112; -96], "");
  ("NS", 27, ["X4"], [-80; -64], "");
  ("NS", 28, ["X4"], [-48; -32], "");
  ("NS", 29, ["X4"], [-16; 0], "");
  ("NS", 30, ["X4"], [32; 48], "");
  ("NS", 31, ["X4"], [64; 80], "");
  ("NS", 32, ["X4"], [112; 128], "");
  ("NS", 33, ["X4"], [144; 160], "");
  ("NM", 33, ["X0"], [384; 400], "");
  ("NM", 34, ["X0"], [416; 432], "");
  ("NH", 78, ["Q4"], [24; 0], "LIN");
  ("NH", 78, ["Q0"], [24; 1], "LIN");
  ("NH", 78, ["Q5"], [24; 2], "LIN");
  ("NH", 78, ["Q1"], [24; 3], "LIN");
  ("NH", 78, ["Q6"], [24; 4], "LIN");
  ("NH", 78, ["Q2"], [24; 5], "LIN");
  ("NH", 78, ["Q7"], [24; 6], "LIN");
  ("NH", 78, ["Q3"], [24; 7], "LIN");
  ("NLIN28", 78, [], [24], "");
  ("NS", 88, ["X5"], [-112; -96], "");
  ("NS", 89, ["X5"], [-80; -64], "");
  ("NS", 90, ["X5"], [-48; -32], "");
  ("NS", 91, ["X5"], [-16; 0], "");
  ("NS", 92, ["X5"], [32; 48], "");
  ("NS", 93, ["X5"], [64; 80], "");
  ("NS", 94, ["X5"], [112; 128], "");
  ("NS", 95, ["X5"], [144; 160], "");
  ("NM", 95, ["X0"], [0; 16], "");
  ("NM", 96, ["X0"], [32; 48], "");
  ("NM", 97, ["X0"], [64; 80], "");
  ("NM", 98, ["X0"], [96; 112], "");
  ("NH", 100, ["Q8"], [25; 0], "LIN");
  ("NH", 101, ["Q0"], [25; 1], "LIN");
  ("NH", 102, ["Q4"], [25; 2], "LIN");
  ("NH", 103, ["Q1"], [25; 3], "LIN");
  ("NH", 104, ["Q5"], [25; 4], "LIN");
  ("NH", 105, ["Q2"], [25; 5], "LIN");
  ("NH", 106, ["Q6"], [25; 6], "LIN");
  ("NH", 107, ["Q3"], [25; 7], "LIN");
  ("NLIN28", 107, [], [25], "");
  ("NBEG", 107, [], [25; 23; 0], "");
  ("NM", 107, ["X4"], [-112], "");
  ("NM", 115, ["X4"], [-48], "");
  ("NM", 124, ["X4"], [0], "");
  ("NM", 133, ["X4"], [80], "");
  ("NM", 141, ["X4"], [-16], "");
  ("NM", 150, ["X4"], [64], "");
  ("NM", 156, ["X4"], [-32], "");
  ("NM", 165, ["X4"], [48], "");
  ("NM", 169, ["X4"], [32], "");
  ("NM", 171, ["X4"], [-96], "");
  ("NM", 177, ["X4"], [-80], "");
  ("NM", 181, ["X4"], [-64], "");
  ("NCOL", 184, ["Q7"], [0], "");
  ("NCOL", 185, ["Q13"], [2], "");
  ("NCOL", 186, ["Q14"], [4], "");
  ("NCOL", 187, ["Q15"], [6], "");
  ("NM", 187, ["X4"], [32], "");
  ("NM", 199, ["X4"], [160], "");
  ("NM", 207, ["X4"], [144], "");
  ("NM", 213, ["X4"], [128], "");
  ("NM", 217, ["X4"], [112], "");
  ("NM", 219, ["X4"], [48], "");
  ("NM", 225, ["X4"], [64], "");
  ("NM", 229, ["X4"], [80], "");
  ("NCOL", 232, ["Q9"], [8], "");
  ("NCOL", 233, ["Q10"], [10], "");
  ("NCOL", 234, ["Q11"], [12], "");
  ("NCOL", 235, ["Q12"], [14], "");
  ("NM", 235, ["X4"], [-104], "");
  ("NM", 243, ["X4"], [-40], "");
  ("NM", 252, ["X4"], [-120], "");
  ("NM", 257, ["X4"], [-56], "");
  ("NM", 263, ["X4"], [8], "");
  ("NM", 268, ["X4"], [88], "");
  ("NM", 272, ["X4"], [-8], "");
  ("NM", 281, ["X4"], [72], "");
  ("NM", 287, ["X4"], [-24], "");
  ("NM", 296, ["X4"], [56], "");
  ("NM", 300, ["X4"], [40], "");
  ("NM", 302, ["X4"], [-88], "");
  ("NM", 308, ["X4"], [-72], "");
  ("NCOL", 313, ["Q0"], [1], "");
  ("NCOL", 314, ["Q1"], [3], "");
  ("NCOL", 315, ["Q2"], [5], "");
  ("NCOL", 316, ["Q3"], [7], "");
  ("NM", 316, ["X4"], [40], "");
  ("NM", 324, ["X4"], [24], "");
  ("NM", 329, ["X4"], [168], "");
  ("NM", 333, ["X4"], [152], "");
  ("NM", 339, ["X4"], [136], "");
  ("NM", 343, ["X4"], [120], "");
  ("NM", 345, ["X4"], [56], "");
  ("NM", 351, ["X4"], [72], "");
  ("NM", 355, ["X4"], [88], "");
  ("NCOL", 358, ["Q4"], [9], "");
  ("NCOL", 359, ["Q5"], [11], "");
  ("NCOL", 360, ["Q6"], [13], "");
  ("NCOL", 361, ["Q8"], [15], "");
  ("NCR", 365, ["Q7"], [0], "");
  ("NCR", 367, ["Q9"], [8], "");
  ("NCR", 369, ["Q0"], [1], "");
  ("NCR", 371, ["Q4"], [9], "");
  ("NCR", 373, ["Q13"], [2], "");
  ("NCR", 375, ["Q10"], [10], "");
  ("NCR", 377, ["Q1"], [3], "");
  ("NCR", 379, ["Q5"], [11], "");
  ("NCR", 381, ["Q14"], [4], "");
  ("NCR", 383, ["Q11"], [12], "");
  ("NCR", 385, ["Q2"], [5], "");
  ("NCR", 387, ["Q6"], [13], "");
  ("NCR", 389, ["Q15"], [6], "");
  ("NCR", 391, ["Q12"], [14], "");
  ("NCR", 395, ["Q3"], [7], "");
  ("NCR", 396, ["Q8"], [15], "");
  ("NCR", 398, ["Q7"], [0], "");
  ("NCR", 400, ["Q9"], [8], "");
  ("NEND", 400, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [26], "");
  ("NS", 409, ["SP"], [0; 16], "");
  ("NS", 410, ["SP"], [32; 48], "");
  ("NS", 411, ["SP"], [64; 80], "");
  ("NS", 412, ["SP"], [96; 112], "");
  ("NM", 412, ["X0"], [0; 16], "");
  ("NM", 413, ["X0"], [32; 48], "");
  ("NM", 414, ["X0"], [64; 80], "");
  ("NM", 415, ["X0"], [96; 112], "");
  ("NM", 416, ["X0"], [192; 208], "");
  ("NM", 417, ["X0"], [224; 240], "");
  ("NH", 423, ["Q4"], [27; 0], "LIN");
  ("NH", 424, ["Q0"], [27; 1], "LIN");
  ("NH", 425, ["Q5"], [27; 2], "LIN");
  ("NH", 426, ["Q1"], [27; 3], "LIN");
  ("NH", 427, ["Q6"], [27; 4], "LIN");
  ("NH", 428, ["Q2"], [27; 5], "LIN");
  ("NH", 429, ["Q7"], [27; 6], "LIN");
  ("NH", 430, ["Q3"], [27; 7], "LIN");
  ("NLIN28", 430, [], [27], "");
  ("NBEG", 430, [], [27; 24; 0], "");
  ("NM", 430, ["X5"], [-112], "");
  ("NM", 438, ["X5"], [-48], "");
  ("NM", 447, ["X5"], [0], "");
  ("NM", 456, ["X5"], [80], "");
  ("NM", 464, ["X5"], [-16], "");
  ("NM", 473, ["X5"], [64], "");
  ("NM", 479, ["X5"], [-32], "");
  ("NM", 488, ["X5"], [48], "");
  ("NM", 492, ["X5"], [32], "");
  ("NM", 494, ["X5"], [-96], "");
  ("NM", 500, ["X5"], [-80], "");
  ("NM", 504, ["X5"], [-64], "");
  ("NCOL", 507, ["Q8"], [0], "");
  ("NCOL", 508, ["Q13"], [2], "");
  ("NCOL", 509, ["Q14"], [4], "");
  ("NCOL", 510, ["Q15"], [6], "");
  ("NM", 510, ["X5"], [32], "");
  ("NM", 522, ["X5"], [160], "");
  ("NM", 530, ["X5"], [144], "");
  ("NM", 536, ["X5"], [128], "");
  ("NM", 540, ["X5"], [112], "");
  ("NM", 542, ["X5"], [48], "");
  ("NM", 548, ["X5"], [64], "");
  ("NM", 552, ["X5"], [80], "");
  ("NCOL", 555, ["Q9"], [8], "");
  ("NCOL", 556, ["Q10"], [10], "");
  ("NCOL", 557, ["Q11"], [12], "");
  ("NCOL", 558, ["Q12"], [14], "");
  ("NM", 558, ["X5"], [-104], "");
  ("NM", 566, ["X5"], [-40], "");
  ("NM", 575, ["X5"], [-120], "");
  ("NM", 580, ["X5"], [-56], "");
  ("NM", 586, ["X5"], [8], "");
  ("NM", 591, ["X5"], [88], "");
  ("NM", 595, ["X5"], [-8], "");
  ("NM", 604, ["X5"], [72], "");
  ("NM", 610, ["X5"], [-24], "");
  ("NM", 619, ["X5"], [56], "");
  ("NM", 623, ["X5"], [40], "");
  ("NM", 625, ["X5"], [-88], "");
  ("NM", 631, ["X5"], [-72], "");
  ("NCOL", 636, ["Q0"], [1], "");
  ("NCOL", 637, ["Q1"], [3], "");
  ("NCOL", 638, ["Q2"], [5], "");
  ("NCOL", 639, ["Q3"], [7], "");
  ("NM", 639, ["X5"], [40], "");
  ("NM", 647, ["X5"], [24], "");
  ("NM", 652, ["X5"], [168], "");
  ("NM", 656, ["X5"], [152], "");
  ("NM", 662, ["X5"], [136], "");
  ("NM", 666, ["X5"], [120], "");
  ("NM", 668, ["X5"], [56], "");
  ("NM", 674, ["X5"], [72], "");
  ("NM", 678, ["X5"], [88], "");
  ("NCOL", 681, ["Q4"], [9], "");
  ("NCOL", 682, ["Q5"], [11], "");
  ("NCOL", 683, ["Q6"], [13], "");
  ("NCOL", 684, ["Q7"], [15], "");
  ("NCR", 688, ["Q8"], [0], "");
  ("NCR", 690, ["Q9"], [8], "");
  ("NCR", 692, ["Q0"], [1], "");
  ("NCR", 694, ["Q4"], [9], "");
  ("NCR", 696, ["Q13"], [2], "");
  ("NCR", 698, ["Q10"], [10], "");
  ("NCR", 700, ["Q1"], [3], "");
  ("NCR", 702, ["Q5"], [11], "");
  ("NCR", 704, ["Q14"], [4], "");
  ("NCR", 706, ["Q11"], [12], "");
  ("NCR", 708, ["Q2"], [5], "");
  ("NCR", 710, ["Q6"], [13], "");
  ("NCR", 712, ["Q15"], [6], "");
  ("NCR", 714, ["Q12"], [14], "");
  ("NCR", 718, ["Q3"], [7], "");
  ("NCR", 719, ["Q7"], [15], "");
  ("NCR", 721, ["Q8"], [0], "");
  ("NCR", 723, ["Q9"], [8], "");
  ("NEND", 723, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [28], "");
  ("NM", 731, ["SP"], [0; 16], "");
  ("NM", 732, ["SP"], [32; 48], "");
  ("NM", 733, ["SP"], [64; 80], "");
  ("NM", 734, ["SP"], [96; 112], "");
  ("NM", 735, ["X0"], [128; 144], "");
  ("NM", 736, ["X0"], [160; 176], "");
  ("NH", 833, ["Q25"], [29; 0], "LIN");
  ("NH", 833, ["Q16"], [29; 1], "LIN");
  ("NH", 833, ["Q9"], [29; 2], "LIN");
  ("NH", 833, ["Q10"], [29; 3], "LIN");
  ("NH", 833, ["Q11"], [29; 4], "LIN");
  ("NH", 833, ["Q12"], [29; 5], "LIN");
  ("NH", 833, ["Q13"], [29; 6], "LIN");
  ("NH", 833, ["Q14"], [29; 7], "LIN");
  ("NLIN28", 833, [], [29], "");
  ("NS", 843, ["X4"], [-112; -96], "");
  ("NS", 844, ["X4"], [-80; -64], "");
  ("NS", 845, ["X4"], [-48; -32], "");
  ("NS", 846, ["X4"], [-16; 0], "");
  ("NS", 847, ["X4"], [32; 48], "");
  ("NS", 848, ["X4"], [64; 80], "");
  ("NS", 849, ["X4"], [112; 128], "");
  ("NS", 850, ["X4"], [144; 160], "");
  ("NH", 885, ["Q0"], [30; 0], "LIN");
  ("NH", 885, ["Q1"], [30; 1], "LIN");
  ("NH", 885, ["Q2"], [30; 2], "LIN");
  ("NH", 885, ["Q3"], [30; 3], "LIN");
  ("NH", 885, ["Q4"], [30; 4], "LIN");
  ("NH", 885, ["Q5"], [30; 5], "LIN");
  ("NH", 885, ["Q6"], [30; 6], "LIN");
  ("NH", 885, ["Q7"], [30; 7], "LIN");
  ("NLIN28", 885, [], [30], "");
  ("NS", 886, ["SP"], [128; 144], "");
  ("NS", 887, ["SP"], [160; 176], "");
  ("NS", 888, ["SP"], [192; 208], "");
  ("NS", 889, ["SP"], [224; 240], "");
  ("NKEEP", 889, [], [30; 29], "");
  ("NBEG", 889, [], [30; 29; 0], "");
  ("NM", 889, ["X4"], [-112], "");
  ("NM", 897, ["X4"], [-48], "");
  ("NM", 906, ["X4"], [0], "");
  ("NM", 915, ["X4"], [80], "");
  ("NM", 923, ["X4"], [-16], "");
  ("NM", 932, ["X4"], [64], "");
  ("NM", 938, ["X4"], [-32], "");
  ("NM", 947, ["X4"], [48], "");
  ("NM", 951, ["X4"], [32], "");
  ("NM", 953, ["X4"], [-96], "");
  ("NM", 959, ["X4"], [-80], "");
  ("NM", 963, ["X4"], [-64], "");
  ("NCOL", 966, ["Q8"], [0], "");
  ("NCOL", 967, ["Q13"], [2], "");
  ("NCOL", 968, ["Q14"], [4], "");
  ("NCOL", 969, ["Q15"], [6], "");
  ("NM", 969, ["X4"], [32], "");
  ("NM", 981, ["X4"], [160], "");
  ("NM", 989, ["X4"], [144], "");
  ("NM", 995, ["X4"], [128], "");
  ("NM", 999, ["X4"], [112], "");
  ("NM", 1001, ["X4"], [48], "");
  ("NM", 1007, ["X4"], [64], "");
  ("NM", 1011, ["X4"], [80], "");
  ("NCOL", 1014, ["Q9"], [8], "");
  ("NCOL", 1015, ["Q10"], [10], "");
  ("NCOL", 1016, ["Q11"], [12], "");
  ("NCOL", 1017, ["Q12"], [14], "");
  ("NM", 1017, ["X4"], [-104], "");
  ("NM", 1025, ["X4"], [-40], "");
  ("NM", 1034, ["X4"], [-120], "");
  ("NM", 1039, ["X4"], [-56], "");
  ("NM", 1045, ["X4"], [8], "");
  ("NM", 1050, ["X4"], [88], "");
  ("NM", 1054, ["X4"], [-8], "");
  ("NM", 1063, ["X4"], [72], "");
  ("NM", 1069, ["X4"], [-24], "");
  ("NM", 1078, ["X4"], [56], "");
  ("NM", 1082, ["X4"], [40], "");
  ("NM", 1084, ["X4"], [-88], "");
  ("NM", 1090, ["X4"], [-72], "");
  ("NCOL", 1095, ["Q0"], [1], "");
  ("NCOL", 1096, ["Q1"], [3], "");
  ("NCOL", 1097, ["Q2"], [5], "");
  ("NCOL", 1098, ["Q3"], [7], "");
  ("NM", 1098, ["X4"], [40], "");
  ("NM", 1106, ["X4"], [24], "");
  ("NM", 1111, ["X4"], [168], "");
  ("NM", 1115, ["X4"], [152], "");
  ("NM", 1121, ["X4"], [136], "");
  ("NM", 1125, ["X4"], [120], "");
  ("NM", 1127, ["X4"], [56], "");
  ("NM", 1133, ["X4"], [72], "");
  ("NM", 1137, ["X4"], [88], "");
  ("NCOL", 1140, ["Q4"], [9], "");
  ("NCOL", 1141, ["Q5"], [11], "");
  ("NCOL", 1142, ["Q6"], [13], "");
  ("NCOL", 1143, ["Q7"], [15], "");
  ("NCR", 1147, ["Q8"], [0], "");
  ("NCR", 1149, ["Q9"], [8], "");
  ("NCR", 1151, ["Q0"], [1], "");
  ("NCR", 1153, ["Q4"], [9], "");
  ("NCR", 1155, ["Q13"], [2], "");
  ("NCR", 1157, ["Q10"], [10], "");
  ("NCR", 1159, ["Q1"], [3], "");
  ("NCR", 1161, ["Q5"], [11], "");
  ("NCR", 1163, ["Q14"], [4], "");
  ("NCR", 1165, ["Q11"], [12], "");
  ("NCR", 1167, ["Q2"], [5], "");
  ("NCR", 1169, ["Q6"], [13], "");
  ("NCR", 1171, ["Q15"], [6], "");
  ("NCR", 1173, ["Q12"], [14], "");
  ("NCR", 1177, ["Q3"], [7], "");
  ("NCR", 1178, ["Q7"], [15], "");
  ("NCR", 1180, ["Q8"], [0], "");
  ("NCR", 1182, ["Q9"], [8], "");
  ("NEND", 1182, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [31], "");
  ("S32", 1195, ["X0"], [128; 0; 16], "");
  ("S32", 1196, ["X0"], [128; 32; 48], "");
  ("NOUT28", 1196, [], [0; 0], "X");
  ("S32", 1201, ["X0"], [128; 64; 80], "");
  ("S32", 1202, ["X0"], [128; 96; 112], "");
  ("NOUT28", 1202, [], [0; 64], "Y");
  ("NM", 1202, ["SP"], [128; 144], "");
  ("NM", 1203, ["SP"], [160; 176], "");
  ("NM", 1204, ["SP"], [192; 208], "");
  ("NM", 1205, ["SP"], [224; 240], "");
  ("NH", 1207, ["Q0"], [32; 0], "LIN");
  ("NH", 1208, ["Q1"], [32; 1], "LIN");
  ("NH", 1209, ["Q2"], [32; 2], "LIN");
  ("NH", 1210, ["Q3"], [32; 3], "LIN");
  ("NH", 1211, ["Q4"], [32; 4], "LIN");
  ("NH", 1212, ["Q5"], [32; 5], "LIN");
  ("NH", 1213, ["Q6"], [32; 6], "LIN");
  ("NH", 1214, ["Q7"], [32; 7], "LIN");
  ("NLIN28", 1214, [], [32], "");
  ("NBEG", 1214, [], [32; 29; 0], "");
  ("NM", 1214, ["X4"], [-112], "");
  ("NM", 1222, ["X4"], [-48], "");
  ("NM", 1231, ["X4"], [0], "");
  ("NM", 1240, ["X4"], [80], "");
  ("NM", 1248, ["X4"], [-16], "");
  ("NM", 1257, ["X4"], [64], "");
  ("NM", 1263, ["X4"], [-32], "");
  ("NM", 1272, ["X4"], [48], "");
  ("NM", 1276, ["X4"], [32], "");
  ("NM", 1278, ["X4"], [-96], "");
  ("NM", 1284, ["X4"], [-80], "");
  ("NM", 1288, ["X4"], [-64], "");
  ("NCOL", 1291, ["Q8"], [0], "");
  ("NCOL", 1292, ["Q13"], [2], "");
  ("NCOL", 1293, ["Q14"], [4], "");
  ("NCOL", 1294, ["Q15"], [6], "");
  ("NM", 1294, ["X4"], [32], "");
  ("NM", 1306, ["X4"], [160], "");
  ("NM", 1314, ["X4"], [144], "");
  ("NM", 1320, ["X4"], [128], "");
  ("NM", 1324, ["X4"], [112], "");
  ("NM", 1326, ["X4"], [48], "");
  ("NM", 1332, ["X4"], [64], "");
  ("NM", 1336, ["X4"], [80], "");
  ("NCOL", 1339, ["Q9"], [8], "");
  ("NCOL", 1340, ["Q10"], [10], "");
  ("NCOL", 1341, ["Q11"], [12], "");
  ("NCOL", 1342, ["Q12"], [14], "");
  ("NM", 1342, ["X4"], [-104], "");
  ("NM", 1350, ["X4"], [-40], "");
  ("NM", 1359, ["X4"], [-120], "");
  ("NM", 1364, ["X4"], [-56], "");
  ("NM", 1370, ["X4"], [8], "");
  ("NM", 1375, ["X4"], [88], "");
  ("NM", 1379, ["X4"], [-8], "");
  ("NM", 1388, ["X4"], [72], "");
  ("NM", 1394, ["X4"], [-24], "");
  ("NM", 1403, ["X4"], [56], "");
  ("NM", 1407, ["X4"], [40], "");
  ("NM", 1409, ["X4"], [-88], "");
  ("NM", 1415, ["X4"], [-72], "");
  ("NCOL", 1420, ["Q0"], [1], "");
  ("NCOL", 1421, ["Q1"], [3], "");
  ("NCOL", 1422, ["Q2"], [5], "");
  ("NCOL", 1423, ["Q3"], [7], "");
  ("NM", 1423, ["X4"], [40], "");
  ("NM", 1431, ["X4"], [24], "");
  ("NM", 1436, ["X4"], [168], "");
  ("NM", 1440, ["X4"], [152], "");
  ("NM", 1446, ["X4"], [136], "");
  ("NM", 1450, ["X4"], [120], "");
  ("NM", 1452, ["X4"], [56], "");
  ("NM", 1458, ["X4"], [72], "");
  ("NM", 1462, ["X4"], [88], "");
  ("NCOL", 1465, ["Q4"], [9], "");
  ("NCOL", 1466, ["Q5"], [11], "");
  ("NCOL", 1467, ["Q6"], [13], "");
  ("NCOL", 1468, ["Q7"], [15], "");
  ("NCR", 1472, ["Q8"], [0], "");
  ("NCR", 1474, ["Q9"], [8], "");
  ("NCR", 1476, ["Q0"], [1], "");
  ("NCR", 1478, ["Q4"], [9], "");
  ("NCR", 1480, ["Q13"], [2], "");
  ("NCR", 1482, ["Q10"], [10], "");
  ("NCR", 1484, ["Q1"], [3], "");
  ("NCR", 1486, ["Q5"], [11], "");
  ("NCR", 1488, ["Q14"], [4], "");
  ("NCR", 1490, ["Q11"], [12], "");
  ("NCR", 1492, ["Q2"], [5], "");
  ("NCR", 1494, ["Q6"], [13], "");
  ("NCR", 1496, ["Q15"], [6], "");
  ("NCR", 1498, ["Q12"], [14], "");
  ("NCR", 1502, ["Q3"], [7], "");
  ("NCR", 1503, ["Q7"], [15], "");
  ("NCR", 1505, ["Q8"], [0], "");
  ("NCR", 1507, ["Q9"], [8], "");
  ("NEND", 1507, ["Q8"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9";
                  "Q4"; "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q7"], [33], "");
  ("S32", 1520, ["X0"], [128; 128; 144], "");
  ("S32", 1521, ["X0"], [128; 160; 176], "");
  ("NOUT28", 1521, [], [0; 128], "Z");
  ("S32", 1526, ["X0"], [128; 192; 208], "");
  ("S32", 1527, ["X0"], [128; 224; 240], "");
  ("NOUT28", 1527, [], [0; 192], "T")
];;

let d28_pmul_hints = [
  ("NM", 0, ["X1"], [0; 16], "");
  ("NM", 1, ["X1"], [32; 48], "");
  ("NM", 2, ["X2"], [0; 16], "");
  ("NM", 3, ["X2"], [32; 48], "");
  ("NH", 5, ["Q8"], [34; 0], "LIN");
  ("NH", 6, ["Q9"], [34; 1], "LIN");
  ("NH", 7, ["Q10"], [34; 2], "LIN");
  ("NH", 8, ["Q11"], [34; 3], "LIN");
  ("NH", 9, ["Q12"], [34; 4], "LIN");
  ("NH", 10, ["Q13"], [34; 5], "LIN");
  ("NH", 11, ["Q14"], [34; 6], "LIN");
  ("NH", 12, ["Q15"], [34; 7], "LIN");
  ("NLIN28", 12, [], [34], "");
  ("NS", 22, ["X1"], [-112; -96], "");
  ("NS", 23, ["X1"], [-80; -64], "");
  ("NS", 24, ["X1"], [-48; -32], "");
  ("NS", 25, ["X1"], [-16; 0], "");
  ("NS", 26, ["X1"], [32; 48], "");
  ("NS", 27, ["X1"], [64; 80], "");
  ("NS", 28, ["X1"], [112; 128], "");
  ("NS", 29, ["X1"], [144; 160], "");
  ("NH", 30, ["Q8"], [35; 0], "LIN");
  ("NH", 31, ["Q0"], [35; 1], "LIN");
  ("NH", 32, ["Q4"], [35; 2], "LIN");
  ("NH", 33, ["Q1"], [35; 3], "LIN");
  ("NH", 34, ["Q5"], [35; 4], "LIN");
  ("NH", 35, ["Q2"], [35; 5], "LIN");
  ("NH", 36, ["Q6"], [35; 6], "LIN");
  ("NH", 37, ["Q3"], [35; 7], "LIN");
  ("NLIN28", 37, [], [35], "");
  ("NBEG", 37, [], [35; 34; 0], "");
  ("NM", 37, ["X1"], [-112], "");
  ("NM", 45, ["X1"], [-48], "");
  ("NM", 54, ["X1"], [0], "");
  ("NM", 63, ["X1"], [80], "");
  ("NM", 71, ["X1"], [-16], "");
  ("NM", 80, ["X1"], [64], "");
  ("NM", 86, ["X1"], [-32], "");
  ("NM", 95, ["X1"], [48], "");
  ("NM", 99, ["X1"], [32], "");
  ("NM", 101, ["X1"], [-96], "");
  ("NM", 107, ["X1"], [-80], "");
  ("NM", 111, ["X1"], [-64], "");
  ("NCOL", 114, ["Q7"], [0], "");
  ("NCOL", 115, ["Q13"], [2], "");
  ("NCOL", 116, ["Q14"], [4], "");
  ("NCOL", 117, ["Q15"], [6], "");
  ("NM", 117, ["X1"], [32], "");
  ("NM", 129, ["X1"], [160], "");
  ("NM", 137, ["X1"], [144], "");
  ("NM", 143, ["X1"], [128], "");
  ("NM", 147, ["X1"], [112], "");
  ("NM", 149, ["X1"], [48], "");
  ("NM", 155, ["X1"], [64], "");
  ("NM", 159, ["X1"], [80], "");
  ("NCOL", 162, ["Q9"], [8], "");
  ("NCOL", 163, ["Q10"], [10], "");
  ("NCOL", 164, ["Q11"], [12], "");
  ("NCOL", 165, ["Q12"], [14], "");
  ("NM", 165, ["X1"], [-104], "");
  ("NM", 173, ["X1"], [-40], "");
  ("NM", 182, ["X1"], [-120], "");
  ("NM", 187, ["X1"], [-56], "");
  ("NM", 193, ["X1"], [8], "");
  ("NM", 198, ["X1"], [88], "");
  ("NM", 202, ["X1"], [-8], "");
  ("NM", 211, ["X1"], [72], "");
  ("NM", 217, ["X1"], [-24], "");
  ("NM", 226, ["X1"], [56], "");
  ("NM", 230, ["X1"], [40], "");
  ("NM", 232, ["X1"], [-88], "");
  ("NM", 238, ["X1"], [-72], "");
  ("NCOL", 243, ["Q0"], [1], "");
  ("NCOL", 244, ["Q1"], [3], "");
  ("NCOL", 245, ["Q2"], [5], "");
  ("NCOL", 246, ["Q3"], [7], "");
  ("NM", 246, ["X1"], [40], "");
  ("NM", 254, ["X1"], [24], "");
  ("NM", 259, ["X1"], [168], "");
  ("NM", 263, ["X1"], [152], "");
  ("NM", 269, ["X1"], [136], "");
  ("NM", 273, ["X1"], [120], "");
  ("NM", 275, ["X1"], [56], "");
  ("NM", 281, ["X1"], [72], "");
  ("NM", 285, ["X1"], [88], "");
  ("NCOL", 288, ["Q4"], [9], "");
  ("NCOL", 289, ["Q5"], [11], "");
  ("NCOL", 290, ["Q6"], [13], "");
  ("NCOL", 291, ["Q8"], [15], "");
  ("NCR", 295, ["Q7"], [0], "");
  ("NCR", 297, ["Q9"], [8], "");
  ("NCR", 299, ["Q0"], [1], "");
  ("NCR", 301, ["Q4"], [9], "");
  ("NCR", 303, ["Q13"], [2], "");
  ("NCR", 305, ["Q10"], [10], "");
  ("NCR", 307, ["Q1"], [3], "");
  ("NCR", 309, ["Q5"], [11], "");
  ("NCR", 311, ["Q14"], [4], "");
  ("NCR", 313, ["Q11"], [12], "");
  ("NCR", 315, ["Q2"], [5], "");
  ("NCR", 317, ["Q6"], [13], "");
  ("NCR", 319, ["Q15"], [6], "");
  ("NCR", 321, ["Q12"], [14], "");
  ("NCR", 325, ["Q3"], [7], "");
  ("NCR", 326, ["Q8"], [15], "");
  ("NCR", 328, ["Q7"], [0], "");
  ("NCR", 330, ["Q9"], [8], "");
  ("NEND", 330, ["Q7"; "Q0"; "Q13"; "Q1"; "Q14"; "Q2"; "Q15"; "Q3"; "Q9"; "Q4";
                 "Q10"; "Q5"; "Q11"; "Q6"; "Q12"; "Q8"], [36], "");
  ("S32", 343, ["SP"], [128; 256; 272], "");
  ("S32", 344, ["SP"], [128; 288; 304], "");
  ("NOUT28", 344, [], [1; 256], "K")
];;

let d28_final_hints = [
  ("MBEG", 24, [], [0; 0; 0; 1; 128; 1; 192], "T1=X*T0");
  ("MCOL", 93, ["X8"; "X5"], [0], "");
  ("MCOL", 95, ["X6"; "X4"], [4], "");
  ("MCOL", 159, ["X11"; "X5"], [1], "");
  ("MCOL", 163, ["X9"; "X4"], [5], "");
  ("MCOL", 227, ["X13"; "X5"], [2], "");
  ("MCOL", 231, ["X10"; "X4"], [6], "");
  ("MCOL", 293, ["X12"; "X5"], [3], "");
  ("MCOL", 298, ["X12"; "X4"], [7], "");
  ("MFIN", 308, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 310, [], [1; 192], "T1");
  ("MBEG", 311, [], [0; 0; 64; 1; 128; 1; 256], "T2=Y*T0");
  ("MCOL", 380, ["X8"; "X5"], [0], "");
  ("MCOL", 382, ["X6"; "X4"], [4], "");
  ("MCOL", 446, ["X11"; "X5"], [1], "");
  ("MCOL", 450, ["X9"; "X4"], [5], "");
  ("MCOL", 514, ["X13"; "X5"], [2], "");
  ("MCOL", 518, ["X10"; "X4"], [6], "");
  ("MCOL", 580, ["X12"; "X5"], [3], "");
  ("MCOL", 585, ["X12"; "X4"], [7], "");
  ("MFIN", 595, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 597, [], [1; 256], "T2")
];;
(* ------------------------------------------------------------------------- *)
(* Radix-independent facts on points in extended coordinates and the group   *)
(* steps of the main loop (as in the proof of                                *)
(* edwards448_scalarmuldouble_VARIABLE_TIME_alt).                            *)
(* ------------------------------------------------------------------------- *)

let D448_EXPROJECTIVE_CONG = prove
 (`!P X Y Z W X' Y' Z' W'.
     c448_exprojective P (X,Y,Z,W) /\
     (&X':int == &X) (mod &p_448) /\ (&Y':int == &Y) (mod &p_448) /\
     (&Z':int == &Z) (mod &p_448) /\ (&W':int == &W) (mod &p_448)
     ==> c448_exprojective P (X',Y',Z',W')`,
  REWRITE_TAC[c448_exprojective; GSYM INT_REM_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let D448_EXPROJECTIVE_NEG = prove
 (`!P X Y Z W X' W'.
     c448_exprojective P (X,Y,Z,W) /\
     (&X' + &X:int == &0) (mod &p_448) /\ (&W' + &W:int == &0) (mod &p_448)
     ==> c448_exprojective (group_inv edwards448_group P) (X',Y,Z,W')`,
  REWRITE_TAC[FORALL_PAIR_THM; c448_exprojective; EDWARDS448_GROUP;
              edwards_neg] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN REPEAT GEN_TAC THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&X' rem &p_448 = ring_neg (integer_mod_ring p_448)
                                   (&X rem &p_448) /\
                &W' rem &p_448 = ring_neg (integer_mod_ring p_448)
                                   (&W rem &p_448)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG]);;

let D448_ADD_LEMMA = prove
 (`!P Q X Y Z W XQ YQ ZQ WQ k XR YR ZR WR.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     c448_exprojective P (X,Y,Z,W) /\ c448_exprojective Q (XQ,YQ,ZQ,WQ) /\
     (&k:int == &d_448 * &WQ) (mod &p_448) /\
     (&XR:int == ((&X + &Y) * (&XQ + &YQ) - (&X * &XQ + &Y * &YQ)) *
                 (&Z * &ZQ - &W * &k)) (mod &p_448) /\
     (&YR:int == (&Z * &ZQ + &W * &k) * (&Y * &YQ - &X * &XQ))
     (mod &p_448) /\
     (&ZR:int == (&Z * &ZQ - &W * &k) * (&Z * &ZQ + &W * &k))
     (mod &p_448) /\
     (&WR:int == ((&X + &Y) * (&XQ + &YQ) - (&X * &XQ + &Y * &YQ)) *
                 (&Y * &YQ - &X * &XQ)) (mod &p_448)
     ==> c448_exprojective (group_mul edwards448_group P Q) (XR,YR,ZR,WR)`,
  REWRITE_TAC[c448_exprojective] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&X rem &p_448`; `&Y rem &p_448`; `&Z rem &p_448`; `&W rem &p_448`;
    `FST(Q:int#int)`; `SND(Q:int#int)`;
    `&XQ rem &p_448`; `&YQ rem &p_448`; `&ZQ rem &p_448`; `&WQ rem &p_448`]
   EDWARDS_EXPROJADD) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[C448_FIELD_FACTS] THEN
    ASM_SIMP_TAC[C448_CARRIER_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_exprojadd; INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN C448_CONG_TAC);;

let D448_EXPROJECTIVE_NEUTRAL = prove
 (`c448_exprojective (group_id edwards448_group) (0,1,1,0)`,
  REWRITE_TAC[c448_exprojective; EDWARDS448_GROUP; edwards_0] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let D448_NEG_WITNESS = prove
 (`!w. (&((p_448 - 1) * w) + &w:int == &0) (mod &p_448)`,
  GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_ADD] THEN
  SUBGOAL_THEN `(p_448 - 1) * w + w = p_448 * w` SUBST1_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

let D448_DOUBLE_ZPOW = prove
 (`!Q G0 a b.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b)) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q (&2 * a))
             (group_zpow edwards448_group G0 (&2 * b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_MUL_ZPOW; ABELIAN_EDWARDS448_GROUP;
               GROUP_ZPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_2; GROUP_MUL; GROUP_ZPOW]);;

let D448_ADD_ZPOW_LEFT = prove
 (`!Q G0 a b d.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_zpow edwards448_group Q d) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q (a + d))
             (group_zpow edwards448_group G0 b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MP_TAC ABELIAN_EDWARDS448_GROUP THEN REWRITE_TAC[abelian_group] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let D448_ADD_ZPOW_RIGHT = prove
 (`!Q G0 a b d.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_zpow edwards448_group G0 d) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q a)
             (group_zpow edwards448_group G0 (b + d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let D448_SIGNED_ENTRY = prove
 (`!Q idx d.
        Q IN group_carrier edwards448_group /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1)))
        ==> (if d < &0
             then group_inv edwards448_group
                   (group_pow edwards448_group Q (2 * idx + 1))
             else group_pow edwards448_group Q (2 * idx + 1)) =
            group_zpow edwards448_group Q d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; INT_ARITH `~(&n:int < &0)`] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`]);;

(* ------------------------------------------------------------------------- *)
(* The representations of points and the point steps, in congruence form     *)
(* (radix-2^28 values modulo p_448), on top of c448_exprojective,            *)
(* c448_niels, c28_selrep, c28_dblpost and c28_maddpost of the proofs of     *)
(* edwards448_scalarmulbase. As in the proof of                              *)
(* edwards448_scalarmuldouble_VARIABLE_TIME_alt, the representations of the  *)
(* multiples of the input point have a guard ok: the limb bounds hold        *)
(* unconditionally, the projective facts only if ok (that the input point is *)
(* in the group).                                                            *)
(* ------------------------------------------------------------------------- *)

(* The accumulator: extended X, Y, Z, T (all point operations give the       *)
(* extended coordinate, so there is no separate projective form).            *)

let d28_accrep = define
 `d28_accrep ok P (x,y,z,t) <=>
    r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
    r28_bounded 268437503 z /\ r28_bounded 268437503 t /\
    (ok ==> c448_exprojective P
             (r28_value x,r28_value y,r28_value z,r28_value t))`;;

(* An entry (X, Y, K, Z) of the table of odd multiples of P, K = d * T. *)

let d28_pentry = define
 `d28_pentry ok P (x,y,k,z) <=>
    r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
    r28_bounded 268437503 k /\ r28_bounded 268437503 z /\
    (ok ==> ?w. c448_exprojective P (r28_value x,r28_value y,r28_value z,w) /\
                (&(r28_value k):int == &d_448 * &w) (mod &p_448))`;;

(* The selected (possibly negated) P-table entry. *)

let d28_pselrep = define
 `d28_pselrep ok P (x,y,k,z) <=>
    r28_bounded 536870910 x /\ r28_bounded 268437503 y /\
    r28_bounded 536870910 k /\ r28_bounded 268437503 z /\
    (ok ==> ?w. c448_exprojective P (r28_value x,r28_value y,r28_value z,w) /\
                (&(r28_value k):int == &d_448 * &w) (mod &p_448))`;;

(* The postcondition of the extended addition of a selected P-table entry    *)
(* (five pair products: (a, b) = (X1 X2, Y1 Y2), (u, v) = (Y1 X2, X1 Y2),    *)
(* (c, dz) = (T1 K2, Z1 Z2), then e = u + v, f = dz - c, g = dz + c,         *)
(* h = b - a and (X3, Y3, Z3, T3) = (e f, g h, g f, e h)).                   *)

let d28_addpost = define
 `d28_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,t3) <=>
    r28_bounded 268437503 x3 /\ r28_bounded 268437503 y3 /\
    r28_bounded 268437503 z3 /\ r28_bounded 268437503 t3 /\
    (&(r28_value x3):int ==
     (&(r28_value y) * &(r28_value sx) + &(r28_value x) * &(r28_value sy)) *
     (&(r28_value z) * &(r28_value sz) - &(r28_value t) * &(r28_value sk)))
    (mod &p_448) /\
    (&(r28_value y3):int ==
     (&(r28_value z) * &(r28_value sz) + &(r28_value t) * &(r28_value sk)) *
     (&(r28_value y) * &(r28_value sy) - &(r28_value x) * &(r28_value sx)))
    (mod &p_448) /\
    (&(r28_value z3):int ==
     (&(r28_value z) * &(r28_value sz) + &(r28_value t) * &(r28_value sk)) *
     (&(r28_value z) * &(r28_value sz) - &(r28_value t) * &(r28_value sk)))
    (mod &p_448) /\
    (&(r28_value t3):int ==
     (&(r28_value y) * &(r28_value sx) + &(r28_value x) * &(r28_value sy)) *
     (&(r28_value y) * &(r28_value sy) - &(r28_value x) * &(r28_value sx)))
    (mod &p_448)`;;

(* ------------------------------------------------------------------------- *)
(* The point steps on the representations.                                   *)
(* ------------------------------------------------------------------------- *)

let D28_ACCREP_NEUTRAL = prove
 (`!ok. d28_accrep ok (group_id edwards448_group) (0,1,1,0)`,
  GEN_TAC THEN MP_TAC C28_ACCREP_NEUTRAL THEN
  REWRITE_TAC[c28_accrep; d28_accrep] THEN SIMP_TAC[]);;

let D28_ACCREP_DBL = prove
 (`!ok P x y z t x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_accrep ok P (x,y,z,t) /\ c28_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> d28_accrep ok (group_mul edwards448_group P P) (x3,y3,z3,t3)`,
  REWRITE_TAC[d28_accrep; c28_dblpost] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r28_value x`; `r28_value y`; `r28_value z`; `r28_value t`] THEN
  ASM_REWRITE_TAC[]);;

(* A congruence goal (&x == e) (mod n) from the congruence assumption        *)
(* (&x == e') (mod n) with e = e' as polynomials.                            *)

let D28_CONG_TAC : tactic = fun (asl,w as gl) ->
  let pat = `(a:int == b) (mod n)` in
  let tgt = lhand(rator w) in
  let ths = map snd (filter (fun (_,th) ->
      let c = concl th in
      can (term_match [] pat) c && lhand(rator c) = tgt) asl) in
  (POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY MP_TAC ths THEN
   CONV_TAC INTEGER_RULE) gl;;

let D28_ACCREP_ADD = prove
 (`!ok P Q x y z t sx sy sk sz x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group /\
             Q IN group_carrier edwards448_group) /\
     d28_accrep ok P (x,y,z,t) /\ d28_pselrep ok Q (sx,sy,sk,sz) /\
     d28_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,t3)
     ==> d28_accrep ok (group_mul edwards448_group P Q) (x3,y3,z3,t3)`,
  REWRITE_TAC[d28_accrep; d28_pselrep; d28_addpost] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC D448_ADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r28_value x`; `r28_value y`; `r28_value z`; `r28_value t`;
    `r28_value sx`; `r28_value sy`; `r28_value sz`; `w:num`;
    `r28_value sk`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN D28_CONG_TAC);;

let D28_ACCREP_MADD = prove
 (`!ok P Q x y z t sx sy sk x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     Q IN group_carrier edwards448_group /\
     d28_accrep ok P (x,y,z,t) /\ c28_selrep Q (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> d28_accrep ok (group_mul edwards448_group P Q) (x3,y3,z3,t3)`,
  REWRITE_TAC[d28_accrep; c28_selrep; c28_maddpost] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r28_value x`; `r28_value y`; `r28_value z`; `r28_value t`;
    `r28_value sx`; `r28_value sy`; `r28_value sk`] THEN
  ASM_REWRITE_TAC[]);;

(* A table entry from the accumulator and k = t * d (from pmul). *)

let D28_PENTRY_STORE = prove
 (`!ok P x y z t k.
     d28_accrep ok P (x,y,z,t) /\ r28_bounded 268437503 k /\
     (&(r28_value k):int == &(r28_value t) * &d_448) (mod &p_448)
     ==> d28_pentry ok P (x,y,k,z)`,
  REWRITE_TAC[d28_accrep; d28_pentry] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r28_value t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl)) THEN
  CONV_TAC INTEGER_RULE);;

(* The selection of the doubled point itself (sel_from_acc). *)

let D28_PSEL_ACC = prove
 (`!ok P x y z t k.
     d28_accrep ok P (x,y,z,t) /\ r28_bounded 268437503 k /\
     (&(r28_value k):int == &(r28_value t) * &d_448) (mod &p_448)
     ==> d28_pselrep ok P (x,y,k,z)`,
  REWRITE_TAC[d28_accrep; d28_pselrep; r28_bounded] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
  EXISTS_TAC `r28_value t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl)) THEN
  CONV_TAC INTEGER_RULE);;

(* The selection of a P-table entry, negated under nb. *)

let D28_PSEL = prove
 (`!ok P x y k z sx sk nb.
     d28_pentry ok P (x,y,k,z) /\
     r28_bounded 536870910 sx /\
     r28_bounded 536870910 sk /\
     (&(r28_value sx):int == (if nb then -- &1 else &1) * &(r28_value x))
     (mod &p_448) /\
     (&(r28_value sk):int == (if nb then -- &1 else &1) * &(r28_value k))
     (mod &p_448)
     ==> d28_pselrep ok (if nb then group_inv edwards448_group P else P)
                      (sx,y,sk,z)`,
  REWRITE_TAC[d28_pentry; d28_pselrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (is_cond o lhand o rand o rator o concl))) THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[INT_MUL_LID] THEN
  REPEAT DISCH_TAC THENL
   [EXISTS_TAC `(p_448 - 1) * w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC D448_EXPROJECTIVE_NEG THEN
      MAP_EVERY EXISTS_TAC [`r28_value x`; `w:num`] THEN
      ASM_REWRITE_TAC[D448_NEG_WITNESS] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
      CONV_TAC INTEGER_RULE;
      MP_TAC(SPEC `w:num` D448_NEG_WITNESS) THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
      CONV_TAC INTEGER_RULE];
    EXISTS_TAC `w:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC D448_EXPROJECTIVE_CONG THEN
      MAP_EVERY EXISTS_TAC
       [`r28_value x`; `r28_value y`; `r28_value z`; `w:num`] THEN
      ASM_REWRITE_TAC[INT_CONG_REFL];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
      CONV_TAC INTEGER_RULE]]);;

(* The selection of a B-table entry (in Niels form), negated under nb. *)

let D28_BSEL = prove
 (`!Q x y k sx sk nb.
     r28_bounded 268435455 y /\
     c448_niels Q (r28_value x,r28_value y,r28_value k) /\
     r28_bounded 536870910 sx /\
     r28_bounded 536870910 sk /\
     (&(r28_value sx):int == (if nb then -- &1 else &1) * &(r28_value x))
     (mod &p_448) /\
     (&(r28_value sk):int == (if nb then -- &1 else &1) * &(r28_value k))
     (mod &p_448)
     ==> c28_selrep (if nb then group_inv edwards448_group Q else Q)
                    (sx,y,sk)`,
  REWRITE_TAC[c28_selrep] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (is_cond o lhand o rand o rator o concl))) THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[INT_MUL_LID] THEN
  REPEAT DISCH_TAC THENL
   [MATCH_MP_TAC C448_NIELS_NEG THEN
    MAP_EVERY EXISTS_TAC [`r28_value x`; `r28_value k`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `c448_niels Q (r28_value x,r28_value y,r28_value k)` THEN
    REWRITE_TAC[c448_niels] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ; INT_REM_EQ] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
    CONV_TAC INTEGER_RULE]);;

(* The loaded affine input point (X, Y, Z = 1, T = x * y) represents the     *)
(* decoded point, whatever ok is.                                            *)

let D28_LOADPT_ACCREP = prove
 (`!ok P x y X Y Z T.
     paired (modular_decode (448,p_448)) (x,y) = P /\
     r28_bounded 268437503 X /\ r28_value X = x /\
     r28_bounded 268437503 Y /\ r28_value Y = y /\
     Z = 1 /\ r28_bounded 268437503 T /\
     (&(r28_value T):int == &x * &y) (mod &p_448)
     ==> d28_accrep ok P (X,Y,Z,T)`,
  REWRITE_TAC[d28_accrep] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[C28_R28_SMALL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC C448_FIRST_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `d_448 * x * y`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL; c448_niels] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `P:int#int`)) THEN
  REWRITE_TAC[paired; modular_decode; INT_OF_NUM_MUL; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The steps of the main loop on the accumulator                             *)
(*   group_mul (group_zpow P a) (group_zpow F_448 b):                        *)
(* the doubling, the addition of the signed P-table entry for the digit d    *)
(* and the mixed addition of the signed B-table entry for the digit d.       *)
(* ------------------------------------------------------------------------- *)

let D28_LOOP_DBL = prove
 (`!ok P a b x y z t x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_accrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z,t) /\
     c28_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> d28_accrep ok
          (group_mul edwards448_group
            (group_zpow edwards448_group P (&2 * a))
            (group_zpow edwards448_group F_448 (&2 * b)))
          (x3,y3,z3,t3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d28_accrep; c28_dblpost] THEN SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM D448_DOUBLE_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  MP_TAC(SPECL
   [`ok:bool`;
    `group_mul edwards448_group (group_zpow edwards448_group P a)
                                (group_zpow edwards448_group F_448 b)`;
    `x:num`; `y:num`; `z:num`; `t:num`;
    `x3:num`; `y3:num`; `z3:num`; `t3:num`] D28_ACCREP_DBL) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let D28_LOOP_PADD = prove
 (`!ok P a b d idx x y z t sx sy sk sz x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     d28_accrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z,t) /\
     d28_pselrep ok
      (if d < &0
       then group_inv edwards448_group
             (group_pow edwards448_group P (2 * idx + 1))
       else group_pow edwards448_group P (2 * idx + 1))
      (sx,sy,sk,sz) /\
     d28_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,t3)
     ==> d28_accrep ok
          (group_mul edwards448_group (group_zpow edwards448_group P (a + d))
                                      (group_zpow edwards448_group F_448 b))
          (x3,y3,z3,t3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d28_accrep; d28_pselrep; d28_addpost] THEN
    SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_SIMP_TAC[GSYM D448_ADD_ZPOW_LEFT; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  MP_TAC(ISPECL [`P:int#int`; `idx:num`; `d:int`] D448_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
  MP_TAC(SPECL
   [`ok:bool`;
    `group_mul edwards448_group (group_zpow edwards448_group P a)
                                (group_zpow edwards448_group F_448 b)`;
    `group_zpow edwards448_group P d`;
    `x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`;
    `sz:num`; `x3:num`; `y3:num`; `z3:num`; `t3:num`]
   D28_ACCREP_ADD) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let D28_LOOP_BADD = prove
 (`!ok P a b d idx x y z t sx sy sk x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     d28_accrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z,t) /\
     c28_selrep
      (if d < &0
       then group_inv edwards448_group
             (group_pow edwards448_group F_448 (2 * idx + 1))
       else group_pow edwards448_group F_448 (2 * idx + 1))
      (sx,sy,sk) /\
     c28_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> d28_accrep ok
          (group_mul edwards448_group
            (group_zpow edwards448_group P a)
            (group_zpow edwards448_group F_448 (b + d)))
          (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`F_448`; `idx:num`; `d:int`] D448_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_F448] THEN
  DISCH_THEN(SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `ok ==> group_mul edwards448_group
            (group_mul edwards448_group (group_zpow edwards448_group P a)
                                        (group_zpow edwards448_group F_448 b))
            (group_zpow edwards448_group F_448 d) =
           group_mul edwards448_group (group_zpow edwards448_group P a)
            (group_zpow edwards448_group F_448 (b + d))`
  MP_TAC THENL
   [ASM_SIMP_TAC[D448_ADD_ZPOW_RIGHT; GENERATOR_IN_GROUP_CARRIER_F448];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`ok:bool`;
    `group_mul edwards448_group (group_zpow edwards448_group P a)
                                (group_zpow edwards448_group F_448 b)`;
    `group_zpow edwards448_group F_448 d`;
    `x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`;
    `x3:num`; `y3:num`; `z3:num`; `t3:num`]
   D28_ACCREP_MADD) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[d28_accrep] THEN SIMP_TAC[]]);;

(* The precomputation: the odd multiples from P and P * P. *)

let D28_PRE_DBL = prove
 (`!ok P x y z t x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_accrep ok P (x,y,z,t) /\ c28_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> d28_accrep ok (group_pow edwards448_group P 2) (x3,y3,z3,t3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d28_accrep; c28_dblpost] THEN SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  MATCH_MP_TAC D28_ACCREP_DBL THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `z:num`; `t:num`] THEN
  ASM_REWRITE_TAC[]);;

let D28_PRE_ADD = prove
 (`!ok P j x y z t sx sy sk sz x3 y3 z3 t3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_accrep ok (group_pow edwards448_group P (2 * j + 1)) (x,y,z,t) /\
     d28_pselrep ok (group_pow edwards448_group P 2) (sx,sy,sk,sz) /\
     d28_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,t3)
     ==> d28_accrep ok (group_pow edwards448_group P (2 * (j + 1) + 1))
                     (x3,y3,z3,t3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d28_accrep; d28_pselrep; d28_addpost] THEN
    SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow edwards448_group P (2 * (j + 1) + 1) =
    group_mul edwards448_group (group_pow edwards448_group P (2 * j + 1))
                               (group_pow edwards448_group P 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC D28_ACCREP_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`;
    `sx:num`; `sy:num`; `sk:num`; `sz:num`] THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The pmul subroutine: stackpointer + 256 := [X1] * [X2] (one NEON pair     *)
(* product with equal lanes), for T := X * Y of the loaded point and         *)
(* K := T * d of the table entries.                                          *)
(* ------------------------------------------------------------------------- *)

let d28_pmul_goal mc = vsubst [mc,`mc:byte list`]
 `!ap bp stackpointer a b pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1380) (stackpointer,2144)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X1 s = ap /\ read X2 s = bp /\
               read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (ap,8) s = a /\
               bignum_from_memory (bp,8) s = b /\
               r28_bounded 268437503 a /\ r28_bounded 268437503 b)
          (\s. read PC s = returnaddress /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add stackpointer (word 256),8) s) /\
               (&(r28_value(bignum_from_memory
                  (word_add stackpointer (word 256),8) s)):int ==
                &(r28_value a) * &(r28_value b))
               (mod &p_448))
          (MAYCHANGE [PC; X1; X2] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 256),64);
                      memory :> bytes(word_add stackpointer (word 1184),
                                      960)])`;;

let D28_PMUL_START_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  R28_DIGITIZE_TAC "a_" `bignum_from_memory (ap,8) s0` THEN
  R28_DIGITIZE_TAC "b_" `bignum_from_memory (bp,8) s0` THEN
  (fun g -> n28_stepcount := 0;
            r28_fes := [("A", c28_atoms "a_"); ("B", c28_atoms "b_")];
            n28_reset(); r28_merged := []; s28_insts := []; r28_sinst := [];
            c28_keep := [];
            ALL_TAC g);;

let D28_PMUL_TAC execth hints =
  D28_PMUL_START_TAC THEN
  C28_MHINTS_TAC execth 0 hints THEN
  R28_STEPS_TAC execth [345] THEN
  ENSURES_FINAL_STATE_TAC THEN R28_FINISH_TAC;;

let D28_PMUL_CORRECT = time prove
 (d28_pmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_pmul_mc`,
  D28_PMUL_TAC D28_PMUL_EXEC d28_pmul_hints);;

(* ------------------------------------------------------------------------- *)
(* The dbl subroutine, that of edwards448_scalarmulbase: the doubling of the *)
(* accumulator (projective input X, Y, Z at st = X0, extended output X, Y,   *)
(* Z, T at st).                                                              *)
(* ------------------------------------------------------------------------- *)

let D28_DBL_CORRECT = time prove
 (c28_dbl_goal `edwards448_scalarmuldouble_VARIABLE_TIME_dbl_mc`,
  C28_DBL_TAC D28_DBL_EXEC d28_dbl_hints);;

(* ------------------------------------------------------------------------- *)
(* The add subroutine: ACC (X, Y, Z, T at st) := ACC + SEL (X2, Y2,          *)
(* K2 = d * T2, Z2 at st + 256), with five NEON pair products.               *)
(* ------------------------------------------------------------------------- *)

let d28_add_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z t sx sy sk sz pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,7380) (stackpointer,2144) /\
     nonoverlapping (word pc,7380) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               bignum_from_memory (word_add st (word 256),8) s = sx /\
               bignum_from_memory (word_add st (word 320),8) s = sy /\
               bignum_from_memory (word_add st (word 384),8) s = sk /\
               bignum_from_memory (word_add st (word 448),8) s = sz /\
               r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
               r28_bounded 268437503 z /\ r28_bounded 268437503 t /\
               r28_bounded 536870910 sx /\ r28_bounded 268437503 sy /\
               r28_bounded 536870910 sk /\ r28_bounded 268437503 sz)
          (\s. read PC s = returnaddress /\
               r28_bounded 268437503 (bignum_from_memory (st,8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r28_bounded 268437503
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r28_value(bignum_from_memory (st,8) s)):int ==
                (&(r28_value y) * &(r28_value sx) +
                 &(r28_value x) * &(r28_value sy)) *
                (&(r28_value z) * &(r28_value sz) -
                 &(r28_value t) * &(r28_value sk)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r28_value z) * &(r28_value sz) +
                 &(r28_value t) * &(r28_value sk)) *
                (&(r28_value y) * &(r28_value sy) -
                 &(r28_value x) * &(r28_value sx)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r28_value z) * &(r28_value sz) +
                 &(r28_value t) * &(r28_value sk)) *
                (&(r28_value z) * &(r28_value sz) -
                 &(r28_value t) * &(r28_value sk)))
               (mod &p_448) /\
               (&(r28_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                (&(r28_value y) * &(r28_value sx) +
                 &(r28_value x) * &(r28_value sy)) *
                (&(r28_value y) * &(r28_value sy) -
                 &(r28_value x) * &(r28_value sx)))
               (mod &p_448))
          (MAYCHANGE [PC; X4; X5] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,256)])`;;

let D28_ADD_START_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  R28_DIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  R28_DIGITIZE_TAC "y_" `bignum_from_memory (word_add st (word 64),8) s0` THEN
  R28_DIGITIZE_TAC "z_" `bignum_from_memory (word_add st (word 128),8) s0` THEN
  R28_DIGITIZE_TAC "t_" `bignum_from_memory (word_add st (word 192),8) s0` THEN
  R28_DIGITIZE_TAC "sx_"
    `bignum_from_memory (word_add st (word 256),8) s0` THEN
  R28_DIGITIZE_TAC "sy_"
    `bignum_from_memory (word_add st (word 320),8) s0` THEN
  R28_DIGITIZE_TAC "sk_"
    `bignum_from_memory (word_add st (word 384),8) s0` THEN
  R28_DIGITIZE_TAC "sz_"
    `bignum_from_memory (word_add st (word 448),8) s0` THEN
  (fun g -> n28_stepcount := 0;
            r28_fes := [("X", c28_atoms "x_"); ("Y", c28_atoms "y_");
                        ("Z", c28_atoms "z_"); ("T", c28_atoms "t_");
                        ("SX", c28_atoms "sx_"); ("SY", c28_atoms "sy_");
                        ("SK", c28_atoms "sk_"); ("SZ", c28_atoms "sz_")];
            n28_reset(); r28_merged := []; s28_insts := []; r28_sinst := [];
            c28_keep := [];
            ALL_TAC g);;

let D28_ADD_TAC execth hints =
  D28_ADD_START_TAC THEN
  C28_MHINTS_TAC execth 0 hints THEN
  R28_STEPS_TAC execth [1845] THEN
  ENSURES_FINAL_STATE_TAC THEN R28_FINISH_TAC;;

let D28_ADD_CORRECT = time prove
 (d28_add_goal `edwards448_scalarmuldouble_VARIABLE_TIME_add_mc`,
  D28_ADD_TAC D28_ADD_EXEC d28_add_hints);;

(* ------------------------------------------------------------------------- *)
(* The madd subroutine, the mixed addition of edwards448_scalarmulbase       *)
(* without the table scan: ACC (X, Y, Z, T at st) := ACC + SEL (x2, y2,      *)
(* k2 = d * x2 * y2 at st + 256).                                            *)
(* ------------------------------------------------------------------------- *)

let d28_madd_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z t sx sy sk pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,6112) (stackpointer,2144) /\
     nonoverlapping (word pc,6112) (st,512) /\
     nonoverlapping (st,512) (stackpointer,256) /\
     nonoverlapping (st,512) (word_add stackpointer (word 1184),960)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               bignum_from_memory (word_add st (word 256),8) s = sx /\
               bignum_from_memory (word_add st (word 320),8) s = sy /\
               bignum_from_memory (word_add st (word 384),8) s = sk /\
               r28_bounded 268437503 x /\ r28_bounded 268437503 y /\
               r28_bounded 268437503 z /\ r28_bounded 268437503 t /\
               r28_bounded 536870910 sx /\ r28_bounded 268435455 sy /\
               r28_bounded 536870910 sk)
          (\s. read PC s = returnaddress /\
               c28_maddpost (x,y,z,t) (sx,sy,sk)
                (bignum_from_memory (st,8) s,
                 bignum_from_memory (word_add st (word 64),8) s,
                 bignum_from_memory (word_add st (word 128),8) s,
                 bignum_from_memory (word_add st (word 192),8) s))
          (MAYCHANGE [PC; X4; X5] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                      Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                      Q24; Q25; Q26; Q27; Q28] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,256);
                      memory :> bytes(word_add stackpointer (word 1184),960);
                      memory :> bytes(st,256)])`;;

let D28_MADD_START_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; c28_maddpost] THEN
  REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  R28_DIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  R28_DIGITIZE_TAC "y_" `bignum_from_memory (word_add st (word 64),8) s0` THEN
  R28_DIGITIZE_TAC "z_" `bignum_from_memory (word_add st (word 128),8) s0` THEN
  R28_DIGITIZE_TAC "t_" `bignum_from_memory (word_add st (word 192),8) s0` THEN
  R28_DIGITIZE_TAC "sx_"
    `bignum_from_memory (word_add st (word 256),8) s0` THEN
  R28_DIGITIZE_TAC "sy_"
    `bignum_from_memory (word_add st (word 320),8) s0` THEN
  R28_DIGITIZE_TAC "sk_"
    `bignum_from_memory (word_add st (word 384),8) s0` THEN
  (fun g -> n28_stepcount := 0;
            r28_fes := [("X", c28_atoms "x_"); ("Y", c28_atoms "y_");
                        ("Z", c28_atoms "z_"); ("T", c28_atoms "t_");
                        ("SX", c28_atoms "sx_"); ("SY", c28_atoms "sy_");
                        ("SK", c28_atoms "sk_")];
            n28_reset(); r28_merged := []; s28_insts := []; r28_sinst := [];
            c28_keep := [];
            ALL_TAC g);;

let D28_MADD_TAC execth hints =
  D28_MADD_START_TAC THEN
  C28_MHINTS_TAC execth 0 hints THEN
  R28_STEPS_TAC execth [1528] THEN
  ENSURES_FINAL_STATE_TAC THEN R28_FINISH_TAC;;

let D28_MADD_CORRECT = time prove
 (d28_madd_goal `edwards448_scalarmuldouble_VARIABLE_TIME_madd_mc`,
  D28_MADD_TAC D28_MADD_EXEC d28_madd_hints);;

(* ------------------------------------------------------------------------- *)
(* The selections selp (P-table entry X, Y, K, Z at X1, 256 bytes) and selb  *)
(* (B-table entry x, y, k at X1, 192 bytes) into SEL at st + 256, with X (x) *)
(* and K (k) replaced by 2 p - X, 2 p - K limbwise (radix-2^28 limbs, the    *)
(* 32-bit halves of the words) if X2 = -1.                                   *)
(* ------------------------------------------------------------------------- *)

(* the halves of c - x for a word constant c with halves c0, c1 and a word
   x with smaller halves, in additive form *)
let D28_NEGW_ADD_GEN = prove
 (`!c0 c1 x:int64.
     val x MOD 2 EXP 32 <= c0 /\ val x DIV 2 EXP 32 <= c1 /\
     c0 < 2 EXP 32 /\ c1 < 2 EXP 32
     ==> val(word_sub (word(c0 + 2 EXP 32 * c1)) x) MOD 2 EXP 32 +
         val x MOD 2 EXP 32 = c0 /\
         val(word_sub (word(c0 + 2 EXP 32 * c1)) x) DIV 2 EXP 32 +
         val x DIV 2 EXP 32 = c1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `c1:num`; `T`; `val(x:int64)`]
    C28_NEGW_HALVES_GEN) THEN
  ASM_REWRITE_TAC[c448_negw; WORD_VAL; VAL_BOUND_64] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let D28_NEGW_ADD = prove
 (`(!x:int64.
      val x MOD 2 EXP 32 <= 536870910 /\ val x DIV 2 EXP 32 <= 536870910
      ==> val(word_sub (word 2305843001160630270) x) MOD 2 EXP 32 +
          val x MOD 2 EXP 32 = 536870910 /\
          val(word_sub (word 2305843001160630270) x) DIV 2 EXP 32 +
          val x DIV 2 EXP 32 = 536870910) /\
   (!x:int64.
      val x MOD 2 EXP 32 <= 536870908 /\ val x DIV 2 EXP 32 <= 536870910
      ==> val(word_sub (word 2305843001160630268) x) MOD 2 EXP 32 +
          val x MOD 2 EXP 32 = 536870908 /\
          val(word_sub (word 2305843001160630268) x) DIV 2 EXP 32 +
          val x DIV 2 EXP 32 = 536870910)`,
  SUBGOAL_THEN `2305843001160630270 = 536870910 + 2 EXP 32 * 536870910 /\
                2305843001160630268 = 536870908 + 2 EXP 32 * 536870910`
   (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC D28_NEGW_ADD_GEN THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* abbreviate the subterms a MOD 2 EXP 32 and a DIV 2 EXP 32 of the goal *)
let D28_ABBREV_HALVES_TAC : tactic = fun (asl,w as gl) ->
  let tms = setify (find_terms (fun t ->
     (is_binary "MOD" t || is_binary "DIV" t) &&
     rand t = `2 EXP 32`) w) in
  MAP_EVERY (fun t -> ABBREV_TAC (mk_eq(genvar `:num`,t))) tms gl;;

let D28_NEG2P_LEMMA = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7:int64.
     val x0 MOD 2 EXP 32 <= 536870910 /\ val x0 DIV 2 EXP 32 <= 536870910 /\
     val x1 MOD 2 EXP 32 <= 536870910 /\ val x1 DIV 2 EXP 32 <= 536870910 /\
     val x2 MOD 2 EXP 32 <= 536870910 /\ val x2 DIV 2 EXP 32 <= 536870910 /\
     val x3 MOD 2 EXP 32 <= 536870910 /\ val x3 DIV 2 EXP 32 <= 536870910 /\
     val x4 MOD 2 EXP 32 <= 536870908 /\ val x4 DIV 2 EXP 32 <= 536870910 /\
     val x5 MOD 2 EXP 32 <= 536870910 /\ val x5 DIV 2 EXP 32 <= 536870910 /\
     val x6 MOD 2 EXP 32 <= 536870910 /\ val x6 DIV 2 EXP 32 <= 536870910 /\
     val x7 MOD 2 EXP 32 <= 536870910 /\ val x7 DIV 2 EXP 32 <= 536870910
     ==> r28_value(bignum_of_wordlist
          [word_sub (word 2305843001160630270) x0;
           word_sub (word 2305843001160630270) x1;
           word_sub (word 2305843001160630270) x2;
           word_sub (word 2305843001160630270) x3;
           word_sub (word 2305843001160630268) x4;
           word_sub (word 2305843001160630270) x5;
           word_sub (word 2305843001160630270) x6;
           word_sub (word 2305843001160630270) x7]) +
         r28_value(bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7]) =
         2 * p_448 /\
         r28_bounded 536870910
          (bignum_of_wordlist
          [word_sub (word 2305843001160630270) x0;
           word_sub (word 2305843001160630270) x1;
           word_sub (word 2305843001160630270) x2;
           word_sub (word 2305843001160630270) x3;
           word_sub (word 2305843001160630268) x4;
           word_sub (word 2305843001160630270) x5;
           word_sub (word 2305843001160630270) x6;
           word_sub (word 2305843001160630270) x7])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[r28_value; r28_bounded] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV) THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  MP_TAC(end_itlist CONJ
   (map (fun (v,j) ->
      let th = if j = 4 then CONJUNCT2 D28_NEGW_ADD
               else CONJUNCT1 D28_NEGW_ADD in
      SPEC (mk_var(v,`:int64`)) th)
    ["x0",0; "x1",1; "x2",2; "x3",3; "x4",4; "x5",5; "x6",6; "x7",7])) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p_448] THEN
  D28_ABBREV_HALVES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let D28_SEL_CONG = prove
 (`!a b:num nb.
     (if nb then a + b = 2 * p_448 else a = b)
     ==> (&a:int == (if nb then -- &1 else &1) * &b) (mod &p_448)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `nb:bool` THEN
  REWRITE_TAC[INT_MUL_LID] THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INT_CONG; INT_ARITH `a - --(&1) * b:int = a + b`] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

let d28_selp_goal mc = vsubst [mc,`mc:byte list`]
 `!st tab x y k z nb pc returnaddress.
     nonoverlapping (word pc,296) (word_add st (word 256),256) /\
     nonoverlapping (tab,256) (word_add st (word 256),256)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = tab /\
               read X2 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               bignum_from_memory (tab,8) s = x /\
               bignum_from_memory (word_add tab (word 64),8) s = y /\
               bignum_from_memory (word_add tab (word 128),8) s = k /\
               bignum_from_memory (word_add tab (word 192),8) s = z /\
               r28_bounded 268437503 x /\
               r28_bounded 268437503 k)
          (\s. read PC s = returnaddress /\
               r28_bounded 536870910
                (bignum_from_memory (word_add st (word 256),8) s) /\
               (&(r28_value(bignum_from_memory
                   (word_add st (word 256),8) s)):int ==
                (if nb then -- &1 else &1) * &(r28_value x)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 320),8) s = y /\
               r28_bounded 536870910
                (bignum_from_memory (word_add st (word 384),8) s) /\
               (&(r28_value(bignum_from_memory
                   (word_add st (word 384),8) s)):int ==
                (if nb then -- &1 else &1) * &(r28_value k)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 448),8) s = z)
          (MAYCHANGE [PC; X1; X2; X4; X5; X6; X7] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),256)])`;;

let d28_selb_goal mc = vsubst [mc,`mc:byte list`]
 `!st tab x y k nb pc returnaddress.
     nonoverlapping (word pc,264) (word_add st (word 256),192) /\
     nonoverlapping (tab,192) (word_add st (word 256),192)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = tab /\
               read X2 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               bignum_from_memory (tab,8) s = x /\
               bignum_from_memory (word_add tab (word 64),8) s = y /\
               bignum_from_memory (word_add tab (word 128),8) s = k /\
               r28_bounded 268437503 x /\
               r28_bounded 268437503 k)
          (\s. read PC s = returnaddress /\
               r28_bounded 536870910
                (bignum_from_memory (word_add st (word 256),8) s) /\
               (&(r28_value(bignum_from_memory
                   (word_add st (word 256),8) s)):int ==
                (if nb then -- &1 else &1) * &(r28_value x)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 320),8) s = y /\
               r28_bounded 536870910
                (bignum_from_memory (word_add st (word 384),8) s) /\
               (&(r28_value(bignum_from_memory
                   (word_add st (word 384),8) s)):int ==
                (if nb then -- &1 else &1) * &(r28_value k)) (mod &p_448))
          (MAYCHANGE [PC; X1; X2; X4; X5; X6; X7] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

(* the bounds of the input words from r28_bounded 268437503 *)
let D28_ACC_SEL_BOUND = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7:int64.
     r28_bounded 268437503 (bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7])
     ==> r28_bounded 536870910
          (bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7]) /\
         val x0 MOD 2 EXP 32 <= 536870910 /\
         val x0 DIV 2 EXP 32 <= 536870910 /\
         val x1 MOD 2 EXP 32 <= 536870910 /\
         val x1 DIV 2 EXP 32 <= 536870910 /\
         val x2 MOD 2 EXP 32 <= 536870910 /\
         val x2 DIV 2 EXP 32 <= 536870910 /\
         val x3 MOD 2 EXP 32 <= 536870910 /\
         val x3 DIV 2 EXP 32 <= 536870910 /\
         val x4 MOD 2 EXP 32 <= 536870908 /\
         val x4 DIV 2 EXP 32 <= 536870910 /\
         val x5 MOD 2 EXP 32 <= 536870910 /\
         val x5 DIV 2 EXP 32 <= 536870910 /\
         val x6 MOD 2 EXP 32 <= 536870910 /\
         val x6 DIV 2 EXP 32 <= 536870910 /\
         val x7 MOD 2 EXP 32 <= 536870910 /\
         val x7 DIV 2 EXP 32 <= 536870910`,
  REPEAT GEN_TAC THEN REWRITE_TAC[r28_bounded] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV) THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  D28_ABBREV_HALVES_TAC THEN ARITH_TAC);;

let D28_SEL_TAC execth nsteps names =
  let wl p = mk_list(map (fun i -> mk_var(p^"_"^string_of_int i,`:int64`))
                         (0--7),`:int64`) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  BOOL_CASES_TAC `nb:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; INT_MUL_LID] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,off) ->
    let tm = if off = 0 then `bignum_from_memory (tab,8) s0` else
      subst [mk_small_numeral off,`k:num`]
       `bignum_from_memory (word_add tab (word k),8) s0` in
    BIGNUM_LDIGITIZE_TAC (v^"_") tm) names THEN
  MAP_EVERY (fun (v,_) ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = mk_var(v,`:num`))))
    names THEN
  MAP_EVERY (fun p ->
    MP_TAC(SPECL (dest_list(wl p)) D28_ACC_SEL_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) ["x"; "k"] THEN
  ARM_STEPS_TAC execth (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRY(MAP_EVERY (fun p ->
    MP_TAC(SPECL (dest_list(wl p)) D28_NEG2P_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) ["x"; "k"]) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_binop `(+):num->num->num` (lhs(concl th))
    then MP_TAC(AP_TERM `int_of_num` th) else failwith "no")) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INTEGER_RULE;;

let D28_LOCAL_SELP_CORRECT = time prove
 (d28_selp_goal `edwards448_scalarmuldouble_VARIABLE_TIME_selp_mc`,
  D28_SEL_TAC D28_SELP_EXEC 74 ["x",0; "y",64; "k",128; "z",192]);;

let D28_LOCAL_SELB_CORRECT = time prove
 (d28_selb_goal `edwards448_scalarmuldouble_VARIABLE_TIME_selb_mc`,
  D28_SEL_TAC D28_SELB_EXEC 66 ["x",0; "y",64; "k",128]);;

(* ------------------------------------------------------------------------- *)
(* The wNAF digits for 449 digits (with the generic material of              *)
(* common/p384_scalarmuldouble.ml: wnaf_win, wnaf_digit, wnaf_bytes) and the *)
(* local recoding subroutine (that of the P-384 double scalar                *)
(* multiplications, for 449 digits of an 8-word scalar), as in the proof of  *)
(* edwards448_scalarmuldouble_VARIABLE_TIME_alt.                             *)
(* ------------------------------------------------------------------------- *)

(* The Horner partial sums of the 449 digits. *)

let wnaf_top448 = new_definition
 `wnaf_top448 w k j = isum (j..448) (\i. wnaf_digit w k i * &2 pow (i - j))`;;

let WNAF_TOP448_449 = prove
 (`!w k. wnaf_top448 w k 449 = &0`,
  REWRITE_TAC[wnaf_top448] THEN SIMP_TAC[WNAF_TOP_GEN_TRIV; ARITH]);;

let WNAF_TOP448_STEP = prove
 (`!w k j. j <= 448
           ==> wnaf_top448 w k j =
               &2 * wnaf_top448 w k (j + 1) + wnaf_digit w k j`,
  REWRITE_TAC[wnaf_top448; WNAF_TOP_GEN_STEP]);;

let WNAF_TOP448_0 = prove
 (`!w k. 2 <= w /\ k < 2 EXP 448 ==> wnaf_top448 w k 0 = &k`,
  REWRITE_TAC[wnaf_top448; WNAF_TOP_GEN_0]);;

(* Word lemmas for 449 digits. *)

let D448_ZF_449 = prove
 (`!i. i < 449
       ==> (val (word_add (word i) (word 18446744073709551168):int64) = 0 <=>
            i + 1 = 449)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 449 ==> i < 18446744073709551616`] THEN
  ASM_CASES_TAC `i = 448` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `i < 449 /\ ~(i = 448)
    ==> i + 18446744073709551168 < 18446744073709551616`] THEN
  ASM_ARITH_TAC);;

let D448_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 449
        ==> word_add
             (if ~(val (word_and (word (wnaf_win w k i)) (word 1):int64) = 0)
              then word_and (word (wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_RECODE_BIT;
               ARITH_RULE `i < 449 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; DMUL_VAL_WORD_AND_1] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

(* The recoding subroutine (27 instructions with the ret): out[j] = the      *)
(* digit j, j = 0, ..., 448, of the width-w wNAF of the 8-word k (whose top  *)
(* word is 0). Functional correctness and memory safety together, since      *)
(* the memory safety of the table lookups depends on the digits.             *)

let D448_LOCAL_RECODE_MEMSAFE = prove
 (`!out sc w k pc returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 448 /\
        nonoverlapping (out,449) (word pc,108) /\
        nonoverlapping (out,449) (sc,64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    edwards448_scalarmuldouble_VARIABLE_TIME_recode_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,8) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,449)) s = wnaf_bytes w k 449 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,64; out,449] [out,449])
             (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                         X13; X14] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,449)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_WHILE_PUP_TAC `449` `pc + 0x20` `pc + 0x64`
   `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
           read X5 s = word(2 EXP (w - 1)) /\
           read X7 s = word(wnaf_win w k i) /\ read X8 s = word i /\
           read X30 s = returnaddress /\
           read (memory :> bytes(sc,8 * 8)) s = k /\
           read (memory :> bytes(out,i)) s = wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,64; out,449] [out,449])) /\
          (read ZF s <=> i = 449)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES;
                  BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC D28_RECODE_EXEC (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[DMUL_WORD_JSHL_1;
                 ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                 DMUL_WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`; LE_1;
                 EXP_EQ_0; ARITH_EQ; WORD_AND_MASK_WORD; wnaf_win;
                 VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC D28_RECODE_EXEC (1--9) THEN
    SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 449 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X13 s9 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 8` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64
             (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES;
                  BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC D28_RECODE_EXEC (10--10) THEN
    SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X12 s10 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC D28_RECODE_EXEC (11--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[D448_RECODE_WIN; DMUL_RECODE_DIGIT; D448_ZF_449] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC D28_RECODE_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC D28_RECODE_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC]);;

let D448_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 448 /\
        nonoverlapping (out,449) (word pc,108) /\
        nonoverlapping (out,449) (sc,64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    edwards448_scalarmuldouble_VARIABLE_TIME_recode_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,8) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,449)) s = wnaf_bytes w k 449)
             (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                         X13; X14] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,449)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`out:int64`; `sc:int64`; `w:num`; `k:num`; `pc:num`;
                `returnaddress:int64`; `read events s`]
         D448_LOCAL_RECODE_MEMSAFE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The static data: the table of the odd multiples B, 3 B, ..., 127 B of the *)
(* basepoint (entry i at offset 192 * i: x, y and k = d * x * y mod p_448 of *)
(* (2 * i + 1) * B as 8 words each, word j holding the normalized radix-2^28 *)
(* limbs 2 j and 2 j + 1 in its halves), checked entry by entry, followed by *)
(* d_448 in the same form (offset 12288).                                    *)
(* ------------------------------------------------------------------------- *)

let D28_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab edwards448_scalarmuldouble_VARIABLE_TIME_table_data <=>
   read (memory :> bytes(tab,12352)) s =
     num_of_bytelist edwards448_scalarmuldouble_VARIABLE_TIME_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
              edwards448_scalarmuldouble_VARIABLE_TIME_table_data)]);;

(* |- c448_niels (group_pow edwards448_group F_448 (2 * i + 1)) (x,y,k),   *)
(* i = 0, ..., 63, with numerals: one doubling and 63 additions.           *)

let d28_btable_entries () =
  let f1 = EDWARDS448_COMB_F_THM in
  let f2 = EDWARDS448_COMB_ADD_RULE f1 f1 in
  let rec loop i acc =
    if i >= 64 then rev acc
    else loop (i + 1) (EDWARDS448_COMB_ADD_RULE (hd acc) f2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW] o c448_niels_rule)
      (loop 1 [f1]);;

let d28_btable_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,12352)) s = num_of_bytelist data
   ==> !i. i < 64
           ==> r28_bounded 268435455
                (bignum_from_memory (word_add wpc (word(192 * i)),8) s) /\
               r28_bounded 268435455
                (bignum_from_memory (word_add wpc (word(192 * i + 64)),8) s) /\
               r28_bounded 268435455
                (bignum_from_memory
                  (word_add wpc (word(192 * i + 128)),8) s) /\
               c448_niels (group_pow edwards448_group F_448 (2 * i + 1))
                (r28_value(bignum_from_memory
                   (word_add wpc (word(192 * i)),8) s),
                 r28_value(bignum_from_memory
                   (word_add wpc (word(192 * i + 64)),8) s),
                 r28_value(bignum_from_memory
                   (word_add wpc (word(192 * i + 128)),8) s))`;;

let d28_dconst_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,12352)) s = num_of_bytelist data
   ==> r28_bounded 268435455
        (bignum_from_memory (word_add wpc (word 12288),8) s) /\
       r28_value(bignum_from_memory (word_add wpc (word 12288),8) s) =
       d_448`;;

let D28_TABLE_READS_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith ("D28_TABLE_READS_TAC: read not found: " ^
                                  string_of_term tm)
    else failwith "D28_TABLE_READS_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[r28_value; r28_bounded] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV) THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV;;

let D28_BTABLE_LEMMA = time prove
 (d28_btable_goal edwards448_scalarmuldouble_VARIABLE_TIME_table_data,
  D28_TABLE_READS_TAC D28_BYTES_LOADED_DATA
    edwards448_scalarmuldouble_VARIABLE_TIME_table_data THEN
  REWRITE_TAC(d28_btable_entries ()));;

let D28_DCONST_LEMMA = time prove
 (d28_dconst_goal edwards448_scalarmuldouble_VARIABLE_TIME_table_data,
  D28_TABLE_READS_TAC D28_BYTES_LOADED_DATA
    edwards448_scalarmuldouble_VARIABLE_TIME_table_data THEN
  REWRITE_TAC[d_448] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The pieces of the main code: the copies (of K into T, of a point into its *)
(* table entry and of the accumulator into SEL), the load of the point       *)
(* (loadpt) and the end pieces of edwards448_scalarmulbase (to56, tozinv and *)
(* the final multiplications and reductions). The addresses are relative to  *)
(* SP = sp, with X0 = sp + 512.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The copies: field j (8 words) from sp + src_j to sp + dst_j.              *)
(* ------------------------------------------------------------------------- *)

let d28_spaddr n =
  if n = 0 then `sp:int64` else
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`sp:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral n));;

let d28_copy_goal mc len dst dlen fields =
  let n = length fields in
  let vs = map (fun i -> mk_var("v" ^ string_of_int i,`:num`)) (0--(n-1)) in
  let st = `s:armstate` in
  let bfm a = list_mk_comb(`bignum_from_memory`, [mk_pair(a,`8`); st]) in
  let pre = map2 (fun (so,_) v -> mk_eq(bfm (d28_spaddr so),v)) fields vs
  and post = map2 (fun (_,dof) v -> mk_eq(bfm (d28_spaddr dof),v))
               fields vs in
  let body = subst
    [mc,`mc:byte list`; mk_small_numeral len,`len:num`;
     d28_spaddr dst,`dd:int64`; mk_small_numeral dlen,`dl:num`;
     mk_abs(st,list_mk_conj pre),`pre_f:armstate->bool`;
     mk_abs(st,list_mk_conj post),`post_f:armstate->bool`]
   `aligned 16 sp /\
    nonoverlapping (word pc,len) (dd,dl)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read X0 s = word_add sp (word 512) /\ read SP s = sp /\
              pre_f s)
         (\s. read PC s = word(pc + len) /\ post_f s)
         (MAYCHANGE [PC; X4; X5; X6] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(dd,dl)])` in
  let body' = rand(concl(TOP_DEPTH_CONV BETA_CONV body)) in
  list_mk_forall(`sp:int64` :: vs @ [`pc:num`], body');;

let D28_COPY_TAC execth nsteps srcs =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (i,so) ->
    BIGNUM_LDIGITIZE_TAC ("c" ^ string_of_int i ^ "_")
      (list_mk_comb(`bignum_from_memory`,
         [mk_pair(d28_spaddr so,`8`); `s0:armstate`])))
    (zip (0--(length srcs - 1)) srcs) THEN
  MAP_EVERY (fun i ->
             let v = mk_var("v" ^ string_of_int i,`:num`) in
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    (0--(length srcs - 1)) THEN
  ARM_STEPS_TAC execth (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* kt_to_t: T := K (sp + 256) *)
let d28_kt_to_t_fields = [256,704];;

(* entry i: the entry at sp + 3056 + 256 i := (X, Y, K, Z) *)
let d28_entry_fields i =
  let e = 3056 + 256 * i in
  [512,e; 576,e + 64; 256,e + 128; 640,e + 192];;

(* sel_from_acc: SEL := (X, Y, K, Z) *)
let d28_sel_from_acc_fields = [512,768; 576,832; 256,896; 640,960];;

let D28_KT_TO_T_CORRECT = time prove
 (d28_copy_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_kt_to_t_mc`
   32 704 64 d28_kt_to_t_fields,
  D28_COPY_TAC D28_KT_TO_T_EXEC 8 (map fst d28_kt_to_t_fields));;

let D28_ENTRY_CORRECTS =
  map (fun (i,(mc,execth)) ->
         let len = if i = 0 then 132 else 136 in
         time prove
          (d28_copy_goal (lhs(concl mc)) len (3056 + 256 * i) 256
                         (d28_entry_fields i),
           D28_COPY_TAC execth (len / 4) (map fst (d28_entry_fields i))))
      (zip (0--3) (zip d28_entry_mcs D28_ENTRY_EXECS));;

let D28_SEL_FROM_ACC_CORRECT = time prove
 (d28_copy_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_sel_from_acc_mc`
   128 768 256 d28_sel_from_acc_fields,
  D28_COPY_TAC D28_SEL_FROM_ACC_EXEC 32
    (map fst d28_sel_from_acc_fields));;

(* ------------------------------------------------------------------------- *)
(* loadpt: X, Y := the 7-word coordinates of the point at the pointer at     *)
(* sp + 1024 in radix 2^28 (each radix-2^56 limb from the from7 split is     *)
(* split at bit 28 into the two 32-bit halves of a word), Z := 1.            *)
(* ------------------------------------------------------------------------- *)

let D28_DECODE_OR = prove
 (`!d:int64.
     word_or (word_and d (word 268435455)) (word_shl (word_ushr d 28) 32) =
     word_add (word_and d (word 268435455)) (word_shl (word_ushr d 28) 32)`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
  CONV_TAC WORD_BLAST);;

let D28_DECODE_LIMB = prove
 (`!d:int64.
     val d < 2 EXP 56
     ==> val(word_add (word_and d (word 268435455))
                      (word_shl (word_ushr d 28) 32)) MOD 2 EXP 32 =
         val d MOD 2 EXP 28 /\
         val(word_add (word_and d (word 268435455))
                      (word_shl (word_ushr d 28) 32)) DIV 2 EXP 32 =
         val d DIV 2 EXP 28 /\
         val d MOD 2 EXP 28 <= 268435455 /\
         val d DIV 2 EXP 28 <= 268435455 /\
         val d MOD 2 EXP 28 + 2 EXP 28 * val d DIV 2 EXP 28 = val d`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_and d (word 268435455):int64) = val d MOD 2 EXP 28 /\
                val(word_ushr d 28:int64) = val d DIV 2 EXP 28`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `268435455 = 2 EXP 28 - 1`;
                VAL_WORD_AND_MASK_WORD; VAL_WORD_USHR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`val(d:int64)`; `2 EXP 28`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `val(d:int64) DIV 2 EXP 28 < 2 EXP 28` MP_TAC THENL
   [UNDISCH_TAC `val(d:int64) < 2 EXP 56` THEN
    SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; DIMINDEX_64] THEN
  SPEC_TAC(`val(d:int64) MOD 2 EXP 28`, `a:num`) THEN
  SPEC_TAC(`val(d:int64) DIV 2 EXP 28`, `b:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(2 EXP 32 * b) MOD 2 EXP 64 = 2 EXP 32 * b /\
                (a + 2 EXP 32 * b) MOD 2 EXP 64 = a + 2 EXP 32 * b`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `b < 2 EXP 28` THEN
    UNDISCH_TAC `val(d:int64) = b * 2 EXP 28 + a /\ a < 2 EXP 28` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `a + 2 EXP 32 * b = b * 2 EXP 32 + a`] THEN
  SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `a < 2 EXP 32` ASSUME_TAC THENL
   [UNDISCH_TAC `val(d:int64) = b * 2 EXP 28 + a /\ a < 2 EXP 28` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; DIV_LT; ADD_CLAUSES] THEN
  UNDISCH_TAC `b < 2 EXP 28` THEN
  UNDISCH_TAC `val(d:int64) = b * 2 EXP 28 + a /\ a < 2 EXP 28` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let d28_loadpt_goal mc = vsubst [mc,`mc:byte list`]
 `!sp pt x y pc.
     aligned 16 sp /\
     nonoverlapping (word pc,392) (word_add sp (word 512),192) /\
     nonoverlapping (pt,112) (word_add sp (word 512),192)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = word_add sp (word 512) /\ read SP s = sp /\
               read (memory :> bytes64(word_add sp (word 1024))) s = pt /\
               bignum_from_memory (pt,7) s = x /\
               bignum_from_memory (word_add pt (word 56),7) s = y)
          (\s. read PC s = word(pc + 392) /\
               r28_bounded 268437503
                (bignum_from_memory (word_add sp (word 512),8) s) /\
               r28_value(bignum_from_memory (word_add sp (word 512),8) s) =
               x /\
               r28_bounded 268437503
                (bignum_from_memory (word_add sp (word 576),8) s) /\
               r28_value(bignum_from_memory (word_add sp (word 576),8) s) =
               y /\
               bignum_from_memory (word_add sp (word 640),8) s = 1)
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add sp (word 512),192)])`;;

let D28_LOADPT_TAC execth =
  let xs = map (fun i -> mk_var("x_" ^ string_of_int i, `:int64`)) (0--6)
  and ys = map (fun i -> mk_var("y_" ^ string_of_int i, `:int64`)) (0--6)
  and dxs = map (fun i -> mk_var("dx_" ^ string_of_int i, `:int64`)) (0--7)
  and dys = map (fun i -> mk_var("dy_" ^ string_of_int i, `:int64`)) (0--7) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (pt,7) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add pt (word 56),7) s0` THEN
  ARM_STEPS_TAC execth (1--98) THEN
  MP_TAC(SPECL xs R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL ys R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l)))
   (zip dxs (map (subst (zip xs r56_f7_vars)) r56_f7_limbs) @
    zip dys (map (subst (zip ys r56_f7_vars)) r56_f7_limbs)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[D28_DECODE_OR] THEN
  SUBGOAL_THEN
    `bignum_of_wordlist [word 1; word 0; word 0; word 0; word 0; word 0;
                         word 0; word 0] = 1`
   (fun th -> REWRITE_TAC[th]) THENL
  [REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN
   ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    (subst [mk_list(dxs,`:int64`),`l:int64 list`]
      `x = r56_value (bignum_of_wordlist l)`) SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    (subst [mk_list(dys,`:int64`),`l:int64 list`]
      `y = r56_value (bignum_of_wordlist l)`) SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[r28_value; r28_bounded; r56_value] THEN
  CONV_TAC(DEPTH_CONV C28_DIGIT_BIGDIGIT_CONV) THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  ASM_SIMP_TAC[D28_DECODE_LIMB;
               ARITH_RULE `x <= 268435455 ==> x <= 268437503`] THEN
  MAP_EVERY (fun d -> MP_TAC(funpow 4 CONJUNCT2 (MP (SPEC d D28_DECODE_LIMB)
         (ASSUME (mk_binop `(<):num->num->bool`
                  (mk_comb(`val:int64->num`, d)) `2 EXP 56`)))))
                    (dxs @ dys) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

let D28_LOADPT_CORRECT = time prove
 (d28_loadpt_goal `edwards448_scalarmuldouble_VARIABLE_TIME_loadpt_mc`,
  D28_LOADPT_TAC D28_LOADPT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The end pieces, the same code as in edwards448_scalarmulbase.             *)
(* ------------------------------------------------------------------------- *)

let D28_TO56_CORRECT = time prove
 (c28_to56_goal `edwards448_scalarmuldouble_VARIABLE_TIME_to56_mc`,
  C28_TO56_TAC D28_TO56_EXEC);;

let D28_TOZINV_CORRECT = time prove
 (c448_tozinv_goal `edwards448_scalarmuldouble_VARIABLE_TIME_tozinv_mc` 128,
  C448_TOZINV_TAC D28_TOZINV_EXEC
    `bignum_from_memory (word_add st (word 128),8) s0`);;

let D28_FINAL_MUL_CORRECT = time prove
 (c448_final_mul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_final_mc`,
  C448_FINAL_MUL_TAC D28_FINAL_EXEC d28_final_hints 598);;

let D28_TO7A_CORRECT = time prove
 (c448_to7full_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_final_mc` 2864 2392 192 0,
  C448_TO7FULL_TAC D28_FINAL_EXEC 192);;

let D28_TO7B_CORRECT = time prove
 (c448_to7full_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_final_mc` 2864 2628 256 56,
  C448_TO7FULL_TAC D28_FINAL_EXEC 256);;

(* ------------------------------------------------------------------------- *)
(* The simulation tactics of the local subroutines and pieces in the whole   *)
(* code, the table of P and the helper tactics for the digits.               *)
(* ------------------------------------------------------------------------- *)

let d28_cmc =
  SPECL [`pc:num`; `tables:num`] edwards448_scalarmuldouble_VARIABLE_TIME_mc;;

let D28_RECODE_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x1574,d28_recode_mc,D448_LOCAL_RECODE_CORRECT);;
let D28_DBL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x15e0,d28_dbl_mc,D28_DBL_CORRECT);;
let D28_ADD_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x2a18,d28_add_mc,D28_ADD_CORRECT);;
let D28_MADD_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x46ec,d28_madd_mc,D28_MADD_CORRECT);;
let D28_PMUL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x5ecc,d28_pmul_mc,D28_PMUL_CORRECT);;
let D28_SELP_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x6430,d28_selp_mc,D28_LOCAL_SELP_CORRECT);;
let D28_SELB_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x6558,d28_selb_mc,D28_LOCAL_SELB_CORRECT);;
let D28_INV_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x6660,bignum_inv_p448_mc,
   BIGNUM_INV_P448_SUBROUTINE_CORRECT);;

let D28_LOADPT_SIM off = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,off,d28_loadpt_mc,D28_LOADPT_CORRECT);;
let D28_KT_TO_T_SIM off = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,off,d28_kt_to_t_mc,D28_KT_TO_T_CORRECT);;
let D28_ENTRY_SIM i off = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,off,el i d28_entry_mcs,el i D28_ENTRY_CORRECTS);;
let D28_SEL_FROM_ACC_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x308,d28_sel_from_acc_mc,D28_SEL_FROM_ACC_CORRECT);;
let D28_TO56_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x7d4,d28_to56_mc,D28_TO56_CORRECT);;
let D28_TOZINV_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0x954,d28_tozinv_mc,D28_TOZINV_CORRECT);;
let D28_FMUL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0xa14,d28_final_mc,D28_FINAL_MUL_CORRECT);;
let D28_TO7A_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0xa14,d28_final_mc,D28_TO7A_CORRECT);;
let D28_TO7B_SIM = ARM_SUBROUTINE_SIM_TAC
  (d28_cmc,d28_x,0xa14,d28_final_mc,D28_TO7B_CORRECT);;

(* The argument lists of the kernels, with s for the state before the call  *)
(* (X0 = st = stackpointer + 816, the body SP = stackpointer + 304).        *)

let d28_st = `word_add stackpointer (word 816):int64`;;

let d28_dbl_args x y z =
  [d28_st; `read SP s`; x; y; z; `pc + 0x15e0`; `read X30 s`];;
let d28_add_args l =
  [d28_st; `read SP s`] @ l @ [`pc + 0x2a18`; `read X30 s`];;
let d28_madd_args l =
  [d28_st; `read SP s`] @ l @ [`pc + 0x46ec`; `read X30 s`];;
let d28_pmul_args a b =
  [`read X1 s`; `read X2 s`; `read SP s`; a; b; `pc + 0x5ecc`; `read X30 s`];;
let d28_selp_args tab l nb =
  [d28_st; tab] @ l @ [nb; `pc + 0x6430`; `read X30 s`];;
let d28_selb_args tab l nb =
  [d28_st; tab] @ l @ [nb; `pc + 0x6558`; `read X30 s`];;

(* The register frame of the main code (everything but X18 and SP). *)

let d28_regframe =
 `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
             X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23;
             X24; X25; X26; X27; X28; X29; X30] ,,
  MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
             Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
             Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
  MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]`;;

(* ------------------------------------------------------------------------- *)
(* The P table: 4 entries of 256 bytes (X, Y, K, Z of 8 words each).         *)
(* ------------------------------------------------------------------------- *)

let d28_tent = new_definition
 `d28_tent ptv i j = (ptv DIV 2 EXP (2048 * i + 512 * j)) MOD 2 EXP 512`;;

let d28_ptable = new_definition
 `d28_ptable ok P ptv <=>
    !i. i < 4
        ==> d28_pentry ok (group_pow edwards448_group P (2 * i + 1))
             (d28_tent ptv i 0,d28_tent ptv i 1,d28_tent ptv i 2,
              d28_tent ptv i 3)`;;

let D28_READ_PENTRY = prove
 (`!b off ptv i s.
     read (memory :> bytes(word_add b (word off),1024)) s = ptv /\ i < 4
     ==> read (memory :> bytes(word_add b (word(off + 256 * i)),8 * 8)) s =
         d28_tent ptv i 0 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 64)),
                               8 * 8)) s =
         d28_tent ptv i 1 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 128)),
                               8 * 8)) s =
         d28_tent ptv i 2 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 192)),
                               8 * 8)) s =
         d28_tent ptv i 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[d28_tent; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2048 * i + 512 * 0 = 8 * (256 * i)`;
              ARITH_RULE `2048 * i + 512 * 1 = 8 * (256 * i + 64)`;
              ARITH_RULE `2048 * i + 512 * 2 = 8 * (256 * i + 128)`;
              ARITH_RULE `2048 * i + 512 * 3 = 8 * (256 * i + 192)`;
              ARITH_RULE `512 = 8 * 64`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word off)) (word k):int64 =
    word_add b (word(off + k))`] THEN
  REWRITE_TAC[ADD_ASSOC] THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* An entry of the table read in state s, the table at stackpointer + 3360. *)

let D28_PENTRY_TAC sv =
  let th = SPECL [`stackpointer:int64`; `3360`; `ptv:num`; `idx:num`; sv]
                 D28_READ_PENTRY in
  MP_TAC th THEN ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* Small lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let D28_R28_BOUNDED_MONO = prove
 (`!a b x. r28_bounded a x /\ a <= b ==> r28_bounded b x`,
  REWRITE_TAC[r28_bounded] THEN ARITH_TAC);;

let D28_HALF_ODD = prove
 (`!k. (2 * k + 1) DIV 2 EXP 1 = k`,
  GEN_TAC THEN REWRITE_TAC[EXP_1] THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `1` THEN ARITH_TAC);;

let D28_IVAL_IWORD_SMALL = prove
 (`!d. abs d < &128 ==> ival(iword d:int64) = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let D28_PTAB_ADDR = prove
 (`!sp k. k < 4
          ==> word_add (word_add sp (word 3360)) (word_shl (word k) 8):int64 =
              word_add sp (word(3360 + 256 * k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_SHL_WORD_SMALL; ARITH_RULE `k < 4 ==> k < 2 EXP 64`]
  THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let D28_BTAB_ADDR = prove
 (`!t k. k < 64
         ==> word_add t (word_shl (word_add (word k) (word_shl (word k) 1)) 6)
             :int64 =
             word_add t (word(192 * k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_SHL_WORD_SMALL; ARITH_RULE `k < 64 ==> k < 2 EXP 64`]
  THEN REWRITE_TAC[GSYM WORD_ADD] THEN
  ASM_SIMP_TAC[DMUL_WORD_SHL_WORD_SMALL;
               ARITH_RULE `k < 64 ==> k + 2 EXP 1 * k < 2 EXP 64`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the steps.                                                    *)
(* ------------------------------------------------------------------------- *)

(* Ghosts for the 8-word values at the offsets, then the initial state. *)

let D28_GHOST_TAC names offs =
  MAP_EVERY (fun (nm,off) ->
    GHOST_INTRO_TAC (mk_var(nm,`:num`))
     (vsubst [mk_small_numeral off,`off:num`]
       `bignum_from_memory (word_add stackpointer (word off),8)`))
   (zip names offs) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* Names for the 8-word values at the offsets in state n. *)

let D28_ABBREV_TAC n names offs =
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [mk_small_numeral off,`off:num`; dmul_state n,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 8)) s`)))
   (zip names offs);;

(* Replace the assumption read r s_n = ... by read r s_n = tm, by tac. *)

let D28_REG_TAC r n tm (tac:tactic) =
  let ltm = vsubst [dmul_state n,`s:armstate`]
    (mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,r),
             `s:armstate`)) in
  SUBGOAL_THEN (mk_eq(ltm,tm)) MP_TAC THENL [tac; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = ltm)) THEN
  DISCH_TAC;;

(* The digit of window w of k (offset off of the digits from stackpointer)  *)
(* read at state n + 1 (X1 = J, X2 = the digits at state n) into X3, and    *)
(* X3 in state n + 1 rewritten as iword d.                                  *)

let D28_DIGIT_TAC off w k n =
  let a = vsubst [mk_small_numeral off,`off:num`]
           `word_add stackpointer (word off):int64` in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  let pat = vsubst [dmul_state(n+1),`s:armstate`] `read X3 s = a` in
  MP_TAC(SPECL [a; w; k; `449`; `i:num`;
                dmul_state n] DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC d28_x [n+1] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl));;

(* The branch on the digit at state n + 1 (cbz at state n). *)

let D28_CBZ_TAC w k n =
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  ARM_STEPS_TAC d28_x [n+1] THEN
  DMUL_PC_REWRITE_TAC (n+1) [MATCH_MP DMUL_IWORD_EQ_0 bth];;

(* After the cmp, cneg, csetm, lsr ending at state n, for the nonzero digit  *)
(* d = +/-(2 * idx + 1): X4 = word idx and X2 = the sign mask.               *)

let D28_SIGN_TAC w k idx n =
  let dtm = list_mk_comb(`wnaf_digit`,[w; k; `i:num`]) in
  let bth = prove(mk_comb(mk_comb(`(<):int->int->bool`,
                                  mk_comb(`abs:int->int`,dtm)),
                          `&128:int`),
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  let s = dmul_state n in
  let goal = subst [s,`s:armstate`; dtm,`d:int`; idx,`idx:num`]
   `read X4 s = word idx
    /\ read X2 s = word_neg(word(bitval((d:int) < &0)))` in
  let disj = subst [dtm,`d:int`; idx,`idx:num`]
   `(d:int) = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))` in
  SUBGOAL_THEN goal MP_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB_0; MATCH_MP D28_IVAL_IWORD_SMALL bth] THEN
    UNDISCH_TAC disj THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`;
                INT_ARITH `~(&n:int < &0)`; BITVAL_CLAUSES] THEN
    REWRITE_TAC[IWORD_INT_NEG; WORD_NEG_NEG; GSYM WORD_IWORD] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL; D28_HALF_ODD;
                 ARITH_RULE `idx < 64 ==> 2 * idx + 1 < 2 EXP 64`;
                 ARITH_RULE `idx < 4 ==> 2 * idx + 1 < 2 EXP 64`];
    ALL_TAC] THEN
  MAP_EVERY (fun r ->
    let ltm = vsubst [s,`s:armstate`]
      (mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,r),
               `s:armstate`)) in
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = ltm))) [`X4`; `X2`] THEN
  STRIP_TAC;;

(* The final state, with the lengths 8 * 8 of the reads evaluated in both    *)
(* the assumptions and the goal (they appear in either form).                *)

let D28_CLOSE_TAC ths =
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC ths;;

(* Substitution of a frame term (with free s) for fr:armstate->bool,       *)
(* applied to the state, followed by beta reduction, in a term without the *)
(* outer quantifiers, so that no bound variable is renamed.                *)

let d28_inst_frame fr tm =
  let tm' = subst [mk_abs(`s:armstate`,fr),`fr:armstate->bool`] tm in
  rand(concl(TOP_DEPTH_CONV BETA_CONV tm'));;

(* ------------------------------------------------------------------------- *)
(* The main loop, 0x710 (the neutral point) .. 0x7d4, and its body segments: *)
(* the doubling and the P digit (0x75c .. 0x790), the B digit                *)
(* (0x790 .. 0x7c4) and the counter (0x7c4 .. 0x7d0).                        *)
(* ------------------------------------------------------------------------- *)

let d28_mframe =
 `read SP s = word_add stackpointer (word 304) /\
  read X0 s = word_add stackpointer (word 816) /\
  read (memory :> bytes(word tables,12352)) s =
    num_of_bytelist edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
  read (memory :> bytes64(word_add stackpointer (word 1336))) s =
    word tables /\
  read (memory :> bytes(word_add stackpointer (word 2448),449)) s =
    wnaf_bytes 4 n 449 /\
  read (memory :> bytes(word_add stackpointer (word 2904),449)) s =
    wnaf_bytes 8 m 449 /\
  read (memory :> bytes(word_add stackpointer (word 3360),1024)) s = ptv`;;

let d28_acc =
 `(bignum_from_memory (word_add stackpointer (word 816),8) s,
   bignum_from_memory (word_add stackpointer (word 880),8) s,
   bignum_from_memory (word_add stackpointer (word 944),8) s,
   bignum_from_memory (word_add stackpointer (word 1008),8) s)`;;

let d28_loopinv =
  let body = subst [d28_mframe,`fr:bool`; d28_acc,`acc:num#num#num#num`]
   `(fr /\
     read (memory :> bytes64(word_add stackpointer (word 1344))) s =
       word_sub (word i) (word 1) /\
     d28_accrep ok
      (group_mul edwards448_group
        (group_zpow edwards448_group P (wnaf_top448 4 n i))
        (group_zpow edwards448_group F_448 (wnaf_top448 8 m i)))
      acc) /\
    (read CF s <=> ~(i = 0))` in
  list_mk_abs([`i:num`; `s:armstate`],body);;

(* The accumulator with exponents a of P and b of F_448 at a midpoint. *)

let d28_mid a b =
  let body = subst [d28_mframe,`fr:bool`; d28_acc,`acc:num#num#num#num`;
                    a,`a:int`; b,`b:int`]
   `fr /\
    read (memory :> bytes64(word_add stackpointer (word 1344))) s = word i /\
    d28_accrep ok
     (group_mul edwards448_group (group_zpow edwards448_group P a)
                                 (group_zpow edwards448_group F_448 b))
     acc` in
  mk_abs(`s:armstate`,body);;

let d28_m1 = d28_mid `wnaf_top448 4 n i` `&2 * wnaf_top448 8 m (i + 1)`;;
let d28_m2 = d28_mid `wnaf_top448 4 n i` `wnaf_top448 8 m i`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the main loop.                                           *)
(* ------------------------------------------------------------------------- *)

let d28_mainloop_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`]
   (d28_inst_frame d28_mframe
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (stackpointer,4384) (word tables,12352) /\
     n < 2 EXP 448 /\ m < 2 EXP 448 /\
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_ptable ok P ptv
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x710) /\
               fr s)
          (\s. read PC s = word(pc + 0x7d4) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               d28_accrep ok
                (group_mul edwards448_group
                  (group_pow edwards448_group P n)
                  (group_pow edwards448_group F_448 m))
                (bignum_from_memory (word_add stackpointer (word 816),8) s,
                 bignum_from_memory (word_add stackpointer (word 880),8) s,
                 bignum_from_memory (word_add stackpointer (word 944),8) s,
                 bignum_from_memory (word_add stackpointer (word 1008),8) s))
          (rf ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 1344),8);
                      memory :> bytes(word_add stackpointer (word 1488),
                                      960)])`) in
  list_mk_forall
   ([`ok:bool`; `P:int#int`; `n:num`; `m:num`; `ptv:num`; `tables:num`;
     `pc:num`; `stackpointer:int64`],body);;

(* ------------------------------------------------------------------------- *)
(* The initialization: the neutral point (0, 1, 1, 0) and J := 448.          *)
(* ------------------------------------------------------------------------- *)

let D28_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC d28_x (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WNAF_TOP448_449; GROUP_ZPOW_0] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
  SUBGOAL_THEN
   `bignum_from_memory (word_add stackpointer (word 816),8) s19 = 0 /\
    bignum_from_memory (word_add stackpointer (word 880),8) s19 = 1 /\
    bignum_from_memory (word_add stackpointer (word 944),8) s19 = 1 /\
    bignum_from_memory (word_add stackpointer (word 1008),8) s19 = 0`
   (fun th -> REWRITE_TAC[th; D28_ACCREP_NEUTRAL]) THEN
  REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The doubling and the P digit: 0x75c .. 0x790.                             *)
(* ------------------------------------------------------------------------- *)

let D28_PSEG_TAC =
  SUBGOAL_THEN
   `wnaf_top448 4 n i = &2 * wnaf_top448 4 n (i + 1) + wnaf_digit 4 n i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WNAF_TOP448_STEP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  D28_GHOST_TAC ["xa";"ya";"za";"ta"] [816;880;944;1008] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match []
      `d28_accrep ok Q (x:num,y:num,z:num,t:num)`) o concl)) THEN
  ARM_STEPS_TAC d28_x [1] THEN
  D28_DBL_SIM (d28_dbl_args `xa:num` `ya:num` `za:num`) 2 THEN
  D28_ABBREV_TAC 2 ["X2a";"Y2a";"Z2a";"T2a"] [816;880;944;1008] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 4 n (i + 1)`;
                `wnaf_top448 8 m (i + 1)`; `xa:num`; `ya:num`; `za:num`;
                `ta:num`; `X2a:num`; `Y2a:num`; `Z2a:num`; `T2a:num`]
               D28_LOOP_DBL) THEN
  ASM_REWRITE_TAC[c28_dblpost] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d28_x (3--4) THEN
  D28_DIGIT_TAC 2448 `4` `n:num` 4 THEN
  D28_CBZ_TAC `4` `n:num` 5 THEN
  ASM_CASES_TAC `wnaf_digit 4 n i = &0` THENL
   [DMUL_PC_REWRITE_TAC 6 [ASSUME `wnaf_digit 4 n i = &0`] THEN
    D28_CLOSE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 6 [ASSUME `~(wnaf_digit 4 n i = &0)`] THEN
  MP_TAC(SPECL [`4`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d28_x (7--10) THEN
  D28_SIGN_TAC `4` `n:num` `idx:num` 10 THEN
  ARM_STEPS_TAC d28_x (11--12) THEN
  D28_REG_TAC `X1` 12 `word_add stackpointer (word(3360 + 256 * idx)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D28_PTAB_ADDR]) THEN
  ARM_STEPS_TAC d28_x [13] THEN
  FIRST_ASSUM(MP_TAC o SPEC `idx:num` o REWRITE_RULE[d28_ptable] o
    check (can (term_match [] `d28_ptable ok P ptv`) o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_pentry] o
    check (can (term_match [] `d28_pentry ok Q (x,y,k,z)`) o concl)) THEN
  D28_PENTRY_TAC `s13:armstate` THEN
  D28_SELP_SIM
   (d28_selp_args `word_add stackpointer (word(3360 + 256 * idx)):int64`
     [`d28_tent ptv idx 0`; `d28_tent ptv idx 1`; `d28_tent ptv idx 2`;
      `d28_tent ptv idx 3`] `wnaf_digit 4 n i < &0`) 14 THEN
  D28_ABBREV_TAC 14 ["SXa";"SKa"] [1072;1200] THEN
  MP_TAC(SPECL [`ok:bool`; `group_pow edwards448_group P (2 * idx + 1)`;
                `d28_tent ptv idx 0`; `d28_tent ptv idx 1`;
                `d28_tent ptv idx 2`; `d28_tent ptv idx 3`;
                `SXa:num`; `SKa:num`; `wnaf_digit 4 n i < &0`] D28_PSEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d28_x [15] THEN
  D28_ADD_SIM
   (d28_add_args [`X2a:num`; `Y2a:num`; `Z2a:num`; `T2a:num`; `SXa:num`;
                  `d28_tent ptv idx 1`; `SKa:num`; `d28_tent ptv idx 3`])
   16 THEN
  D28_ABBREV_TAC 16 ["X4a";"Y4a";"Z4a";"T4a"] [816;880;944;1008] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `&2 * wnaf_top448 4 n (i + 1)`;
                `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 4 n i`;
                `idx:num`; `X2a:num`; `Y2a:num`; `Z2a:num`; `T2a:num`;
                `SXa:num`; `d28_tent ptv idx 1`; `SKa:num`;
                `d28_tent ptv idx 3`; `X4a:num`; `Y4a:num`; `Z4a:num`;
                `T4a:num`] D28_LOOP_PADD) THEN
  ASM_REWRITE_TAC[d28_addpost] THEN DISCH_TAC THEN
  D28_CLOSE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The B digit: 0x790 .. 0x7c4.                                              *)
(* ------------------------------------------------------------------------- *)

let D28_BSEG_TAC =
  SUBGOAL_THEN
   `wnaf_top448 8 m i = &2 * wnaf_top448 8 m (i + 1) + wnaf_digit 8 m i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WNAF_TOP448_STEP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  D28_GHOST_TAC ["xb";"yb";"zb";"tb"] [816;880;944;1008] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match []
      `d28_accrep ok Q (x:num,y:num,z:num,t:num)`) o concl)) THEN
  ARM_STEPS_TAC d28_x (1--2) THEN
  D28_DIGIT_TAC 2904 `8` `m:num` 2 THEN
  D28_CBZ_TAC `8` `m:num` 3 THEN
  ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
   [DMUL_PC_REWRITE_TAC 4 [ASSUME `wnaf_digit 8 m i = &0`] THEN
    D28_CLOSE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 4 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
  MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d28_x (5--8) THEN
  D28_SIGN_TAC `8` `m:num` `idx2:num` 8 THEN
  ARM_STEPS_TAC d28_x (9--11) THEN
  D28_REG_TAC `X1` 11 `word_add (word tables) (word(192 * idx2)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D28_BTAB_ADDR]) THEN
  ARM_STEPS_TAC d28_x [12] THEN
  FIRST_ASSUM(MP_TAC o SPEC `idx2:num` o
    MATCH_MP (INST [`word tables:int64`,`wpc:int64`;
                    `s12:armstate`,`s:armstate`]
                   D28_BTABLE_LEMMA)) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      subst [off,`off:num`]
       `read (memory :> bytes(word_add (word tables) (word off),8 * 8)) s12`)))
   ["BXa",`192 * idx2`; "BYa",`192 * idx2 + 64`; "BKa",`192 * idx2 + 128`]
  THEN
  MAP_EVERY (fun v ->
    MP_TAC(SPECL [`268435455`; `268437503`; v] D28_R28_BOUNDED_MONO) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) [`BXa:num`; `BKa:num`] THEN
  D28_SELB_SIM
   (d28_selb_args `word_add (word tables) (word(192 * idx2)):int64`
     [`BXa:num`; `BYa:num`; `BKa:num`] `wnaf_digit 8 m i < &0`) 13 THEN
  D28_ABBREV_TAC 13 ["SXb";"SKb"] [1072;1200] THEN
  MP_TAC(SPECL [`group_pow edwards448_group F_448 (2 * idx2 + 1)`;
                `BXa:num`; `BYa:num`; `BKa:num`; `SXb:num`; `SKb:num`;
                `wnaf_digit 8 m i < &0`] D28_BSEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d28_x [14] THEN
  D28_MADD_SIM
   (d28_madd_args [`xb:num`; `yb:num`; `zb:num`; `tb:num`; `SXb:num`;
                   `BYa:num`; `SKb:num`]) 15 THEN
  D28_ABBREV_TAC 15 ["X6a";"Y6a";"Z6a";"T6a"] [816;880;944;1008] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 4 n i`;
                `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 8 m i`;
                `idx2:num`; `xb:num`; `yb:num`; `zb:num`; `tb:num`;
                `SXb:num`; `BYa:num`; `SKb:num`; `X6a:num`; `Y6a:num`;
                `Z6a:num`; `T6a:num`] D28_LOOP_BADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  D28_CLOSE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The counter: 0x7c4 .. 0x7d0, the back edge and the exit.                  *)
(* ------------------------------------------------------------------------- *)

let D28_NEXT_TAC =
  D28_GHOST_TAC ["xc";"yc";"zc";"tc"] [816;880;944;1008] THEN
  ARM_STEPS_TAC d28_x (1--3) THEN
  D28_CLOSE_TAC[] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 449 ==> i < 2 EXP 64`] THEN
  ARITH_TAC;;

let D28_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  D28_GHOST_TAC ["xa";"ya";"za";"ta"] [816;880;944;1008] THEN
  ARM_STEPS_TAC d28_x [1] THEN
  D28_CLOSE_TAC[];;

let D28_EXIT_TAC =
  D28_GHOST_TAC ["xa";"ya";"za";"ta"] [816;880;944;1008] THEN
  ARM_STEPS_TAC d28_x [1] THEN
  D28_CLOSE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `d28_accrep ok Q (x:num,y:num,z:num,t:num)`) o concl)) THEN
  ASM_SIMP_TAC[WNAF_TOP448_0; ARITH; GROUP_ZPOW_POW];;

let D28_MAINLOOP_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; SOME_FLAGS] THEN
  ENSURES_WHILE_PDOWN_TAC `449` `pc + 0x75c` `pc + 0x7d0` d28_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    D28_INIT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`]
    THEN ENSURES_SEQUENCE_TAC `pc + 0x7c4` d28_m2 THEN CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC `pc + 0x790` d28_m1 THEN CONJ_TAC THENL
       [D28_PSEG_TAC; D28_BSEG_TAC];
      D28_NEXT_TAC];
    D28_BACK_TAC;
    D28_EXIT_TAC];;

let D28_MAINLOOP = time prove
 (d28_mainloop_goal, D28_MAINLOOP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table of P, 0xac .. 0x710: the odd multiples P, 3 P, 5 P, 7 P of the  *)
(* input point at stackpointer + 3360.                                       *)
(* ------------------------------------------------------------------------- *)

(* GROUP_POW_1 needs P in the group, so the facts on P are restated for     *)
(* group_pow P 1, as which P is entry 0 of the table.                       *)

let D28_ACCREP_POW1 = prove
 (`!ok P x y z t.
     (ok ==> P IN group_carrier edwards448_group) /\
     d28_accrep ok P (x,y,z,t)
     ==> d28_accrep ok (group_pow edwards448_group P 1) (x,y,z,t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[d28_accrep] THEN SIMP_TAC[]);;

let d28_pcoff off = mk_comb(`(+) (pc:num)`,mk_small_numeral off);;

let d28_gpow k =
  mk_comb(`group_pow edwards448_group P`,mk_small_numeral k);;

(* Rewrite the congruence assumption with v free in it by the assumptions. *)

let D28_CONG_REWRITE_TAC v =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(a:int == b) (mod n)`) (concl th) &&
    free_in v (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The point load at off (state n): X, Y named with suffix sfx, then T :=    *)
(* X * Y (pmul: states n + 1 .. n + 4) and its copy into T (state n + 5),    *)
(* and the extended representation of P (also as group_pow P 1).             *)

let D28_LOAD_TAC off n sfx =
  let v s = mk_var(s ^ sfx,`:num`) in
  D28_LOADPT_SIM off
   [`read SP s`; `pt:int64`; `x:num`; `y:num`; d28_pcoff off] n THEN
  D28_ABBREV_TAC n ["LX"^sfx; "LY"^sfx] [816;880] THEN
  ARM_STEPS_TAC d28_x ((n+1)--(n+3)) THEN
  D28_PMUL_SIM (d28_pmul_args (v "LX") (v "LY")) (n+4) THEN
  D28_ABBREV_TAC (n+4) ["LT"^sfx] [560] THEN
  D28_CONG_REWRITE_TAC (v "LT") THEN
  D28_KT_TO_T_SIM (off + 0x194)
   [`read SP s`; v "LT"; d28_pcoff (off + 0x194)] (n+5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `x:num`; `y:num`; v "LX"; v "LY";
                `1`; v "LT"] D28_LOADPT_ACCREP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; v "LX"; v "LY"; `1`; v "LT"]
               D28_ACCREP_POW1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match [] `d28_accrep ok P (a:num,b:num,c:num,d:num)`)
           o concl));;

(* K := T * d (at off: ldr, add, add, bl pmul: states n .. n + 4, with T    *)
(* the value t) named kn.                                                   *)

let D28_KMUL_TAC n t kn =
  ARM_STEPS_TAC d28_x (n--(n+3)) THEN
  D28_PMUL_SIM (d28_pmul_args t `DC:num`) (n+4) THEN
  D28_ABBREV_TAC (n+4) [kn] [560] THEN
  D28_CONG_REWRITE_TAC (mk_var(kn,`:num`));;

(* The copy into entry i (code at off, state n) of Q in (x, y, z, t), with  *)
(* k = kn, and its d28_pentry.                                              *)

let D28_ENTRY_TAC off i n q (x,y,z,t) kn =
  D28_ENTRY_SIM i off
   [`read SP s`; x; y; mk_var(kn,`:num`); z; d28_pcoff off] n THEN
  MP_TAC(SPECL [`ok:bool`; q; x; y; z; t; mk_var(kn,`:num`)]
               D28_PENTRY_STORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* Block j = 0 .. 2: entry j + 1 := entry j + 2 P, states b = 27 + 8 j: the  *)
(* bl add (b), the addition (b + 1), K (b + 2 .. b + 6), the copy (b + 7).   *)

let D28_BLOCK_TAC j (ax,ay,az,at) =
  let b = 27 + 8 * j and e = 0x550 + 0x9c * j in
  let nm s = s ^ string_of_int (j + 1) in
  let v s = mk_var(nm s,`:num`) in
  ARM_STEPS_TAC d28_x [b] THEN
  D28_ADD_SIM
   (d28_add_args [ax; ay; az; at; `DX:num`; `DY:num`; `DK:num`; `DZ:num`])
   (b+1) THEN
  D28_ABBREV_TAC (b+1) [nm "AX"; nm "AY"; nm "AZ"; nm "AT"]
    [816;880;944;1008] THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`ok:bool`; `P:int#int`; mk_small_numeral j; ax; ay; az; at;
           `DX:num`; `DY:num`; `DK:num`; `DZ:num`; v "AX"; v "AY"; v "AZ";
           v "AT"] D28_PRE_ADD)) THEN
  ASM_REWRITE_TAC[d28_addpost] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match [] `d28_accrep ok P (a:num,b:num,c:num,d:num)`)
           o concl) o
    check (free_in (v "AX") o concl)) THEN
  D28_KMUL_TAC (b+2) (v "AT") (nm "AK") THEN
  D28_ENTRY_TAC e (j + 1) (b+7) (d28_gpow (2 * j + 3))
    (v "AX",v "AY",v "AZ",v "AT") (nm "AK");;

let d28_precomp_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`]
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (stackpointer,4384) (word tables,12352) /\
     nonoverlapping (pt,112) (stackpointer,4384) /\
     paired (modular_decode (448,p_448)) (x,y) = P /\
     (ok ==> P IN group_carrier edwards448_group)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0xac) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes(word tables,12352)) s =
                 num_of_bytelist
                  edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
               read (memory :> bytes64(word_add stackpointer (word 1328))) s =
                 pt /\
               read (memory :> bytes64(word_add stackpointer (word 1336))) s =
                 word tables /\
               bignum_from_memory (pt,7) s = x /\
               bignum_from_memory (word_add pt (word 56),7) s = y)
          (\s. read PC s = word(pc + 0x710) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               d28_ptable ok P
                (read (memory :> bytes(word_add stackpointer (word 3360),1024))
                      s))
          (rf ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 1488),960);
                      memory :> bytes(word_add stackpointer (word 3360),
                                      1024)])` in
  list_mk_forall
   ([`ok:bool`; `P:int#int`; `x:num`; `y:num`; `pt:int64`; `tables:num`;
     `pc:num`; `stackpointer:int64`],body);;

let D28_PTABLE_FINAL_TAC n =
  let s = dmul_state n in
  let ptv = vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 3360),1024)) s` in
  REWRITE_TAC[d28_ptable] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun i ->
    MP_TAC(REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
     (SPECL [`stackpointer:int64`; `3360`; ptv; mk_small_numeral i; s]
            D28_READ_PENTRY)))) (0--3) THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

let D28_PRECOMP_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* the constant d at tables + 12288 *)
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (INST [`word tables:int64`,`wpc:int64`; `s0:armstate`,`s:armstate`]
         D28_DCONST_LEMMA)) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  ABBREV_TAC `DC = read (memory :> bytes(word_add (word tables) (word 12288),
                                         8 * 8)) s0` THEN
  MP_TAC(SPECL [`268435455`; `268437503`; `DC:num`] D28_R28_BOUNDED_MONO) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  (* P, its extended form and entry 0: states 1 .. 12 *)
  D28_LOAD_TAC 0xac 1 "" THEN
  D28_KMUL_TAC 7 `LT:num` "K0" THEN
  D28_ENTRY_TAC 0x270 0 12 `group_pow edwards448_group P 1`
    (`LX:num`,`LY:num`,`1`,`LT:num`) "K0" THEN
  (* 2 P: states 13 .. 20, the selection from the accumulator *)
  ARM_STEPS_TAC d28_x [13] THEN
  D28_DBL_SIM (d28_dbl_args `LX:num` `LY:num` `1`) 14 THEN
  D28_ABBREV_TAC 14 ["DX";"DY";"DZ";"DT"] [816;880;944;1008] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `LX:num`; `LY:num`; `1`; `LT:num`;
                `DX:num`; `DY:num`; `DZ:num`; `DT:num`]
               D28_PRE_DBL) THEN
  ASM_REWRITE_TAC[c28_dblpost] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match [] `d28_accrep ok P (a:num,b:num,c:num,d:num)`)
           o concl) o
    check (free_in `DX:num` o concl)) THEN
  D28_KMUL_TAC 15 `DT:num` "DK" THEN
  D28_SEL_FROM_ACC_SIM
   [`read SP s`; `DX:num`; `DY:num`; `DK:num`; `DZ:num`; `pc + 0x308`] 20 THEN
  MP_TAC(SPECL [`ok:bool`; d28_gpow 2; `DX:num`; `DY:num`; `DZ:num`;
                `DT:num`; `DK:num`] D28_PSEL_ACC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_pselrep] o
    check (can (term_match [] `d28_pselrep ok Q (a:num,b:num,c:num,d:num)`)
           o concl)) THEN
  (* P again: states 21 .. 26 *)
  D28_LOAD_TAC 0x388 21 "2" THEN
  (* the odd multiples 3 P, 5 P, 7 P into entries 1, 2, 3 *)
  D28_BLOCK_TAC 0 (`LX2:num`,`LY2:num`,`1`,`LT2:num`) THEN
  EVERY (map (fun j ->
    let v s = mk_var(s ^ string_of_int j,`:num`) in
    D28_BLOCK_TAC j (v "AX",v "AY",v "AZ",v "AT")) (1--2)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D28_PTABLE_FINAL_TAC 50;;

let D28_PRECOMP = time prove
 (d28_precomp_goal, D28_PRECOMP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of the computation, 0x7d4 .. 0x1544, as a lemma on the whole      *)
(* code: X, Y, Z to radix 2^56 (to56), Z to 7 words at stackpointer + 1424   *)
(* (tozinv), its inverse there (bignum_inv_p448), the products X * zi,       *)
(* Y * zi and their reductions into res.                                     *)
(* ------------------------------------------------------------------------- *)

let d28_final_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`]
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (res,112) (word pc,0x7a48) /\
     nonoverlapping (res,112) (stackpointer,4384) /\
     d28_accrep ok Q (x,y,z,t)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x7d4) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 1400))) s =
               res /\
               bignum_from_memory (word_add stackpointer (word 816),8) s = x /\
               bignum_from_memory (word_add stackpointer (word 880),8) s = y /\
               bignum_from_memory (word_add stackpointer (word 944),8) s = z)
          (\s. read PC s = word(pc + 0x1544) /\
               (ok ==> bignum_pair_from_memory(res,7) s =
                       paired (modular_encode (448,p_448)) Q))
          (rf ,,
           MAYCHANGE [memory :> bytes(res,112);
                      memory :> bytes(stackpointer,1480)])` in
  list_mk_forall
   ([`ok:bool`; `Q:int#int`; `x:num`; `y:num`; `z:num`; `t:num`;
     `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`],body);;

let D28_FINAL_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d28_accrep] o
    check (can (term_match []
      `d28_accrep ok Q (x:num,y:num,z:num,t:num)`) o concl)) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  D28_TO56_SIM [`read X0 s`; `x:num`; `y:num`; `z:num`; `pc + 0x7d4`] 1 THEN
  D28_ABBREV_TAC 1 ["xr5";"yr5";"zr5"] [816;880;944] THEN
  D28_TOZINV_SIM [`read SP s`; `read X0 s`; `zr5:num`; `pc + 0x954`] 2 THEN
  ABBREV_TAC `zw = read (memory :> bytes
    (word_add stackpointer (word 1424),8 * 7)) s2` THEN
  ARM_STEPS_TAC d28_x (3--5) THEN
  D28_INV_SIM [`read X0 s`; `read X1 s`; `zw:num`; `pc + 0x6660`;
               `read SP s`; `read X30 s`] 6 THEN
  ABBREV_TAC `zi = if p_448 divides zw then 0 else inverse_mod p_448 zw` THEN
  ARM_STEPS_TAC d28_x [7] THEN
  D28_FMUL_SIM [`read SP s`; `read X0 s`; `xr5:num`; `yr5:num`; `zi:num`;
                `res:int64`; `pc + 0xa14`] 8 THEN
  ABBREV_TAC `xz = read (memory :> bytes
    (word_add stackpointer (word 496),8 * 8)) s8` THEN
  ABBREV_TAC `yz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s8` THEN
  D28_TO7A_SIM [`read SP s`; `xz:num`; `res:int64`; `pc + 0xa14`] 9 THEN
  D28_TO7B_SIM [`read SP s`; `yz:num`; `res:int64`; `pc + 0xa14`] 10 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `ok:bool`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC C448_AFFINE THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value xr5`; `r56_value yr5`; `r56_value zr5`; `r28_value t`;
    `zw:num`] THEN
  ASM_REWRITE_TAC[];;

let D28_FINAL = time prove
 (d28_final_goal, D28_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code, 0x2c .. 0x1544, from the lemmas on the      *)
(* table of P, the main loop and the end.                                    *)
(* ------------------------------------------------------------------------- *)

let D28_WORDLIST8_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;word 0] =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC);;

let D28_CORRECT_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
    `x:num`; `y:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              D28_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[bignum_pair_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN BIGNUM_TERMRANGE_TAC `7` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 448 /\ m < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `448 = 64 * 7`]; ALL_TAC] THEN
  ABBREV_TAC `P = paired (modular_decode (448,p_448)) (x,y)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 7)) s0` THEN
  ARM_STEPS_TAC d28_x (1--20) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3360),8 * 8)) s20 = n /\
    read (memory :> bytes(word_add stackpointer (word 3424),8 * 8)) s20 = m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[D28_WORDLIST8_0];
    ALL_TAC] THEN
  ARM_STEPS_TAC d28_x (21--24) THEN
  D28_RECODE_SIM [`read X0 s`; `read X1 s`; `4`; `n:num`; `pc + 0x1574`;
                  `read X30 s`] 25 THEN
  ARM_STEPS_TAC d28_x (26--29) THEN
  D28_RECODE_SIM [`read X0 s`; `read X1 s`; `8`; `m:num`; `pc + 0x1574`;
                  `read X30 s`] 30 THEN
  ARM_STEPS_TAC d28_x (31--32) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC d28_x (33--34) THEN
  DMUL_LOCAL_SIM_TAC (d28_x,D28_PRECOMP)
   [`P IN group_carrier edwards448_group`; `P:int#int`; `x:num`; `y:num`;
    `point:int64`; `tables:num`; `pc:num`; `stackpointer:int64`] 35 THEN
  ABBREV_TAC `ptv = read (memory :> bytes(word_add stackpointer (word 3360),
                                          1024)) s35` THEN
  DMUL_LOCAL_SIM_TAC (d28_x,D28_MAINLOOP)
   [`P IN group_carrier edwards448_group`; `P:int#int`; `n:num`; `m:num`;
    `ptv:num`; `tables:num`; `pc:num`; `stackpointer:int64`] 36 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      subst [mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 8)) s36`)))
   ["xf",816; "yf",880; "zf",944; "tf",1008] THEN
  DMUL_LOCAL_SIM_TAC (d28_x,D28_FINAL)
   [`P IN group_carrier edwards448_group`;
    `group_mul edwards448_group (group_pow edwards448_group P n)
                                (group_pow edwards448_group F_448 m)`;
    `xf:num`; `yf:num`; `zf:num`; `tf:num`; `res:int64`; `tables:num`;
    `pc:num`; `stackpointer:int64`] 37 THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `p2:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_imp(concl th) && can (term_match [] `p IN group_carrier G`)
                              (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_CORRECT = time prove
 (`!res scalar point bscalar n xy m tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x9c)) /\
    ALL (nonoverlapping (stackpointer,4384))
        [(word pc,0x7a48); (word tables,12352); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0x7a48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read PC s = word(pc + 0x2c) /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
              read SP s = word_add stackpointer (word 304) /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_pair_from_memory (point,7) s = xy /\
              bignum_from_memory (bscalar,7) s = m)
         (\s. read PC s = word(pc + 0x1544) /\
              !P. P IN group_carrier edwards448_group /\
                  paired (modular_decode (448,p_448)) xy = P
                  ==> bignum_pair_from_memory(res,7) s =
                      paired (modular_encode (448,p_448))
                       (group_mul edwards448_group
                         (group_pow edwards448_group P n)
                         (group_pow edwards448_group F_448 m)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23;
                     X24; X25; X26; X27; X28; X29; X30] ,,
          MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                     Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                     Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,112);
                     memory :> bytes(stackpointer,4384)])`,
  D28_CORRECT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame: the prologue    *)
(* saves X19 .. X30 and D8 .. D15 (160 bytes) and reserves 4080 more bytes,  *)
(* and the main code uses 304 bytes below its SP.                            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_CORRECT = time prove
 (`!res scalar point bscalar n xy m tables pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x9c)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4544),4544))
        [(word pc,0x7a48); (word tables,12352); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0x7a48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read PC s = word pc /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_pair_from_memory (point,7) s = xy /\
              bignum_from_memory (bscalar,7) s = m)
         (\s. read PC s = returnaddress /\
              !P. P IN group_carrier edwards448_group /\
                  paired (modular_decode (448,p_448)) xy = P
                  ==> bignum_pair_from_memory(res,7) s =
                      paired (modular_encode (448,p_448))
                       (group_mul edwards448_group
                         (group_pow edwards448_group P n)
                         (group_pow edwards448_group F_448 m)))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE
           [memory :> bytes(res,112);
            memory :> bytes(word_sub stackpointer (word 4544),4544)])`,
  REWRITE_TAC[D28_BYTES_LOADED_DATA; fst d28_x] THEN
  ARM_ADD_RETURN_STACK_TAC d28_x
   (REWRITE_RULE[D28_BYTES_LOADED_DATA; fst d28_x; SOME_FLAGS;
                 GSYM SEQ_ASSOC]
     EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_CORRECT)
   `[D8; D9; D10; D11; D12; D13; D14; D15;
     X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 4544);;

(* ------------------------------------------------------------------------- *)
(* Memory safety (the code is not constant-time). First the constant-time    *)
(* and memory safety of the local subroutines and of the pieces of the main  *)
(* code (by PROVE_SAFETY_SPEC_TAC), then their memory safety parts alone.    *)
(* ------------------------------------------------------------------------- *)

(* The safety goal of a piece from the goal corr of its correctness lemma.   *)
(* ptrs are the quantified variables kept (in order); the others are         *)
(* dropped with the hypotheses and precondition conjuncts mentioning them,   *)
(* and the postcondition is the PC part of the original one and the memory   *)
(* accesses within rd (reads) and wr (writes).                               *)

let d28_safe_goal corr ptrs rd wr =
  let vs,body = strip_forall corr in
  let drop = subtract vs ptrs in
  let okc tm = intersect (frees tm) drop = [] in
  let ant,ens = dest_imp body in
  let ensc,args = strip_comb ens in
  let sem = el 0 args and pre = el 1 args and post = el 2 args
  and frame = el 3 args in
  let s,prebody = dest_abs pre in
  let sp,postbody = dest_abs post in
  let pcc = vsubst [`s:armstate`,sp] (hd(conjuncts postbody)) in
  let evty = `:(uarch_event)list` in
  let fty = itlist (fun v ty -> mk_fun_ty (type_of v) ty) ptrs evty in
  let fe = list_mk_comb(mk_var("f_events",fty),ptrs) in
  let ev = vsubst [s,`s:armstate`] `read events s = e` in
  let pre' = mk_abs(s,list_mk_conj(filter okc (conjuncts prebody) @ [ev])) in
  let mpart = subst [fe,`fe:(uarch_event)list`; rd,`rd:(int64#num)list`;
                     wr,`wr:(int64#num)list`]
   `exists e2. read events s = APPEND e2 e /\ e2 = fe /\
               memaccess_inbounds e2 rd wr` in
  let post' = mk_abs(`s:armstate`,mk_conj(pcc,mpart)) in
  let ens' = list_mk_comb(ensc,[sem;pre';post';frame]) in
  let ants = filter okc (conjuncts ant) in
  let body' = if ants = [] then ens' else mk_imp(list_mk_conj ants,ens') in
  mk_exists(mk_var("f_events",fty),
            list_mk_forall(`e:(uarch_event)list`::ptrs,body'));;

(* The memory safety part alone. *)

let D28_MEMSAFE_OF_SAFE th =
  let f,body = dest_exists(concl th) in
  let vs,imp = strip_forall body in
  let ant,ens = dest_imp imp in
  let ensc,args = strip_comb ens in
  let pre = el 1 args and post = el 2 args and frame = el 3 args in
  let s,pbody = dest_abs post in
  let pcpart,expart = dest_conj pbody in
  let e2,ebody = dest_exists expart in
  let c1,rest = dest_conj ebody in
  let c2,c3 = dest_conj rest in
  let post' = mk_abs(s,mk_conj(pcpart,mk_exists(e2,mk_conj(c1,c3)))) in
  let ens' = list_mk_comb(ensc,[el 0 args;pre;post';frame]) in
  let goal = list_mk_forall(vs,mk_imp(ant,ens')) in
  prove(goal,
    X_CHOOSE_TAC f th THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun ath -> FIRST_X_ASSUM(MP_TAC o C MP ath o SPECL vs)) THEN
    DISCH_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC post THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The goals.                                                                *)
(* ------------------------------------------------------------------------- *)

let d28_sub_regions = `[st:int64,512; stackpointer:int64,2144]`;;

let d28_sub_safe_goal corr =
  d28_safe_goal corr
   [`st:int64`; `stackpointer:int64`; `pc:num`; `returnaddress:int64`]
   d28_sub_regions d28_sub_regions;;

let d28_dbl_safe_goal =
  c28_dbl_safe_goal `edwards448_scalarmuldouble_VARIABLE_TIME_dbl_mc`;;
let d28_add_safe_goal =
  d28_sub_safe_goal
    (d28_add_goal `edwards448_scalarmuldouble_VARIABLE_TIME_add_mc`);;
let d28_madd_safe_goal =
  d28_sub_safe_goal
    (d28_madd_goal `edwards448_scalarmuldouble_VARIABLE_TIME_madd_mc`);;

let d28_pmul_safe_goal =
  d28_safe_goal
    (d28_pmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_pmul_mc`)
   [`ap:int64`; `bp:int64`; `stackpointer:int64`; `pc:num`;
    `returnaddress:int64`]
   `[ap:int64,64; bp:int64,64; stackpointer:int64,2144]`
   `[stackpointer:int64,2144]`;;

let d28_selp_safe_goal =
  d28_safe_goal
    (d28_selp_goal `edwards448_scalarmuldouble_VARIABLE_TIME_selp_mc`)
   [`st:int64`; `tab:int64`; `pc:num`; `returnaddress:int64`]
   `[tab:int64,256; word_add (st:int64) (word 256),256]`
   `[word_add (st:int64) (word 256),256]`;;

let d28_selb_safe_goal =
  d28_safe_goal
    (d28_selb_goal `edwards448_scalarmuldouble_VARIABLE_TIME_selb_mc`)
   [`st:int64`; `tab:int64`; `pc:num`; `returnaddress:int64`]
   `[tab:int64,192; word_add (st:int64) (word 256),192]`
   `[word_add (st:int64) (word 256),192]`;;

let d28_loadpt_safe_goal =
  d28_safe_goal
    (d28_loadpt_goal `edwards448_scalarmuldouble_VARIABLE_TIME_loadpt_mc`)
   [`sp:int64`; `pt:int64`; `pc:num`]
   `[pt:int64,112; word_add (sp:int64) (word 1024),8]`
   `[word_add (sp:int64) (word 512),192]`;;

let d28_kt_to_t_safe_goal =
  d28_safe_goal
   (d28_copy_goal
     `edwards448_scalarmuldouble_VARIABLE_TIME_kt_to_t_mc`
     32 704 64 d28_kt_to_t_fields)
   [`sp:int64`; `pc:num`]
   `[word_add (sp:int64) (word 256),64]`
   `[word_add (sp:int64) (word 704),64]`;;

let d28_entry_safe_goal i =
  let e = 3056 + 256 * i and len = if i = 0 then 132 else 136 in
  d28_safe_goal
   (d28_copy_goal (lhs(concl(el i d28_entry_mcs))) len e 256
                  (d28_entry_fields i))
   [`sp:int64`; `pc:num`]
   `[word_add (sp:int64) (word 512),192; word_add (sp:int64) (word 256),64]`
   (subst [mk_small_numeral e,`e0:num`]
     `[word_add (sp:int64) (word e0),256]`);;

let d28_sel_from_acc_safe_goal =
  d28_safe_goal
   (d28_copy_goal
     `edwards448_scalarmuldouble_VARIABLE_TIME_sel_from_acc_mc`
     128 768 256 d28_sel_from_acc_fields)
   [`sp:int64`; `pc:num`]
   `[word_add (sp:int64) (word 512),192; word_add (sp:int64) (word 256),64]`
   `[word_add (sp:int64) (word 768),256]`;;

let d28_to56_safe_goal =
  d28_safe_goal
    (c28_to56_goal `edwards448_scalarmuldouble_VARIABLE_TIME_to56_mc`)
   [`st:int64`; `pc:num`]
   `[st:int64,192]` `[st:int64,192]`;;

let d28_tozinv_safe_goal =
  d28_safe_goal
    (c448_tozinv_goal `edwards448_scalarmuldouble_VARIABLE_TIME_tozinv_mc` 128)
   [`stackpointer:int64`; `st:int64`; `pc:num`]
   `[word_add (st:int64) (word 128),64]`
   `[word_add (stackpointer:int64) (word 1120),56]`;;

let d28_final_safe_goal =
 `exists f_events.
   forall e stackpointer st res pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,2864) (stackpointer,512) /\
     nonoverlapping (st,128) (stackpointer,512) /\
     nonoverlapping (word pc,2864) (res,112)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 edwards448_scalarmuldouble_VARIABLE_TIME_final_mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word_add stackpointer (word 1096))) s =
               res /\
               read events s = e)
          (\s. read PC s = word(pc + 2864) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events stackpointer st res pc /\
                  memaccess_inbounds e2
                   [st,128; stackpointer,512;
                    word_add stackpointer (word 1120),56;
                    word_add stackpointer (word 1096),8]
                   [stackpointer,512; res,112]))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(res,112)])`;;

let D28_DBL_SAFE = time prove
 (d28_dbl_safe_goal, PROVE_SAFETY_SPEC_TAC D28_DBL_EXEC);;

let D28_ADD_SAFE = time prove
 (d28_add_safe_goal, PROVE_SAFETY_SPEC_TAC D28_ADD_EXEC);;

let D28_MADD_SAFE = time prove
 (d28_madd_safe_goal, PROVE_SAFETY_SPEC_TAC D28_MADD_EXEC);;

let D28_PMUL_SAFE = time prove
 (d28_pmul_safe_goal, PROVE_SAFETY_SPEC_TAC D28_PMUL_EXEC);;

let D28_SELP_SAFE = time prove
 (d28_selp_safe_goal, PROVE_SAFETY_SPEC_TAC D28_SELP_EXEC);;

let D28_SELB_SAFE = time prove
 (d28_selb_safe_goal, PROVE_SAFETY_SPEC_TAC D28_SELB_EXEC);;

let D28_LOADPT_SAFE = time prove
 (d28_loadpt_safe_goal, PROVE_SAFETY_SPEC_TAC D28_LOADPT_EXEC);;

let D28_KT_TO_T_SAFE = time prove
 (d28_kt_to_t_safe_goal, PROVE_SAFETY_SPEC_TAC D28_KT_TO_T_EXEC);;

let D28_ENTRY_SAFES =
  map (fun i -> time prove
        (d28_entry_safe_goal i, PROVE_SAFETY_SPEC_TAC (el i D28_ENTRY_EXECS)))
      (0--3);;

let D28_SEL_FROM_ACC_SAFE = time prove
 (d28_sel_from_acc_safe_goal,
  PROVE_SAFETY_SPEC_TAC D28_SEL_FROM_ACC_EXEC);;

let D28_TO56_SAFE = time prove
 (d28_to56_safe_goal, PROVE_SAFETY_SPEC_TAC D28_TO56_EXEC);;

let D28_TOZINV_SAFE = time prove
 (d28_tozinv_safe_goal, PROVE_SAFETY_SPEC_TAC D28_TOZINV_EXEC);;

let D28_FINAL_SAFE = time prove
 (d28_final_safe_goal, PROVE_SAFETY_SPEC_TAC D28_FINAL_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The memory safety of the segments (table of P, main loop, end) and of the *)
(* main code, from the memory safety parts of the piece safety theorems, and *)
(* the standard ABI version.                                                 *)
(* ------------------------------------------------------------------------- *)

let D28_DBL_MS = D28_MEMSAFE_OF_SAFE D28_DBL_SAFE;;
let D28_ADD_MS = D28_MEMSAFE_OF_SAFE D28_ADD_SAFE;;
let D28_MADD_MS = D28_MEMSAFE_OF_SAFE D28_MADD_SAFE;;
let D28_PMUL_MS = D28_MEMSAFE_OF_SAFE D28_PMUL_SAFE;;
let D28_SELP_MS = D28_MEMSAFE_OF_SAFE D28_SELP_SAFE;;
let D28_SELB_MS = D28_MEMSAFE_OF_SAFE D28_SELB_SAFE;;
let D28_LOADPT_MS = D28_MEMSAFE_OF_SAFE D28_LOADPT_SAFE;;
let D28_KT_TO_T_MS = D28_MEMSAFE_OF_SAFE D28_KT_TO_T_SAFE;;
let D28_ENTRY_MSS = map D28_MEMSAFE_OF_SAFE D28_ENTRY_SAFES;;
let D28_SEL_FROM_ACC_MS = D28_MEMSAFE_OF_SAFE D28_SEL_FROM_ACC_SAFE;;
let D28_TO56_MS = D28_MEMSAFE_OF_SAFE D28_TO56_SAFE;;
let D28_TOZINV_MS = D28_MEMSAFE_OF_SAFE D28_TOZINV_SAFE;;
let D28_FINAL_MS = D28_MEMSAFE_OF_SAFE D28_FINAL_SAFE;;
let D28_INV_MS = D28_MEMSAFE_OF_SAFE BIGNUM_INV_P448_SUBROUTINE_SAFE;;

(* ------------------------------------------------------------------------- *)
(* Simulation of the pieces and subroutines, with the current trace.         *)
(* ------------------------------------------------------------------------- *)

let D28_MS_SIM off mc th args =
  let simtac = ARM_SUBROUTINE_SIM_TAC (d28_cmc,d28_x,off,mc,th)
                (`read events s`::args) in
  fun n -> DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN simtac n;;

let d28_sub_ms_args off =
  [d28_st; `read SP s`; d28_pcoff off; `read X30 s`];;

let D28_DBL_MS_SIM =
  D28_MS_SIM 0x15e0 d28_dbl_mc D28_DBL_MS (d28_sub_ms_args 0x15e0);;
let D28_ADD_MS_SIM =
  D28_MS_SIM 0x2a18 d28_add_mc D28_ADD_MS (d28_sub_ms_args 0x2a18);;
let D28_MADD_MS_SIM =
  D28_MS_SIM 0x46ec d28_madd_mc D28_MADD_MS (d28_sub_ms_args 0x46ec);;
let D28_PMUL_MS_SIM =
  D28_MS_SIM 0x5ecc d28_pmul_mc D28_PMUL_MS
   [`read X1 s`; `read X2 s`; `read SP s`; `pc + 0x5ecc`; `read X30 s`];;
let D28_SELP_MS_SIM =
  D28_MS_SIM 0x6430 d28_selp_mc D28_SELP_MS
   [`read X0 s`; `read X1 s`; `pc + 0x6430`; `read X30 s`];;
let D28_SELB_MS_SIM =
  D28_MS_SIM 0x6558 d28_selb_mc D28_SELB_MS
   [`read X0 s`; `read X1 s`; `pc + 0x6558`; `read X30 s`];;
let D28_LOADPT_MS_SIM off =
  D28_MS_SIM off d28_loadpt_mc D28_LOADPT_MS
   [`read SP s`; `pt:int64`; d28_pcoff off];;
let D28_KT_TO_T_MS_SIM off =
  D28_MS_SIM off d28_kt_to_t_mc D28_KT_TO_T_MS
   [`read SP s`; d28_pcoff off];;
let D28_ENTRY_MS_SIM i off =
  D28_MS_SIM off (el i d28_entry_mcs) (el i D28_ENTRY_MSS)
   [`read SP s`; d28_pcoff off];;
let D28_SEL_FROM_ACC_MS_SIM =
  D28_MS_SIM 0x308 d28_sel_from_acc_mc D28_SEL_FROM_ACC_MS
   [`read SP s`; `pc + 0x308`];;

(* Discharge of the memory safety of a trace: as DMUL_DISCHARGE_MEMSAFE_TAC  *)
(* but also with the containments proved from the assumptions (for the       *)
(* table entries at symbolic indices).                                       *)

let D28_MEMACCESS_VAR_TAC:tactic = fun (asl,w) ->
  let v = hd(snd(strip_comb w)) in
  if not (is_var v) then failwith "D28_MEMACCESS_VAR_TAC" else
  let th = snd(find (fun (_,th) ->
     let c = concl th in
     try let f,a = strip_comb c in
         fst(dest_const f) = "memaccess_inbounds" && hd a = v
     with Failure _ -> false) asl) in
  (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
   REWRITE_TAC[ALL; EX; contained] THEN REPEAT CONJ_TAC THEN
   REPEAT((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
          CONTAINED_ASM_TAC) THEN NO_TAC) (asl,w);;

let D28_MEMACCESS_PIECE_TAC =
  DMUL_MEMACCESS_VAR_TAC ORELSE D28_MEMACCESS_VAR_TAC ORELSE
  (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC[memaccess_inbounds; memaccess_inbounds_def;
               ALL; EX; FST; SND] THEN
   REPEAT CONJ_TAC THEN
   REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_ASM_TAC) THEN NO_TAC);;

let D28_DISCHARGE_MEMSAFE_TAC:tactic =
  fun (asl,w) ->
    let v,bod = dest_exists w in
    let eqn = lhand bod in
    let etm = rand(rand eqn) and evs = lhs eqn in
    let wit = DMUL_E2_WITNESS etm evs in
    (EXISTS_TAC wit THEN CONJ_TAC THENL
      [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
       REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
       D28_MEMACCESS_PIECE_TAC]) (asl,w);;

let D28_MEMSAFE_CONJ_TAC:tactic =
  let evty = `:(uarch_event)list` in
  fun (asl,w) ->
    let x = find (fun c -> is_exists c && type_of(fst(dest_exists c)) = evty)
                 (conjuncts w) in
    (SUBGOAL_THEN x MP_TAC THENL
      [D28_DISCHARGE_MEMSAFE_TAC;
       DISCH_THEN(fun th -> REWRITE_TAC[th])]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The precomputation, 0xac .. 0x710.                                        *)
(* ------------------------------------------------------------------------- *)

let d28_precomp_ms_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`]
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (stackpointer,4384) (word tables,12352) /\
     nonoverlapping (pt,112) (stackpointer,4384)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0xac) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 1328))) s =
                 pt /\
               read (memory :> bytes64(word_add stackpointer (word 1336))) s =
                 word tables /\
               read events s = e)
          (\s. read PC s = word(pc + 0x710) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [pt,112; word tables,12352; stackpointer,4384]
                   [stackpointer,4384])
          (rf ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 1488),960);
                      memory :> bytes(word_add stackpointer (word 3360),
                                      1024)])` in
  list_mk_forall
   ([`pt:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
     `e:(uarch_event)list`],body);;

let D28_PRECOMP_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  (* P, its extended form and entry 0: states 1 .. 12 *)
  D28_LOADPT_MS_SIM 0xac 1 THEN ARM_STEPS_TAC d28_x (2--4) THEN
  D28_PMUL_MS_SIM 5 THEN D28_KT_TO_T_MS_SIM 0x240 6 THEN
  ARM_STEPS_TAC d28_x (7--10) THEN D28_PMUL_MS_SIM 11 THEN
  D28_ENTRY_MS_SIM 0 0x270 12 THEN
  (* 2 P: states 13 .. 20 *)
  ARM_STEPS_TAC d28_x [13] THEN D28_DBL_MS_SIM 14 THEN
  ARM_STEPS_TAC d28_x (15--18) THEN D28_PMUL_MS_SIM 19 THEN
  D28_SEL_FROM_ACC_MS_SIM 20 THEN
  (* P again: states 21 .. 26 *)
  D28_LOADPT_MS_SIM 0x388 21 THEN ARM_STEPS_TAC d28_x (22--24) THEN
  D28_PMUL_MS_SIM 25 THEN D28_KT_TO_T_MS_SIM 0x51c 26 THEN
  (* the odd multiples 3 P, 5 P, 7 P into entries 1, 2, 3 *)
  EVERY (map (fun j ->
    let b = 27 + 8 * j and e = 0x550 + 0x9c * j in
    ARM_STEPS_TAC d28_x [b] THEN D28_ADD_MS_SIM (b+1) THEN
    ARM_STEPS_TAC d28_x ((b+2)--(b+5)) THEN D28_PMUL_MS_SIM (b+6) THEN
    D28_ENTRY_MS_SIM (j + 1) e (b+7)) (0--2)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D28_DISCHARGE_MEMSAFE_TAC;;

let D28_PRECOMP_MS = time prove
 (d28_precomp_ms_goal, D28_PRECOMP_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main loop, 0x710 .. 0x7d4.                                            *)
(* ------------------------------------------------------------------------- *)

let d28_ms_mframe =
 `read SP s = word_add stackpointer (word 304) /\
  read X0 s = word_add stackpointer (word 816) /\
  read (memory :> bytes64(word_add stackpointer (word 1336))) s =
    word tables /\
  read (memory :> bytes(word_add stackpointer (word 2448),449)) s =
    wnaf_bytes 4 n 449 /\
  read (memory :> bytes(word_add stackpointer (word 2904),449)) s =
    wnaf_bytes 8 m 449`;;

let d28_ms_ev =
 `exists ea. read events s = APPEND ea e /\
             memaccess_inbounds ea [word tables,12352; stackpointer,4384]
                                   [stackpointer,4384]`;;

let d28_ms_loopinv =
  let body = subst [d28_ms_mframe,`fr:bool`; d28_ms_ev,`ev:bool`]
   `(fr /\
     read (memory :> bytes64(word_add stackpointer (word 1344))) s =
       word_sub (word i) (word 1) /\
     ev) /\
    (read CF s <=> ~(i = 0))` in
  list_mk_abs([`i:num`; `s:armstate`],body);;

let d28_ms_mid =
  let body = subst [d28_ms_mframe,`fr:bool`; d28_ms_ev,`ev:bool`]
   `fr /\
    read (memory :> bytes64(word_add stackpointer (word 1344))) s = word i /\
    ev` in
  mk_abs(`s:armstate`,body);;

let d28_mainloop_ms_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`;
                    mk_abs(`s:armstate`,d28_ms_mframe),`fr:armstate->bool`]
   `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (stackpointer,4384) (word tables,12352)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x710) /\
               fr s /\
               read events s = e)
          (\s. read PC s = word(pc + 0x7d4) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,12352; stackpointer,4384]
                                       [stackpointer,4384])
          (rf ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 1344),8);
                      memory :> bytes(word_add stackpointer (word 1488),
                                      960)])`
  in
  let body' = rand(concl(TOP_DEPTH_CONV BETA_CONV body)) in
  list_mk_forall
   ([`n:num`; `m:num`; `tables:num`; `pc:num`; `stackpointer:int64`;
     `e:(uarch_event)list`],body');;

let D28_MS_CLOSE_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN D28_MEMSAFE_CONJ_TAC;;

let D28_MS_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC d28_x (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN D28_MEMSAFE_CONJ_TAC;;

let D28_MS_PSEG_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d28_x [1] THEN D28_DBL_MS_SIM 2 THEN
  ARM_STEPS_TAC d28_x (3--4) THEN
  D28_DIGIT_TAC 2448 `4` `n:num` 4 THEN
  D28_CBZ_TAC `4` `n:num` 5 THEN
  ASM_CASES_TAC `wnaf_digit 4 n i = &0` THENL
   [DMUL_PC_REWRITE_TAC 6 [ASSUME `wnaf_digit 4 n i = &0`] THEN
    D28_MS_CLOSE_TAC;
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 6 [ASSUME `~(wnaf_digit 4 n i = &0)`] THEN
  MP_TAC(SPECL [`4`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d28_x (7--10) THEN
  D28_SIGN_TAC `4` `n:num` `idx:num` 10 THEN
  ARM_STEPS_TAC d28_x (11--12) THEN
  D28_REG_TAC `X1` 12 `word_add stackpointer (word(3360 + 256 * idx)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D28_PTAB_ADDR]) THEN
  ARM_STEPS_TAC d28_x [13] THEN D28_SELP_MS_SIM 14 THEN
  ARM_STEPS_TAC d28_x [15] THEN D28_ADD_MS_SIM 16 THEN
  D28_MS_CLOSE_TAC;;

let D28_MS_BSEG_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d28_x (1--2) THEN
  D28_DIGIT_TAC 2904 `8` `m:num` 2 THEN
  D28_CBZ_TAC `8` `m:num` 3 THEN
  ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
   [DMUL_PC_REWRITE_TAC 4 [ASSUME `wnaf_digit 8 m i = &0`] THEN
    D28_MS_CLOSE_TAC;
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 4 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
  MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d28_x (5--8) THEN
  D28_SIGN_TAC `8` `m:num` `idx2:num` 8 THEN
  ARM_STEPS_TAC d28_x (9--11) THEN
  D28_REG_TAC `X1` 11 `word_add (word tables) (word(192 * idx2)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D28_BTAB_ADDR]) THEN
  ARM_STEPS_TAC d28_x [12] THEN D28_SELB_MS_SIM 13 THEN
  ARM_STEPS_TAC d28_x [14] THEN D28_MADD_MS_SIM 15 THEN
  D28_MS_CLOSE_TAC;;

let D28_MS_NEXT_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d28_x (1--3) THEN
  D28_MS_CLOSE_TAC THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 449 ==> i < 2 EXP 64`] THEN
  ARITH_TAC;;

let D28_MS_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d28_x [1] THEN D28_MS_CLOSE_TAC;;

let D28_MS_EXIT_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d28_x [1] THEN D28_MS_CLOSE_TAC;;

let D28_MAINLOOP_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; SOME_FLAGS] THEN
  ENSURES_WHILE_PDOWN_TAC `449` `pc + 0x75c` `pc + 0x7d0` d28_ms_loopinv
  THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    D28_MS_INIT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`]
    THEN ENSURES_SEQUENCE_TAC `pc + 0x7c4` d28_ms_mid THEN CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC `pc + 0x790` d28_ms_mid THEN CONJ_TAC THENL
       [D28_MS_PSEG_TAC; D28_MS_BSEG_TAC];
      D28_MS_NEXT_TAC];
    D28_MS_BACK_TAC;
    D28_MS_EXIT_TAC];;

let D28_MAINLOOP_MS = time prove
 (d28_mainloop_ms_goal, D28_MAINLOOP_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end, 0x7d4 .. 0x1544.                                                 *)
(* ------------------------------------------------------------------------- *)

let D28_TO56_MS_SIM =
  D28_MS_SIM 0x7d4 d28_to56_mc D28_TO56_MS [`read X0 s`; `pc + 0x7d4`];;
let D28_TOZINV_MS_SIM =
  D28_MS_SIM 0x954 d28_tozinv_mc D28_TOZINV_MS
   [`read SP s`; `read X0 s`; `pc + 0x954`];;
let D28_INV_MS_SIM =
  D28_MS_SIM 0x6660 bignum_inv_p448_mc D28_INV_MS
   [`read X0 s`; `read X1 s`; `pc + 0x6660`; `read SP s`; `read X30 s`];;
let D28_FINAL_MS_SIM =
  D28_MS_SIM 0xa14 d28_final_mc D28_FINAL_MS
   [`read SP s`; `read X0 s`; `res:int64`; `pc + 0xa14`];;

let d28_final_ms_goal =
  let body = subst [d28_regframe,`rf:armstate->armstate->bool`]
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4384) (word pc,0x7a48) /\
     nonoverlapping (res,112) (word pc,0x7a48) /\
     nonoverlapping (res,112) (stackpointer,4384)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x7d4) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 1400))) s =
               res /\
               read events s = e)
          (\s. read PC s = word(pc + 0x1544) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,4384]
                                       [res,112; stackpointer,4384])
          (rf ,,
           MAYCHANGE [memory :> bytes(res,112);
                      memory :> bytes(stackpointer,1480)])` in
  list_mk_forall
   ([`res:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
     `e:(uarch_event)list`],body);;

let D28_FINAL_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  D28_TO56_MS_SIM 1 THEN D28_TOZINV_MS_SIM 2 THEN
  ARM_STEPS_TAC d28_x (3--5) THEN
  D28_INV_MS_SIM 6 THEN ARM_STEPS_TAC d28_x [7] THEN
  D28_FINAL_MS_SIM 8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D28_DISCHARGE_MEMSAFE_TAC;;

let D28_FINAL_MS_SEG = time prove
 (d28_final_ms_goal, D28_FINAL_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main code, 0x2c .. 0x1544.                                            *)
(* ------------------------------------------------------------------------- *)

let D28_RECODE_MS_SIM wtm ktm =
  let simtac = ARM_SUBROUTINE_SIM_TAC
    (d28_cmc,d28_x,0x1574,d28_recode_mc,D448_LOCAL_RECODE_MEMSAFE)
    [`read X0 s`; `read X1 s`; wtm; ktm; `pc + 0x1574`; `read X30 s`;
     `read events s`] in
  fun n -> DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN simtac n;;

let D28_MS_TAC =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              D28_BYTES_LOADED_DATA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,7)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,7)` THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN BIGNUM_TERMRANGE_TAC `7` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 448 /\ m < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `448 = 64 * 7`]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 7)) s0` THEN
  ARM_STEPS_TAC d28_x (1--20) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 3360),8 * 8)) s20 = n /\
    read (memory :> bytes(word_add stackpointer (word 3424),8 * 8)) s20 = m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[D28_WORDLIST8_0];
    ALL_TAC] THEN
  ARM_STEPS_TAC d28_x (21--24) THEN
  D28_RECODE_MS_SIM `4` `n:num` 25 THEN
  ARM_STEPS_TAC d28_x (26--29) THEN
  D28_RECODE_MS_SIM `8` `m:num` 30 THEN
  ARM_STEPS_TAC d28_x (31--32) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC d28_x (33--34) THEN
  DMUL_LOCAL_MS_SIM_TAC (d28_x,D28_PRECOMP_MS)
   [`point:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 35 THEN
  DMUL_LOCAL_MS_SIM_TAC (d28_x,D28_MAINLOOP_MS)
   [`n:num`; `m:num`; `tables:num`; `pc:num`; `stackpointer:int64`;
    `read events s`] 36 THEN
  DMUL_LOCAL_MS_SIM_TAC (d28_x,D28_FINAL_MS_SEG)
   [`res:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 37 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D28_DISCHARGE_MEMSAFE_TAC;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_MEMSAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x9c)) /\
    ALL (nonoverlapping (stackpointer,4384))
        [(word pc,0x7a48); (word tables,12352); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0x7a48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read PC s = word(pc + 0x2c) /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
              read SP s = word_add stackpointer (word 304) /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read PC s = word(pc + 0x1544) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,56; point,112; bscalar,56; res,112;
                   stackpointer,4384; word tables,12352]
                  [res,112; stackpointer,4384])
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16; X17; X19; X20; X21; X22; X23;
                     X24; X25; X26; X27; X28; X29; X30] ,,
          MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12;
                     Q13; Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23;
                     Q24; Q25; Q26; Q27; Q28; Q29; Q30; Q31] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(res,112);
                     memory :> bytes(stackpointer,4384)])`,
  D28_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The standard ABI version, by hand since the core theorem has no f_events: *)
(* D8 .. D15 and X19 .. X29 are saved by the 11-instruction prologue and     *)
(* restored by the 12-instruction epilogue.                                  *)
(* ------------------------------------------------------------------------- *)

let D28_DQD = WORD_BLAST `(word_zx:int128->int64)(word_zx(x:int64)) = x`;;

let D28_SUBSAFE_TAC =
  let th' = REWRITE_RULE[D28_BYTES_LOADED_DATA; fst d28_x]
              EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_MEMSAFE in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS; SOME_FLAGS] in
  REWRITE_TAC[D28_BYTES_LOADED_DATA; fst d28_x] THEN
  REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4544 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`D8`; `D9`; `D10`; `D11`; `D12`; `D13`; `D14`; `D15`;
    `X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC d28_x (1--11) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s11:armstate`]
                       `read events s11 = e:(uarch_event)list`)
           (concl ev)
    then MP_TAC(SPECL [rand(concl ev); `res:int64`; `scalar:int64`;
                       `point:int64`; `bscalar:int64`; `tables:num`;
                       `pc:num`; `stackpointer:int64`] th')
    else NO_TAC) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ALIGNED_WORD_TAC THEN
    TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  REWRITE_TAC abi THEN
  ARM_BIGSTEP_TAC d28_x "s12" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC d28_x (13--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[D28_DQD] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x9c)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4544),4544))
        [(word pc,0x7a48); (word tables,12352); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0x7a48)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_mc pc tables) /\
              read PC s = word pc /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_table_data /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,56; point,112; bscalar,56; res,112;
                   word_sub stackpointer (word 4544),4544;
                   word tables,12352]
                  [res,112; word_sub stackpointer (word 4544),4544])
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE
           [memory :> bytes(res,112);
            memory :> bytes(word_sub stackpointer (word 4544),4544)])`,
  D28_SUBSAFE_TAC);;
