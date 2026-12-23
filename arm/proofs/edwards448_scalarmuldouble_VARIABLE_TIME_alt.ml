(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication n * P + m * B on edwards448, B the basepoint *)
(* of RFC 8032. NOT CONSTANT-TIME. Interleaved wNAF: width 5 for the input   *)
(* point P with a table of P, 3 P, ..., 15 P computed at run time, width 8   *)
(* for B with a precomputed table of B, 3 B, ..., 127 B in (x, y, d * x * y) *)
(* form, extended coordinates and radix-2^56 field arithmetic; the point     *)
(* operations are local subroutines.                                         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/utils/edwards448_scalarmulbase_common.ml";;
needs "arm/proofs/utils/p384_scalarmuldouble_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, and the data table from the .rodata section.                    *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf
        "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME_alt.o";;
 ****)

let edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc,
    edwards448_scalarmuldouble_VARIABLE_TIME_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "edwards448_scalarmuldouble_VARIABLE_TIME_alt_table"
      | "_edwards448_scalarmuldouble_VARIABLE_TIME_alt_table"
        -> "edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc"
    "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME_alt.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9ba53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &96))) *)
  w 0xa9015bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90263f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9036bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90473fb;         (* arm_STP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9057bfd;         (* arm_STP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  w 0xd13f03ff;         (* arm_SUB SP SP (rvalue (word 4032)) *)
  w 0xf907d3e0;         (* arm_STR X0 SP (Immediate_Offset (word 4000)) *)
  w 0xf907d7e2;         (* arm_STR X2 SP (Immediate_Offset (word 4008)) *)
  w 0x911003e4;         (* arm_ADD X4 SP (rvalue (word 1024)) *)
  w 0xa9401825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9412027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9422829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xf9401821;         (* arm_LDR X1 X1 (Immediate_Offset (word 48)) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9012087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9022889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c81;         (* arm_STP X1 XZR X4 (Immediate_Offset (iword (&48))) *)
  w 0x911103e4;         (* arm_ADD X4 SP (rvalue (word 1088)) *)
  w 0xa9401865;         (* arm_LDP X5 X6 X3 (Immediate_Offset (iword (&0))) *)
  w 0xa9412067;         (* arm_LDP X7 X8 X3 (Immediate_Offset (iword (&16))) *)
  w 0xa9422869;         (* arm_LDP X9 X10 X3 (Immediate_Offset (iword (&32))) *)
  w 0xf9401863;         (* arm_LDR X3 X3 (Immediate_Offset (word 48)) *)
  w 0xa9001885;         (* arm_STP X5 X6 X4 (Immediate_Offset (iword (&0))) *)
  w 0xa9012087;         (* arm_STP X7 X8 X4 (Immediate_Offset (iword (&16))) *)
  w 0xa9022889;         (* arm_STP X9 X10 X4 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c83;         (* arm_STP X3 XZR X4 (Immediate_Offset (iword (&48))) *)
  w 0x913003e0;         (* arm_ADD X0 SP (rvalue (word 3072)) *)
  w 0x911003e1;         (* arm_ADD X1 SP (rvalue (word 1024)) *)
  w 0xd28000a2;         (* arm_MOV X2 (rvalue (word 5)) *)
  w 0x94000ff0;         (* arm_BL (word 16320) *)
  w 0x913743e0;         (* arm_ADD X0 SP (rvalue (word 3536)) *)
  w 0x911103e1;         (* arm_ADD X1 SP (rvalue (word 1088)) *)
  w 0xd2800102;         (* arm_MOV X2 (rvalue (word 8)) *)
  w 0x94000fec;         (* arm_BL (word 16304) *)
  ADRP (mk_var("edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data",`:num`),0,140,2);
  ADD_rri64 (mk_var("edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data",`:num`),0,2,2);
  w 0xf907dbe2;         (* arm_STR X2 SP (Immediate_Offset (word 4016)) *)
  w 0x910803e0;         (* arm_ADD X0 SP (rvalue (word 512)) *)
  w 0xf947d7e4;         (* arm_LDR X4 SP (Immediate_Offset (word 4008)) *)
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
  w 0xa900140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9439885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&56))) *)
  w 0xa944a087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&72))) *)
  w 0xa945a889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&88))) *)
  w 0xf940348b;         (* arm_LDR X11 X4 (Immediate_Offset (word 104)) *)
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
  w 0xa904140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9051c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9062408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9072c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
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
  w 0xa918140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9191c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa91a2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa91b2c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa91c140b;         (* arm_STP X11 X5 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa91d1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa91e2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa91f100a;         (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0x9400172a;         (* arm_BL (word 23720) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x911003e1;         (* arm_ADD X1 SP (rvalue (word 1024)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x94000e54;         (* arm_BL (word 14672) *)
  w 0x940015d9;         (* arm_BL (word 22372) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0xf947d7e4;         (* arm_LDR X4 SP (Immediate_Offset (word 4008)) *)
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
  w 0xa900140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9439885;         (* arm_LDP X5 X6 X4 (Immediate_Offset (iword (&56))) *)
  w 0xa944a087;         (* arm_LDP X7 X8 X4 (Immediate_Offset (iword (&72))) *)
  w 0xa945a889;         (* arm_LDP X9 X10 X4 (Immediate_Offset (iword (&88))) *)
  w 0xf940348b;         (* arm_LDR X11 X4 (Immediate_Offset (word 104)) *)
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
  w 0xa904140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9051c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9062408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9072c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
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
  w 0xa918140c;         (* arm_STP X12 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9191c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa91a2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa91b2c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa91c140b;         (* arm_STP X11 X5 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa91d1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa91e2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa91f100a;         (* arm_STP X10 X4 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0x9400142b;         (* arm_BL (word 20652) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x94002789;         (* arm_BL (word 40484) *)
  w 0x94001547;         (* arm_BL (word 21788) *)
  w 0x94001426;         (* arm_BL (word 20632) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x911403e1;         (* arm_ADD X1 SP (rvalue (word 1280)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x94002635;         (* arm_BL (word 39124) *)
  w 0x940013f3;         (* arm_BL (word 20428) *)
  w 0x940012d2;         (* arm_BL (word 19272) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x911803e1;         (* arm_ADD X1 SP (rvalue (word 1536)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x940024e1;         (* arm_BL (word 37764) *)
  w 0x9400129f;         (* arm_BL (word 19068) *)
  w 0x9400117e;         (* arm_BL (word 17912) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x911c03e1;         (* arm_ADD X1 SP (rvalue (word 1792)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x9400238d;         (* arm_BL (word 36404) *)
  w 0x9400114b;         (* arm_BL (word 17708) *)
  w 0x9400102a;         (* arm_BL (word 16552) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x912003e1;         (* arm_ADD X1 SP (rvalue (word 2048)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x94002239;         (* arm_BL (word 35044) *)
  w 0x94000ff7;         (* arm_BL (word 16348) *)
  w 0x94000ed6;         (* arm_BL (word 15192) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x912403e1;         (* arm_ADD X1 SP (rvalue (word 2304)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x940020e5;         (* arm_BL (word 33684) *)
  w 0x94000ea3;         (* arm_BL (word 14988) *)
  w 0x94000d82;         (* arm_BL (word 13832) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x912803e1;         (* arm_ADD X1 SP (rvalue (word 2560)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xaa1f03e2;         (* arm_MOV X2 XZR *)
  w 0x94001f91;         (* arm_BL (word 32324) *)
  w 0x94000d4f;         (* arm_BL (word 13628) *)
  w 0x94000c2e;         (* arm_BL (word 12472) *)
  w 0xd28ceac4;         (* arm_MOV X4 (rvalue (word 26454)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e01fe4;         (* arm_MOVK X4 (word 255) 48 *)
  w 0x92ffe005;         (* arm_MOVN X5 (word 65280) 48 *)
  w 0x92ffe006;         (* arm_MOVN X6 (word 65280) 48 *)
  w 0x92ffe007;         (* arm_MOVN X7 (word 65280) 48 *)
  w 0xb27fdbe8;         (* arm_MOV X8 (rvalue (word 72057594037927934)) *)
  w 0x92ffe009;         (* arm_MOVN X9 (word 65280) 48 *)
  w 0x92ffe00a;         (* arm_MOVN X10 (word 65280) 48 *)
  w 0x92ffe00b;         (* arm_MOVN X11 (word 65280) 48 *)
  w 0xa90817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9091fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9482fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9483fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9493fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0x912c03e1;         (* arm_ADD X1 SP (rvalue (word 2816)) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9001424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9011424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9021424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9031424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9041424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9451404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9051424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9461404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9061424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9471404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9071424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa94c17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&192))) *)
  w 0xa9081424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&128))) *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9091424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&144))) *)
  w 0xa94e17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90a1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&160))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0xa90b1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90c1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&192))) *)
  w 0xa9491404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90d1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&208))) *)
  w 0xa94a1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90e1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&224))) *)
  w 0xa94b1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa90f1424;         (* arm_STP X4 X5 X1 (Immediate_Offset (iword (&240))) *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0xa9007c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9017c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9027c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&48))) *)
  w 0xa90c7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&192))) *)
  w 0xa90d7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&208))) *)
  w 0xa90e7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&224))) *)
  w 0xa90f7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&240))) *)
  w 0xa9047c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9057c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9067c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9077c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9087c04;         (* arm_STP X4 XZR X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9097c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&144))) *)
  w 0xa90a7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&160))) *)
  w 0xa90b7c1f;         (* arm_STP XZR XZR X0 (Immediate_Offset (iword (&176))) *)
  w 0xd2803801;         (* arm_MOV X1 (rvalue (word 448)) *)
  w 0xf907dfe1;         (* arm_STR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x94000345;         (* arm_BL (word 3348) *)
  w 0xf947dfe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x913003e2;         (* arm_ADD X2 SP (rvalue (word 3072)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xb40001a3;         (* arm_CBZ X3 (word 52) *)
  w 0x94000ac6;         (* arm_BL (word 11032) *)
  w 0xf947dfe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x913003e2;         (* arm_ADD X2 SP (rvalue (word 3072)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xeb1f007f;         (* arm_CMP X3 XZR *)
  w 0xda835464;         (* arm_CNEG X4 X3 Condition_MI *)
  w 0xda9f53e2;         (* arm_CSETM X2 Condition_MI *)
  w 0xd341fc84;         (* arm_LSR X4 X4 1 *)
  w 0x911003e1;         (* arm_ADD X1 SP (rvalue (word 1024)) *)
  w 0x8b042021;         (* arm_ADD X1 X1 (Shiftedreg X4 LSL 8) *)
  w 0x94001e1d;         (* arm_BL (word 30836) *)
  w 0x94000bdb;         (* arm_BL (word 12140) *)
  w 0xf947dfe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x913743e2;         (* arm_ADD X2 SP (rvalue (word 3536)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xb40001c3;         (* arm_CBZ X3 (word 56) *)
  w 0x94000ab6;         (* arm_BL (word 10968) *)
  w 0xf947dfe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x913743e2;         (* arm_ADD X2 SP (rvalue (word 3536)) *)
  w 0x38a16843;         (* arm_LDRSB X3 X2 (Register_Offset X1) *)
  w 0xeb1f007f;         (* arm_CMP X3 XZR *)
  w 0xda835464;         (* arm_CNEG X4 X3 Condition_MI *)
  w 0xda9f53e2;         (* arm_CSETM X2 Condition_MI *)
  w 0xd341fc84;         (* arm_LSR X4 X4 1 *)
  w 0xf947dbe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4016)) *)
  w 0x8b040484;         (* arm_ADD X4 X4 (Shiftedreg X4 LSL 1) *)
  w 0x8b041821;         (* arm_ADD X1 X1 (Shiftedreg X4 LSL 6) *)
  w 0x94001e50;         (* arm_BL (word 31040) *)
  w 0x9400157a;         (* arm_BL (word 21992) *)
  w 0xf947dfe1;         (* arm_LDR X1 SP (Immediate_Offset (word 4024)) *)
  w 0xf1000421;         (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  w 0xf907dfe1;         (* arm_STR X1 SP (Immediate_Offset (word 4024)) *)
  w 0x54fffb62;         (* arm_BCS (word 2097004) *)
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
  w 0x911003eb;         (* arm_ADD X11 SP (rvalue (word 1024)) *)
  w 0xa9001564;         (* arm_STP X4 X5 X11 (Immediate_Offset (iword (&0))) *)
  w 0xa9011d66;         (* arm_STP X6 X7 X11 (Immediate_Offset (iword (&16))) *)
  w 0xa9022568;         (* arm_STP X8 X9 X11 (Immediate_Offset (iword (&32))) *)
  w 0xf900196a;         (* arm_STR X10 X11 (Immediate_Offset (word 48)) *)
  w 0x911003e0;         (* arm_ADD X0 SP (rvalue (word 1024)) *)
  w 0x911003e1;         (* arm_ADD X1 SP (rvalue (word 1024)) *)
  w 0x94001e58;         (* arm_BL (word 31072) *)
  w 0x910803e0;         (* arm_ADD X0 SP (rvalue (word 512)) *)
  w 0x911003e4;         (* arm_ADD X4 SP (rvalue (word 1024)) *)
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
  w 0xf947d3e4;         (* arm_LDR X4 SP (Immediate_Offset (word 4000)) *)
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
  w 0x913f03ff;         (* arm_ADD SP SP (rvalue (word 4032)) *)
  w 0xa9457bfd;         (* arm_LDP X29 X30 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94473fb;         (* arm_LDP X27 X28 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9436bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94263f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9415bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&16))) *)
  w 0xa8c653f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&96))) *)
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
  w 0xa9400801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9441003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&64))) *)
  w 0x8b030021;         (* arm_ADD X1 X1 X3 *)
  w 0x8b040042;         (* arm_ADD X2 X2 X4 *)
  w 0xa9140be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9410801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9451003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&80))) *)
  w 0x8b030021;         (* arm_ADD X1 X1 X3 *)
  w 0x8b040042;         (* arm_ADD X2 X2 X4 *)
  w 0xa9150be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9420801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9461003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&96))) *)
  w 0x8b030021;         (* arm_ADD X1 X1 X3 *)
  w 0x8b040042;         (* arm_ADD X2 X2 X4 *)
  w 0xa9160be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9430801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9471003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b030021;         (* arm_ADD X1 X1 X3 *)
  w 0x8b040042;         (* arm_ADD X2 X2 X4 *)
  w 0xa9170be1;         (* arm_STP X1 X2 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9400801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9411003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9421805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9432007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b050029;         (* arm_ADD X9 X1 X5 *)
  w 0x8b06004a;         (* arm_ADD X10 X2 X6 *)
  w 0x8b07006b;         (* arm_ADD X11 X3 X7 *)
  w 0x8b08008c;         (* arm_ADD X12 X4 X8 *)
  w 0xd37ff82d;         (* arm_LSL X13 X1 1 *)
  w 0xd37ff84e;         (* arm_LSL X14 X2 1 *)
  w 0xd37ff86f;         (* arm_LSL X15 X3 1 *)
  w 0xd37ff884;         (* arm_LSL X4 X4 1 *)
  w 0xd37ff8b0;         (* arm_LSL X16 X5 1 *)
  w 0xd37ff8d1;         (* arm_LSL X17 X6 1 *)
  w 0xd37ff8f3;         (* arm_LSL X19 X7 1 *)
  w 0xd37ff908;         (* arm_LSL X8 X8 1 *)
  w 0xd37ff934;         (* arm_LSL X20 X9 1 *)
  w 0xd37ff955;         (* arm_LSL X21 X10 1 *)
  w 0xd37ff976;         (* arm_LSL X22 X11 1 *)
  w 0xd37ff997;         (* arm_LSL X23 X12 1 *)
  w 0xa9002be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90133eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90257f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9035ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513ef;         (* arm_STP X15 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90647f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723f3;         (* arm_STP X19 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b017c2c;         (* arm_MUL X12 X1 X1 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0x9b047c4d;         (* arm_MUL X13 X2 X4 *)
  w 0x9bc47c42;         (* arm_UMULH X2 X2 X4 *)
  w 0xeb0d0184;         (* arm_SUBS X4 X12 X13 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b037c6d;         (* arm_MUL X13 X3 X3 *)
  w 0x9bc37c63;         (* arm_UMULH X3 X3 X3 *)
  w 0xeb0d0084;         (* arm_SUBS X4 X4 X13 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b177d43;         (* arm_MUL X3 X10 X23 *)
  w 0x9bd77d4a;         (* arm_UMULH X10 X10 X23 *)
  w 0x9b0b7d6d;         (* arm_MUL X13 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab0d0063;         (* arm_ADDS X3 X3 X13 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0xab030084;         (* arm_ADDS X4 X4 X3 *)
  w 0x9a0a0042;         (* arm_ADC X2 X2 X10 *)
  w 0xeb0c0063;         (* arm_SUBS X3 X3 X12 *)
  w 0xda010141;         (* arm_SBC X1 X10 X1 *)
  w 0x9b097d2a;         (* arm_MUL X10 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0x9b057ca9;         (* arm_MUL X9 X5 X5 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b087cc5;         (* arm_MUL X5 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b077ce5;         (* arm_MUL X5 X7 X7 *)
  w 0x9bc77ce6;         (* arm_UMULH X6 X7 X7 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e042;         (* arm_EXTR X2 X2 X4 56 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e021;         (* arm_EXTR X1 X1 X3 56 *)
  w 0xa9401803;         (* arm_LDP X3 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9441fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&64))) *)
  w 0x9b077c66;         (* arm_MUL X6 X3 X7 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0xa9412007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa94527e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ce8;         (* arm_MUL X8 X7 X9 *)
  w 0x9bc97ce7;         (* arm_UMULH X7 X7 X9 *)
  w 0xeb0800c8;         (* arm_SUBS X8 X6 X8 *)
  w 0xda070067;         (* arm_SBC X7 X3 X7 *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9432fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xeb060146;         (* arm_SUBS X6 X10 X6 *)
  w 0xda030123;         (* arm_SBC X3 X9 X3 *)
  w 0xa9402be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa9422809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9462fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9432809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9472fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9401c03;         (* arm_LDP X3 X7 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6a;         (* arm_MUL X10 X3 X9 *)
  w 0x9bc97c63;         (* arm_UMULH X3 X3 X9 *)
  w 0x9b077ce9;         (* arm_MUL X9 X7 X7 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0xab090149;         (* arm_ADDS X9 X10 X9 *)
  w 0x9a070063;         (* arm_ADC X3 X3 X7 *)
  w 0xa9412807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9b0a7d47;         (* arm_MUL X7 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0xda0a006a;         (* arm_SBC X10 X3 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb090169;         (* arm_SUBS X9 X11 X9 *)
  w 0xda030183;         (* arm_SBC X3 X12 X3 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0x9a0b0063;         (* arm_ADC X3 X3 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xa942300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9473bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xa943300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xab0200e2;         (* arm_ADDS X2 X7 X2 *)
  w 0x9a1f0147;         (* arm_ADC X7 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab010121;         (* arm_ADDS X1 X9 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9402403;         (* arm_LDP X3 X9 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa94533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7c6d;         (* arm_MUL X13 X3 X12 *)
  w 0x9bcc7c63;         (* arm_UMULH X3 X3 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa94033e9;         (* arm_LDP X9 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d2f;         (* arm_MUL X15 X9 X14 *)
  w 0x9bce7d29;         (* arm_UMULH X9 X9 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e01ed;         (* arm_ADDS X13 X15 X14 *)
  w 0x9a0c0129;         (* arm_ADC X9 X9 X12 *)
  w 0xeb0b01ac;         (* arm_SUBS X12 X13 X11 *)
  w 0xda030129;         (* arm_SBC X9 X9 X3 *)
  w 0xa942380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa94743ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b107db1;         (* arm_MUL X17 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a0d0063;         (* arm_ADC X3 X3 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x9a0e0063;         (* arm_ADC X3 X3 X14 *)
  w 0xab020162;         (* arm_ADDS X2 X11 X2 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc4b;         (* arm_AND X11 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e062;         (* arm_EXTR X2 X3 X2 56 *)
  w 0xa9092fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0123;         (* arm_ADC X3 X9 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa90b27e7;         (* arm_STP X7 X9 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b020082;         (* arm_ADD X2 X4 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa90807e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90a0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9440801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9461805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9472007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b050029;         (* arm_ADD X9 X1 X5 *)
  w 0x8b06004a;         (* arm_ADD X10 X2 X6 *)
  w 0x8b07006b;         (* arm_ADD X11 X3 X7 *)
  w 0x8b08008c;         (* arm_ADD X12 X4 X8 *)
  w 0xd37ff82d;         (* arm_LSL X13 X1 1 *)
  w 0xd37ff84e;         (* arm_LSL X14 X2 1 *)
  w 0xd37ff86f;         (* arm_LSL X15 X3 1 *)
  w 0xd37ff884;         (* arm_LSL X4 X4 1 *)
  w 0xd37ff8b0;         (* arm_LSL X16 X5 1 *)
  w 0xd37ff8d1;         (* arm_LSL X17 X6 1 *)
  w 0xd37ff8f3;         (* arm_LSL X19 X7 1 *)
  w 0xd37ff908;         (* arm_LSL X8 X8 1 *)
  w 0xd37ff934;         (* arm_LSL X20 X9 1 *)
  w 0xd37ff955;         (* arm_LSL X21 X10 1 *)
  w 0xd37ff976;         (* arm_LSL X22 X11 1 *)
  w 0xd37ff997;         (* arm_LSL X23 X12 1 *)
  w 0xa9002be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90133eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90257f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9035ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513ef;         (* arm_STP X15 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90647f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723f3;         (* arm_STP X19 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b017c2c;         (* arm_MUL X12 X1 X1 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0x9b047c4d;         (* arm_MUL X13 X2 X4 *)
  w 0x9bc47c42;         (* arm_UMULH X2 X2 X4 *)
  w 0xeb0d0184;         (* arm_SUBS X4 X12 X13 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b037c6d;         (* arm_MUL X13 X3 X3 *)
  w 0x9bc37c63;         (* arm_UMULH X3 X3 X3 *)
  w 0xeb0d0084;         (* arm_SUBS X4 X4 X13 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b177d43;         (* arm_MUL X3 X10 X23 *)
  w 0x9bd77d4a;         (* arm_UMULH X10 X10 X23 *)
  w 0x9b0b7d6d;         (* arm_MUL X13 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab0d0063;         (* arm_ADDS X3 X3 X13 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0xab030084;         (* arm_ADDS X4 X4 X3 *)
  w 0x9a0a0042;         (* arm_ADC X2 X2 X10 *)
  w 0xeb0c0063;         (* arm_SUBS X3 X3 X12 *)
  w 0xda010141;         (* arm_SBC X1 X10 X1 *)
  w 0x9b097d2a;         (* arm_MUL X10 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0x9b057ca9;         (* arm_MUL X9 X5 X5 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b087cc5;         (* arm_MUL X5 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b077ce5;         (* arm_MUL X5 X7 X7 *)
  w 0x9bc77ce6;         (* arm_UMULH X6 X7 X7 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e042;         (* arm_EXTR X2 X2 X4 56 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e021;         (* arm_EXTR X1 X1 X3 56 *)
  w 0xa9441803;         (* arm_LDP X3 X6 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9441fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&64))) *)
  w 0x9b077c66;         (* arm_MUL X6 X3 X7 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0xa9452007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa94527e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ce8;         (* arm_MUL X8 X7 X9 *)
  w 0x9bc97ce7;         (* arm_UMULH X7 X7 X9 *)
  w 0xeb0800c8;         (* arm_SUBS X8 X6 X8 *)
  w 0xda070067;         (* arm_SBC X7 X3 X7 *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9432fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xeb060146;         (* arm_SUBS X6 X10 X6 *)
  w 0xda030123;         (* arm_SBC X3 X9 X3 *)
  w 0xa9402be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa9462809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9462fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9472809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9472fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9441c03;         (* arm_LDP X3 X7 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6a;         (* arm_MUL X10 X3 X9 *)
  w 0x9bc97c63;         (* arm_UMULH X3 X3 X9 *)
  w 0x9b077ce9;         (* arm_MUL X9 X7 X7 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0xab090149;         (* arm_ADDS X9 X10 X9 *)
  w 0x9a070063;         (* arm_ADC X3 X3 X7 *)
  w 0xa9452807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&80))) *)
  w 0x9b0a7d47;         (* arm_MUL X7 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0xda0a006a;         (* arm_SBC X10 X3 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb090169;         (* arm_SUBS X9 X11 X9 *)
  w 0xda030183;         (* arm_SBC X3 X12 X3 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0x9a0b0063;         (* arm_ADC X3 X3 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xa946300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9473bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xa947300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&112))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xab0200e2;         (* arm_ADDS X2 X7 X2 *)
  w 0x9a1f0147;         (* arm_ADC X7 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab010121;         (* arm_ADDS X1 X9 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9442403;         (* arm_LDP X3 X9 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa94533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7c6d;         (* arm_MUL X13 X3 X12 *)
  w 0x9bcc7c63;         (* arm_UMULH X3 X3 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa94033e9;         (* arm_LDP X9 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d2f;         (* arm_MUL X15 X9 X14 *)
  w 0x9bce7d29;         (* arm_UMULH X9 X9 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e01ed;         (* arm_ADDS X13 X15 X14 *)
  w 0x9a0c0129;         (* arm_ADC X9 X9 X12 *)
  w 0xeb0b01ac;         (* arm_SUBS X12 X13 X11 *)
  w 0xda030129;         (* arm_SBC X9 X9 X3 *)
  w 0xa946380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa94743ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b107db1;         (* arm_MUL X17 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a0d0063;         (* arm_ADC X3 X3 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x9a0e0063;         (* arm_ADC X3 X3 X14 *)
  w 0xab020162;         (* arm_ADDS X2 X11 X2 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc4b;         (* arm_AND X11 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e062;         (* arm_EXTR X2 X3 X2 56 *)
  w 0xa90d2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0123;         (* arm_ADC X3 X9 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa90f27e7;         (* arm_STP X7 X9 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b020082;         (* arm_ADD X2 X4 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa90c07e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90e0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&224))) *)
  w 0xa9480801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9491003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa94a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa94b2007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&176))) *)
  w 0x8b050029;         (* arm_ADD X9 X1 X5 *)
  w 0x8b06004a;         (* arm_ADD X10 X2 X6 *)
  w 0x8b07006b;         (* arm_ADD X11 X3 X7 *)
  w 0x8b08008c;         (* arm_ADD X12 X4 X8 *)
  w 0xd37ff82d;         (* arm_LSL X13 X1 1 *)
  w 0xd37ff84e;         (* arm_LSL X14 X2 1 *)
  w 0xd37ff86f;         (* arm_LSL X15 X3 1 *)
  w 0xd37ff884;         (* arm_LSL X4 X4 1 *)
  w 0xd37ff8b0;         (* arm_LSL X16 X5 1 *)
  w 0xd37ff8d1;         (* arm_LSL X17 X6 1 *)
  w 0xd37ff8f3;         (* arm_LSL X19 X7 1 *)
  w 0xd37ff908;         (* arm_LSL X8 X8 1 *)
  w 0xd37ff934;         (* arm_LSL X20 X9 1 *)
  w 0xd37ff955;         (* arm_LSL X21 X10 1 *)
  w 0xd37ff976;         (* arm_LSL X22 X11 1 *)
  w 0xd37ff997;         (* arm_LSL X23 X12 1 *)
  w 0xa9002be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90133eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90257f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9035ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513ef;         (* arm_STP X15 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90647f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723f3;         (* arm_STP X19 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b017c2c;         (* arm_MUL X12 X1 X1 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0x9b047c4d;         (* arm_MUL X13 X2 X4 *)
  w 0x9bc47c42;         (* arm_UMULH X2 X2 X4 *)
  w 0xeb0d0184;         (* arm_SUBS X4 X12 X13 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b037c6d;         (* arm_MUL X13 X3 X3 *)
  w 0x9bc37c63;         (* arm_UMULH X3 X3 X3 *)
  w 0xeb0d0084;         (* arm_SUBS X4 X4 X13 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b177d43;         (* arm_MUL X3 X10 X23 *)
  w 0x9bd77d4a;         (* arm_UMULH X10 X10 X23 *)
  w 0x9b0b7d6d;         (* arm_MUL X13 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab0d0063;         (* arm_ADDS X3 X3 X13 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0xab030084;         (* arm_ADDS X4 X4 X3 *)
  w 0x9a0a0042;         (* arm_ADC X2 X2 X10 *)
  w 0xeb0c0063;         (* arm_SUBS X3 X3 X12 *)
  w 0xda010141;         (* arm_SBC X1 X10 X1 *)
  w 0x9b097d2a;         (* arm_MUL X10 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0x9b057ca9;         (* arm_MUL X9 X5 X5 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b087cc5;         (* arm_MUL X5 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b077ce5;         (* arm_MUL X5 X7 X7 *)
  w 0x9bc77ce6;         (* arm_UMULH X6 X7 X7 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e042;         (* arm_EXTR X2 X2 X4 56 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e021;         (* arm_EXTR X1 X1 X3 56 *)
  w 0xa9481803;         (* arm_LDP X3 X6 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9441fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&64))) *)
  w 0x9b077c66;         (* arm_MUL X6 X3 X7 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0xa9492007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa94527e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ce8;         (* arm_MUL X8 X7 X9 *)
  w 0x9bc97ce7;         (* arm_UMULH X7 X7 X9 *)
  w 0xeb0800c8;         (* arm_SUBS X8 X6 X8 *)
  w 0xda070067;         (* arm_SBC X7 X3 X7 *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9432fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xeb060146;         (* arm_SUBS X6 X10 X6 *)
  w 0xda030123;         (* arm_SBC X3 X9 X3 *)
  w 0xa9402be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa94a2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa9462fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94b2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa9472fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9481c03;         (* arm_LDP X3 X7 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6a;         (* arm_MUL X10 X3 X9 *)
  w 0x9bc97c63;         (* arm_UMULH X3 X3 X9 *)
  w 0x9b077ce9;         (* arm_MUL X9 X7 X7 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0xab090149;         (* arm_ADDS X9 X10 X9 *)
  w 0x9a070063;         (* arm_ADC X3 X3 X7 *)
  w 0xa9492807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&144))) *)
  w 0x9b0a7d47;         (* arm_MUL X7 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0xda0a006a;         (* arm_SBC X10 X3 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb090169;         (* arm_SUBS X9 X11 X9 *)
  w 0xda030183;         (* arm_SBC X3 X12 X3 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0x9a0b0063;         (* arm_ADC X3 X3 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xa94a300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa9473bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xa94b300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&176))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xab0200e2;         (* arm_ADDS X2 X7 X2 *)
  w 0x9a1f0147;         (* arm_ADC X7 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab010121;         (* arm_ADDS X1 X9 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9482403;         (* arm_LDP X3 X9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa94533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7c6d;         (* arm_MUL X13 X3 X12 *)
  w 0x9bcc7c63;         (* arm_UMULH X3 X3 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa94033e9;         (* arm_LDP X9 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d2f;         (* arm_MUL X15 X9 X14 *)
  w 0x9bce7d29;         (* arm_UMULH X9 X9 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e01ed;         (* arm_ADDS X13 X15 X14 *)
  w 0x9a0c0129;         (* arm_ADC X9 X9 X12 *)
  w 0xeb0b01ac;         (* arm_SUBS X12 X13 X11 *)
  w 0xda030129;         (* arm_SBC X9 X9 X3 *)
  w 0xa94a380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa94743ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b107db1;         (* arm_MUL X17 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a0d0063;         (* arm_ADC X3 X3 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x9a0e0063;         (* arm_ADC X3 X3 X14 *)
  w 0xab020162;         (* arm_ADDS X2 X11 X2 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc4b;         (* arm_AND X11 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e062;         (* arm_EXTR X2 X3 X2 56 *)
  w 0xa9112fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0123;         (* arm_ADC X3 X9 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa91327e7;         (* arm_STP X7 X9 SP (Immediate_Offset (iword (&304))) *)
  w 0x8b020082;         (* arm_ADD X2 X4 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa91007e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9120be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9540be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95513e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0x8b050029;         (* arm_ADD X9 X1 X5 *)
  w 0x8b06004a;         (* arm_ADD X10 X2 X6 *)
  w 0x8b07006b;         (* arm_ADD X11 X3 X7 *)
  w 0x8b08008c;         (* arm_ADD X12 X4 X8 *)
  w 0xd37ff82d;         (* arm_LSL X13 X1 1 *)
  w 0xd37ff84e;         (* arm_LSL X14 X2 1 *)
  w 0xd37ff86f;         (* arm_LSL X15 X3 1 *)
  w 0xd37ff884;         (* arm_LSL X4 X4 1 *)
  w 0xd37ff8b0;         (* arm_LSL X16 X5 1 *)
  w 0xd37ff8d1;         (* arm_LSL X17 X6 1 *)
  w 0xd37ff8f3;         (* arm_LSL X19 X7 1 *)
  w 0xd37ff908;         (* arm_LSL X8 X8 1 *)
  w 0xd37ff934;         (* arm_LSL X20 X9 1 *)
  w 0xd37ff955;         (* arm_LSL X21 X10 1 *)
  w 0xd37ff976;         (* arm_LSL X22 X11 1 *)
  w 0xd37ff997;         (* arm_LSL X23 X12 1 *)
  w 0xa9002be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90133eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90257f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9035ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513ef;         (* arm_STP X15 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90647f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723f3;         (* arm_STP X19 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b017c2c;         (* arm_MUL X12 X1 X1 *)
  w 0x9bc17c21;         (* arm_UMULH X1 X1 X1 *)
  w 0x9b047c4d;         (* arm_MUL X13 X2 X4 *)
  w 0x9bc47c42;         (* arm_UMULH X2 X2 X4 *)
  w 0xeb0d0184;         (* arm_SUBS X4 X12 X13 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b037c6d;         (* arm_MUL X13 X3 X3 *)
  w 0x9bc37c63;         (* arm_UMULH X3 X3 X3 *)
  w 0xeb0d0084;         (* arm_SUBS X4 X4 X13 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b177d43;         (* arm_MUL X3 X10 X23 *)
  w 0x9bd77d4a;         (* arm_UMULH X10 X10 X23 *)
  w 0x9b0b7d6d;         (* arm_MUL X13 X11 X11 *)
  w 0x9bcb7d6b;         (* arm_UMULH X11 X11 X11 *)
  w 0xab0d0063;         (* arm_ADDS X3 X3 X13 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0xab030084;         (* arm_ADDS X4 X4 X3 *)
  w 0x9a0a0042;         (* arm_ADC X2 X2 X10 *)
  w 0xeb0c0063;         (* arm_SUBS X3 X3 X12 *)
  w 0xda010141;         (* arm_SBC X1 X10 X1 *)
  w 0x9b097d2a;         (* arm_MUL X10 X9 X9 *)
  w 0x9bc97d29;         (* arm_UMULH X9 X9 X9 *)
  w 0xab0a0063;         (* arm_ADDS X3 X3 X10 *)
  w 0x9a090021;         (* arm_ADC X1 X1 X9 *)
  w 0x9b057ca9;         (* arm_MUL X9 X5 X5 *)
  w 0x9bc57ca5;         (* arm_UMULH X5 X5 X5 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b087cc5;         (* arm_MUL X5 X6 X8 *)
  w 0x9bc87cc6;         (* arm_UMULH X6 X6 X8 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b077ce5;         (* arm_MUL X5 X7 X7 *)
  w 0x9bc77ce6;         (* arm_UMULH X6 X7 X7 *)
  w 0xab050063;         (* arm_ADDS X3 X3 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e042;         (* arm_EXTR X2 X2 X4 56 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e021;         (* arm_EXTR X1 X1 X3 56 *)
  w 0xa9541be3;         (* arm_LDP X3 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9441fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&64))) *)
  w 0x9b077c66;         (* arm_MUL X6 X3 X7 *)
  w 0x9bc77c63;         (* arm_UMULH X3 X3 X7 *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94527e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097ce8;         (* arm_MUL X8 X7 X9 *)
  w 0x9bc97ce7;         (* arm_UMULH X7 X7 X9 *)
  w 0xeb0800c8;         (* arm_SUBS X8 X6 X8 *)
  w 0xda070067;         (* arm_SBC X7 X3 X7 *)
  w 0xa9412be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9432fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xeb060146;         (* arm_SUBS X6 X10 X6 *)
  w 0xda030123;         (* arm_SBC X3 X9 X3 *)
  w 0xa9402be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa9562be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9462fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a0108;         (* arm_ADDS X8 X8 X10 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9572be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9472fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0b7d2a;         (* arm_MUL X10 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab0100c1;         (* arm_ADDS X1 X6 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa9541fe3;         (* arm_LDP X3 X7 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097c6a;         (* arm_MUL X10 X3 X9 *)
  w 0x9bc97c63;         (* arm_UMULH X3 X3 X9 *)
  w 0x9b077ce9;         (* arm_MUL X9 X7 X7 *)
  w 0x9bc77ce7;         (* arm_UMULH X7 X7 X7 *)
  w 0xab090149;         (* arm_ADDS X9 X10 X9 *)
  w 0x9a070063;         (* arm_ADC X3 X3 X7 *)
  w 0xa9552be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b0a7d47;         (* arm_MUL X7 X10 X10 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0xeb070127;         (* arm_SUBS X7 X9 X7 *)
  w 0xda0a006a;         (* arm_SBC X10 X3 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb090169;         (* arm_SUBS X9 X11 X9 *)
  w 0xda030183;         (* arm_SBC X3 X12 X3 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e0129;         (* arm_ADDS X9 X9 X14 *)
  w 0x9a0b0063;         (* arm_ADC X3 X3 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xa95633eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9473bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b0d7d6e;         (* arm_MUL X14 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xa95733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x9bcc7d8c;         (* arm_UMULH X12 X12 X12 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0063;         (* arm_ADC X3 X3 X12 *)
  w 0xab0200e2;         (* arm_ADDS X2 X7 X2 *)
  w 0x9a1f0147;         (* arm_ADC X7 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0e2;         (* arm_EXTR X2 X7 X2 56 *)
  w 0xab010121;         (* arm_ADDS X1 X9 X1 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa95427e3;         (* arm_LDP X3 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b0c7c6d;         (* arm_MUL X13 X3 X12 *)
  w 0x9bcc7c63;         (* arm_UMULH X3 X3 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a090063;         (* arm_ADC X3 X3 X9 *)
  w 0xa94033e9;         (* arm_LDP X9 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d2f;         (* arm_MUL X15 X9 X14 *)
  w 0x9bce7d29;         (* arm_UMULH X9 X9 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e01ed;         (* arm_ADDS X13 X15 X14 *)
  w 0x9a0c0129;         (* arm_ADC X9 X9 X12 *)
  w 0xeb0b01ac;         (* arm_SUBS X12 X13 X11 *)
  w 0xda030129;         (* arm_SBC X9 X9 X3 *)
  w 0xa9563bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&352))) *)
  w 0xa94743ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b107db1;         (* arm_MUL X17 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab11016b;         (* arm_ADDS X11 X11 X17 *)
  w 0x9a0d0063;         (* arm_ADC X3 X3 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d016b;         (* arm_ADDS X11 X11 X13 *)
  w 0x9a0e0063;         (* arm_ADC X3 X3 X14 *)
  w 0xab020162;         (* arm_ADDS X2 X11 X2 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9240dc4b;         (* arm_AND X11 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e062;         (* arm_EXTR X2 X3 X2 56 *)
  w 0xa9192fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&400))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0123;         (* arm_ADC X3 X9 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e061;         (* arm_EXTR X1 X3 X1 56 *)
  w 0xa91b27e7;         (* arm_STP X7 X9 SP (Immediate_Offset (iword (&432))) *)
  w 0x8b020082;         (* arm_ADD X2 X4 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa91807e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91a0be3;         (* arm_STP X3 X2 SP (Immediate_Offset (iword (&416))) *)
  w 0xb27fdfe1;         (* arm_MOV X1 (rvalue (word 144115188075855870)) *)
  w 0xb27edbe2;         (* arm_MOV X2 (rvalue (word 144115188075855868)) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0x8b050067;         (* arm_ADD X7 X3 X5 *)
  w 0x8b0100a5;         (* arm_ADD X5 X5 X1 *)
  w 0xcb0300a3;         (* arm_SUB X3 X5 X3 *)
  w 0x8b060085;         (* arm_ADD X5 X4 X6 *)
  w 0x8b0100c6;         (* arm_ADD X6 X6 X1 *)
  w 0xcb0400c4;         (* arm_SUB X4 X6 X4 *)
  w 0xa91417e7;         (* arm_STP X7 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91c1003;         (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x8b050067;         (* arm_ADD X7 X3 X5 *)
  w 0x8b0100a5;         (* arm_ADD X5 X5 X1 *)
  w 0xcb0300a3;         (* arm_SUB X3 X5 X3 *)
  w 0x8b060085;         (* arm_ADD X5 X4 X6 *)
  w 0x8b0100c6;         (* arm_ADD X6 X6 X1 *)
  w 0xcb0400c4;         (* arm_SUB X4 X6 X4 *)
  w 0xa91517e7;         (* arm_STP X7 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0xa91d1003;         (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b050067;         (* arm_ADD X7 X3 X5 *)
  w 0x8b0200a2;         (* arm_ADD X2 X5 X2 *)
  w 0xcb030042;         (* arm_SUB X2 X2 X3 *)
  w 0x8b060083;         (* arm_ADD X3 X4 X6 *)
  w 0x8b0100c5;         (* arm_ADD X5 X6 X1 *)
  w 0xcb0400a4;         (* arm_SUB X4 X5 X4 *)
  w 0xa9160fe7;         (* arm_STP X7 X3 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91e1002;         (* arm_STP X2 X4 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94b0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b040046;         (* arm_ADD X6 X2 X4 *)
  w 0x8b010084;         (* arm_ADD X4 X4 X1 *)
  w 0xcb020082;         (* arm_SUB X2 X4 X2 *)
  w 0x8b050064;         (* arm_ADD X4 X3 X5 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0xcb030021;         (* arm_SUB X1 X1 X3 *)
  w 0xa91713e6;         (* arm_STP X6 X4 SP (Immediate_Offset (iword (&368))) *)
  w 0xa91f0402;         (* arm_STP X2 X1 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd29fffa1;         (* arm_MOV X1 (rvalue (word 65533)) *)
  w 0xf2bfffe1;         (* arm_MOVK X1 (word 65535) 16 *)
  w 0xf2dfffe1;         (* arm_MOVK X1 (word 65535) 32 *)
  w 0xf2e05fe1;         (* arm_MOVK X1 (word 767) 48 *)
  w 0xd29fff42;         (* arm_MOV X2 (rvalue (word 65530)) *)
  w 0xf2bfffe2;         (* arm_MOVK X2 (word 65535) 16 *)
  w 0xf2dfffe2;         (* arm_MOVK X2 (word 65535) 32 *)
  w 0xf2e05fe2;         (* arm_MOVK X2 (word 767) 48 *)
  w 0xa95813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x8b010063;         (* arm_ADD X3 X3 X1 *)
  w 0xcb050063;         (* arm_SUB X3 X3 X5 *)
  w 0xcb070063;         (* arm_SUB X3 X3 X7 *)
  w 0x9240dc65;         (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b010084;         (* arm_ADD X4 X4 X1 *)
  w 0xcb060084;         (* arm_SUB X4 X4 X6 *)
  w 0xcb080084;         (* arm_SUB X4 X4 X8 *)
  w 0x8b030083;         (* arm_ADD X3 X4 X3 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa9591fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&400))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0x8b0100c6;         (* arm_ADD X6 X6 X1 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0xcb0a00c6;         (* arm_SUB X6 X6 X10 *)
  w 0x8b0300c3;         (* arm_ADD X3 X6 X3 *)
  w 0x9240dc66;         (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b0100e7;         (* arm_ADD X7 X7 X1 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0300e3;         (* arm_ADD X3 X7 X3 *)
  w 0x9240dc67;         (* arm_AND X7 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa9191c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&416))) *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b0200c6;         (* arm_ADD X6 X6 X2 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0xcb0a00c6;         (* arm_SUB X6 X6 X10 *)
  w 0x8b0300c3;         (* arm_ADD X3 X6 X3 *)
  w 0x9240dc66;         (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b0100e7;         (* arm_ADD X7 X7 X1 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0300e3;         (* arm_ADD X3 X7 X3 *)
  w 0x9240dc67;         (* arm_AND X7 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa95b27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b010108;         (* arm_ADD X8 X8 X1 *)
  w 0xcb0a0108;         (* arm_SUB X8 X8 X10 *)
  w 0xcb0c0108;         (* arm_SUB X8 X8 X12 *)
  w 0x8b030103;         (* arm_ADD X3 X8 X3 *)
  w 0x9240dc68;         (* arm_AND X8 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b010129;         (* arm_ADD X9 X9 X1 *)
  w 0xcb0b0129;         (* arm_SUB X9 X9 X11 *)
  w 0xcb0d0129;         (* arm_SUB X9 X9 X13 *)
  w 0x8b030123;         (* arm_ADD X3 X9 X3 *)
  w 0x9240dc69;         (* arm_AND X9 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa91b2408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&432))) *)
  w 0x8b0300a5;         (* arm_ADD X5 X5 X3 *)
  w 0xa9181005;         (* arm_STP X5 X4 X0 (Immediate_Offset (iword (&384))) *)
  w 0x8b0300c3;         (* arm_ADD X3 X6 X3 *)
  w 0xa91a1c03;         (* arm_STP X3 X7 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x8b030063;         (* arm_ADD X3 X3 X3 *)
  w 0x8b010063;         (* arm_ADD X3 X3 X1 *)
  w 0xcb050063;         (* arm_SUB X3 X3 X5 *)
  w 0xcb070063;         (* arm_SUB X3 X3 X7 *)
  w 0x9240dc65;         (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b040084;         (* arm_ADD X4 X4 X4 *)
  w 0x8b010084;         (* arm_ADD X4 X4 X1 *)
  w 0xcb060084;         (* arm_SUB X4 X4 X6 *)
  w 0xcb080084;         (* arm_SUB X4 X4 X8 *)
  w 0x8b030083;         (* arm_ADD X3 X4 X3 *)
  w 0x9240dc64;         (* arm_AND X4 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa9511fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0x8b0600c6;         (* arm_ADD X6 X6 X6 *)
  w 0x8b0100c6;         (* arm_ADD X6 X6 X1 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0xcb0a00c6;         (* arm_SUB X6 X6 X10 *)
  w 0x8b0300c3;         (* arm_ADD X3 X6 X3 *)
  w 0x9240dc66;         (* arm_AND X6 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0x8b0700e7;         (* arm_ADD X7 X7 X7 *)
  w 0x8b0100e7;         (* arm_ADD X7 X7 X1 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0300e3;         (* arm_ADD X3 X7 X3 *)
  w 0x9240dc67;         (* arm_AND X7 X3 (rvalue (word 72057594037927935)) *)
  w 0xd378fc63;         (* arm_LSR X3 X3 56 *)
  w 0xa9191fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9521fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b0600c6;         (* arm_ADD X6 X6 X6 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0xcb080042;         (* arm_SUB X2 X2 X8 *)
  w 0xcb0a0042;         (* arm_SUB X2 X2 X10 *)
  w 0x8b030042;         (* arm_ADD X2 X2 X3 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0700e6;         (* arm_ADD X6 X7 X7 *)
  w 0x8b0100c6;         (* arm_ADD X6 X6 X1 *)
  w 0xcb0900c6;         (* arm_SUB X6 X6 X9 *)
  w 0xcb0b00c6;         (* arm_SUB X6 X6 X11 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc46;         (* arm_AND X6 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94b2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b0700e7;         (* arm_ADD X7 X7 X7 *)
  w 0x8b0100e7;         (* arm_ADD X7 X7 X1 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0200e2;         (* arm_ADD X2 X7 X2 *)
  w 0x9240dc47;         (* arm_AND X7 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b080108;         (* arm_ADD X8 X8 X8 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xcb0a0021;         (* arm_SUB X1 X1 X10 *)
  w 0xcb0c0021;         (* arm_SUB X1 X1 X12 *)
  w 0x8b020021;         (* arm_ADD X1 X1 X2 *)
  w 0x9240dc22;         (* arm_AND X2 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0xa91b0be7;         (* arm_STP X7 X2 SP (Immediate_Offset (iword (&432))) *)
  w 0x8b0100a2;         (* arm_ADD X2 X5 X1 *)
  w 0xa91813e2;         (* arm_STP X2 X4 SP (Immediate_Offset (iword (&384))) *)
  w 0x8b010061;         (* arm_ADD X1 X3 X1 *)
  w 0xa91a1be1;         (* arm_STP X1 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9580801;         (* arm_LDP X1 X2 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9591003;         (* arm_LDP X3 X4 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a1805;         (* arm_LDP X5 X6 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b2007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa9582be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0x8b050031;         (* arm_ADD X17 X1 X5 *)
  w 0x8b060053;         (* arm_ADD X19 X2 X6 *)
  w 0x8b070074;         (* arm_ADD X20 X3 X7 *)
  w 0x8b080095;         (* arm_ADD X21 X4 X8 *)
  w 0x8b0d0136;         (* arm_ADD X22 X9 X13 *)
  w 0x8b0e0157;         (* arm_ADD X23 X10 X14 *)
  w 0x8b0f0178;         (* arm_ADD X24 X11 X15 *)
  w 0x8b100199;         (* arm_ADD X25 X12 X16 *)
  w 0xa9004ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90157f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9025ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90367f8;         (* arm_STP X24 X25 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097c3a;         (* arm_MUL X26 X1 X9 *)
  w 0x9bc97c21;         (* arm_UMULH X1 X1 X9 *)
  w 0x9b0c7c49;         (* arm_MUL X9 X2 X12 *)
  w 0x9bcc7c42;         (* arm_UMULH X2 X2 X12 *)
  w 0xeb090349;         (* arm_SUBS X9 X26 X9 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b0b7c6c;         (* arm_MUL X12 X3 X11 *)
  w 0x9bcb7c63;         (* arm_UMULH X3 X3 X11 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b0a7c83;         (* arm_MUL X3 X4 X10 *)
  w 0x9bca7c84;         (* arm_UMULH X4 X4 X10 *)
  w 0xeb030123;         (* arm_SUBS X3 X9 X3 *)
  w 0xda040042;         (* arm_SBC X2 X2 X4 *)
  w 0x9b197e64;         (* arm_MUL X4 X19 X25 *)
  w 0x9bd97e69;         (* arm_UMULH X9 X19 X25 *)
  w 0x9b187e8a;         (* arm_MUL X10 X20 X24 *)
  w 0x9bd87e8b;         (* arm_UMULH X11 X20 X24 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b177eaa;         (* arm_MUL X10 X21 X23 *)
  w 0x9bd77eab;         (* arm_UMULH X11 X21 X23 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0xab040063;         (* arm_ADDS X3 X3 X4 *)
  w 0x9a090042;         (* arm_ADC X2 X2 X9 *)
  w 0xeb1a0084;         (* arm_SUBS X4 X4 X26 *)
  w 0xda010121;         (* arm_SBC X1 X9 X1 *)
  w 0x9b167e29;         (* arm_MUL X9 X17 X22 *)
  w 0x9bd67e2a;         (* arm_UMULH X10 X17 X22 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a0a0021;         (* arm_ADC X1 X1 X10 *)
  w 0x9b0d7ca9;         (* arm_MUL X9 X5 X13 *)
  w 0x9bcd7ca5;         (* arm_UMULH X5 X5 X13 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b107cc5;         (* arm_MUL X5 X6 X16 *)
  w 0x9bd07cc6;         (* arm_UMULH X6 X6 X16 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0f7ce5;         (* arm_MUL X5 X7 X15 *)
  w 0x9bcf7ce6;         (* arm_UMULH X6 X7 X15 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0e7d05;         (* arm_MUL X5 X8 X14 *)
  w 0x9bce7d06;         (* arm_UMULH X6 X8 X14 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc65;         (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e042;         (* arm_EXTR X2 X2 X3 56 *)
  w 0x9240dc83;         (* arm_AND X3 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e021;         (* arm_EXTR X1 X1 X4 56 *)
  w 0xa9581804;         (* arm_LDP X4 X6 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x9b077cc8;         (* arm_MUL X8 X6 X7 *)
  w 0x9bc77cc6;         (* arm_UMULH X6 X6 X7 *)
  w 0xab080127;         (* arm_ADDS X7 X9 X8 *)
  w 0x9a060084;         (* arm_ADC X4 X4 X6 *)
  w 0xa9592006;         (* arm_LDP X6 X8 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x9bca7cc6;         (* arm_UMULH X6 X6 X10 *)
  w 0xeb0b00ea;         (* arm_SUBS X10 X7 X11 *)
  w 0xda060086;         (* arm_SBC X6 X4 X6 *)
  w 0x9b097d0b;         (* arm_MUL X11 X8 X9 *)
  w 0x9bc97d08;         (* arm_UMULH X8 X8 X9 *)
  w 0xeb0b0149;         (* arm_SUBS X9 X10 X11 *)
  w 0xda0800c6;         (* arm_SBC X6 X6 X8 *)
  w 0xa9412be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0x9b0b7d4c;         (* arm_MUL X12 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a0a0108;         (* arm_ADC X8 X8 X10 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0xeb070167;         (* arm_SUBS X7 X11 X7 *)
  w 0xda040104;         (* arm_SBC X4 X8 X4 *)
  w 0xa9402be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94233eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a080084;         (* arm_ADC X4 X4 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa95a2808;         (* arm_LDP X8 X10 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95a33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab080128;         (* arm_ADDS X8 X9 X8 *)
  w 0x9a0a00c6;         (* arm_ADC X6 X6 X10 *)
  w 0xa95b2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b0c7d2d;         (* arm_MUL X13 X9 X12 *)
  w 0x9bcc7d29;         (* arm_UMULH X9 X9 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b0b7d49;         (* arm_MUL X9 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0c2;         (* arm_EXTR X2 X6 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9581c04;         (* arm_LDP X4 X7 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95833eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&384))) *)
  w 0xa959380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&400))) *)
  w 0x9b097c8f;         (* arm_MUL X15 X4 X9 *)
  w 0x9bc97c84;         (* arm_UMULH X4 X4 X9 *)
  w 0x9b0c7ce9;         (* arm_MUL X9 X7 X12 *)
  w 0x9bcc7ce7;         (* arm_UMULH X7 X7 X12 *)
  w 0xab0901e9;         (* arm_ADDS X9 X15 X9 *)
  w 0x9a070084;         (* arm_ADC X4 X4 X7 *)
  w 0x9b0b7da7;         (* arm_MUL X7 X13 X11 *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab070127;         (* arm_ADDS X7 X9 X7 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0x9b0a7dc9;         (* arm_MUL X9 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xeb0900e9;         (* arm_SUBS X9 X7 X9 *)
  w 0xda0a008a;         (* arm_SBC X10 X4 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d8f;         (* arm_MUL X15 X12 X14 *)
  w 0x9bce7d8c;         (* arm_UMULH X12 X12 X14 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb0701e7;         (* arm_SUBS X7 X15 X7 *)
  w 0xda040184;         (* arm_SBC X4 X12 X4 *)
  w 0xa9403bec;         (* arm_LDP X12 X14 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94243ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab1100e7;         (* arm_ADDS X7 X7 X17 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b107dcc;         (* arm_MUL X12 X14 X16 *)
  w 0x9bd07dcd;         (* arm_UMULH X13 X14 X16 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7d6c;         (* arm_MUL X12 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0xa95a300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b4c11;         (* arm_LDP X17 X19 X0 (Immediate_Offset (iword (&432))) *)
  w 0x9b0d7d74;         (* arm_MUL X20 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab140129;         (* arm_ADDS X9 X9 X20 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b107d8b;         (* arm_MUL X11 X12 X16 *)
  w 0x9bd07d8c;         (* arm_UMULH X12 X12 X16 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0f7e2b;         (* arm_MUL X11 X17 X15 *)
  w 0x9bcf7e2c;         (* arm_UMULH X12 X17 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0e7e6b;         (* arm_MUL X11 X19 X14 *)
  w 0x9bce7e6c;         (* arm_UMULH X12 X19 X14 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0149;         (* arm_ADC X9 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e122;         (* arm_EXTR X2 X9 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9582404;         (* arm_LDP X4 X9 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&400))) *)
  w 0xa959380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95843ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0c7c91;         (* arm_MUL X17 X4 X12 *)
  w 0x9bcc7c84;         (* arm_UMULH X4 X4 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c022b;         (* arm_ADDS X11 X17 X12 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b107da9;         (* arm_MUL X9 X13 X16 *)
  w 0x9bd07dac;         (* arm_UMULH X12 X13 X16 *)
  w 0xab090169;         (* arm_ADDS X9 X11 X9 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b0f7dcb;         (* arm_MUL X11 X14 X15 *)
  w 0x9bcf7dcc;         (* arm_UMULH X12 X14 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9424ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0e7d74;         (* arm_MUL X20 X11 X14 *)
  w 0x9bce7d6b;         (* arm_UMULH X11 X11 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e028d;         (* arm_ADDS X13 X20 X14 *)
  w 0x9a0c016b;         (* arm_ADC X11 X11 X12 *)
  w 0x9b137dec;         (* arm_MUL X12 X15 X19 *)
  w 0x9bd37dee;         (* arm_UMULH X14 X15 X19 *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0x9b117e0d;         (* arm_MUL X13 X16 X17 *)
  w 0x9bd17e0e;         (* arm_UMULH X14 X16 X17 *)
  w 0xab0d018c;         (* arm_ADDS X12 X12 X13 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xda04016b;         (* arm_SBC X11 X11 X4 *)
  w 0xa95a380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95b4c11;         (* arm_LDP X17 X19 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95a57f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b107db6;         (* arm_MUL X22 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab160129;         (* arm_ADDS X9 X9 X22 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b157e2d;         (* arm_MUL X13 X17 X21 *)
  w 0x9bd57e2e;         (* arm_UMULH X14 X17 X21 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b147e6d;         (* arm_MUL X13 X19 X20 *)
  w 0x9bd47e6e;         (* arm_UMULH X14 X19 X20 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc49;         (* arm_AND X9 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e082;         (* arm_EXTR X2 X4 X2 56 *)
  w 0xa901240a;         (* arm_STP X10 X9 X0 (Immediate_Offset (iword (&16))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0164;         (* arm_ADC X4 X11 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9032407;         (* arm_STP X7 X9 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b020062;         (* arm_ADD X2 X3 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa9000404;         (* arm_STP X4 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9020803;         (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9540be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95513e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95c2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95d300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95e380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95f400f;         (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&496))) *)
  w 0x8b050031;         (* arm_ADD X17 X1 X5 *)
  w 0x8b060053;         (* arm_ADD X19 X2 X6 *)
  w 0x8b070074;         (* arm_ADD X20 X3 X7 *)
  w 0x8b080095;         (* arm_ADD X21 X4 X8 *)
  w 0x8b0d0136;         (* arm_ADD X22 X9 X13 *)
  w 0x8b0e0157;         (* arm_ADD X23 X10 X14 *)
  w 0x8b0f0178;         (* arm_ADD X24 X11 X15 *)
  w 0x8b100199;         (* arm_ADD X25 X12 X16 *)
  w 0xa9004ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90157f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9025ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90367f8;         (* arm_STP X24 X25 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097c3a;         (* arm_MUL X26 X1 X9 *)
  w 0x9bc97c21;         (* arm_UMULH X1 X1 X9 *)
  w 0x9b0c7c49;         (* arm_MUL X9 X2 X12 *)
  w 0x9bcc7c42;         (* arm_UMULH X2 X2 X12 *)
  w 0xeb090349;         (* arm_SUBS X9 X26 X9 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b0b7c6c;         (* arm_MUL X12 X3 X11 *)
  w 0x9bcb7c63;         (* arm_UMULH X3 X3 X11 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b0a7c83;         (* arm_MUL X3 X4 X10 *)
  w 0x9bca7c84;         (* arm_UMULH X4 X4 X10 *)
  w 0xeb030123;         (* arm_SUBS X3 X9 X3 *)
  w 0xda040042;         (* arm_SBC X2 X2 X4 *)
  w 0x9b197e64;         (* arm_MUL X4 X19 X25 *)
  w 0x9bd97e69;         (* arm_UMULH X9 X19 X25 *)
  w 0x9b187e8a;         (* arm_MUL X10 X20 X24 *)
  w 0x9bd87e8b;         (* arm_UMULH X11 X20 X24 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b177eaa;         (* arm_MUL X10 X21 X23 *)
  w 0x9bd77eab;         (* arm_UMULH X11 X21 X23 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0xab040063;         (* arm_ADDS X3 X3 X4 *)
  w 0x9a090042;         (* arm_ADC X2 X2 X9 *)
  w 0xeb1a0084;         (* arm_SUBS X4 X4 X26 *)
  w 0xda010121;         (* arm_SBC X1 X9 X1 *)
  w 0x9b167e29;         (* arm_MUL X9 X17 X22 *)
  w 0x9bd67e2a;         (* arm_UMULH X10 X17 X22 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a0a0021;         (* arm_ADC X1 X1 X10 *)
  w 0x9b0d7ca9;         (* arm_MUL X9 X5 X13 *)
  w 0x9bcd7ca5;         (* arm_UMULH X5 X5 X13 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b107cc5;         (* arm_MUL X5 X6 X16 *)
  w 0x9bd07cc6;         (* arm_UMULH X6 X6 X16 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0f7ce5;         (* arm_MUL X5 X7 X15 *)
  w 0x9bcf7ce6;         (* arm_UMULH X6 X7 X15 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0e7d05;         (* arm_MUL X5 X8 X14 *)
  w 0x9bce7d06;         (* arm_UMULH X6 X8 X14 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc65;         (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e042;         (* arm_EXTR X2 X2 X3 56 *)
  w 0x9240dc83;         (* arm_AND X3 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e021;         (* arm_EXTR X1 X1 X4 56 *)
  w 0xa9541be4;         (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95c2007;         (* arm_LDP X7 X8 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x9b077cc8;         (* arm_MUL X8 X6 X7 *)
  w 0x9bc77cc6;         (* arm_UMULH X6 X6 X7 *)
  w 0xab080127;         (* arm_ADDS X7 X9 X8 *)
  w 0x9a060084;         (* arm_ADC X4 X4 X6 *)
  w 0xa95523e6;         (* arm_LDP X6 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95d2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&464))) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x9bca7cc6;         (* arm_UMULH X6 X6 X10 *)
  w 0xeb0b00ea;         (* arm_SUBS X10 X7 X11 *)
  w 0xda060086;         (* arm_SBC X6 X4 X6 *)
  w 0x9b097d0b;         (* arm_MUL X11 X8 X9 *)
  w 0x9bc97d08;         (* arm_UMULH X8 X8 X9 *)
  w 0xeb0b0149;         (* arm_SUBS X9 X10 X11 *)
  w 0xda0800c6;         (* arm_SBC X6 X6 X8 *)
  w 0xa9412be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0x9b0b7d4c;         (* arm_MUL X12 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a0a0108;         (* arm_ADC X8 X8 X10 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0xeb070167;         (* arm_SUBS X7 X11 X7 *)
  w 0xda040104;         (* arm_SBC X4 X8 X4 *)
  w 0xa9402be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94233eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a080084;         (* arm_ADC X4 X4 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9562be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95e300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab080128;         (* arm_ADDS X8 X9 X8 *)
  w 0x9a0a00c6;         (* arm_ADC X6 X6 X10 *)
  w 0xa9572be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95f300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&496))) *)
  w 0x9b0c7d2d;         (* arm_MUL X13 X9 X12 *)
  w 0x9bcc7d29;         (* arm_UMULH X9 X9 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b0b7d49;         (* arm_MUL X9 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0c2;         (* arm_EXTR X2 X6 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9541fe4;         (* arm_LDP X4 X7 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95d2809;         (* arm_LDP X9 X10 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95c300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa9553bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c8f;         (* arm_MUL X15 X4 X9 *)
  w 0x9bc97c84;         (* arm_UMULH X4 X4 X9 *)
  w 0x9b0c7ce9;         (* arm_MUL X9 X7 X12 *)
  w 0x9bcc7ce7;         (* arm_UMULH X7 X7 X12 *)
  w 0xab0901e9;         (* arm_ADDS X9 X15 X9 *)
  w 0x9a070084;         (* arm_ADC X4 X4 X7 *)
  w 0x9b0b7da7;         (* arm_MUL X7 X13 X11 *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab070127;         (* arm_ADDS X7 X9 X7 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0x9b0a7dc9;         (* arm_MUL X9 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xeb0900e9;         (* arm_SUBS X9 X7 X9 *)
  w 0xda0a008a;         (* arm_SBC X10 X4 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d8f;         (* arm_MUL X15 X12 X14 *)
  w 0x9bce7d8c;         (* arm_UMULH X12 X12 X14 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb0701e7;         (* arm_SUBS X7 X15 X7 *)
  w 0xda040184;         (* arm_SBC X4 X12 X4 *)
  w 0xa9403bec;         (* arm_LDP X12 X14 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94243ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab1100e7;         (* arm_ADDS X7 X7 X17 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b107dcc;         (* arm_MUL X12 X14 X16 *)
  w 0x9bd07dcd;         (* arm_UMULH X13 X14 X16 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7d6c;         (* arm_MUL X12 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0xa95633eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95f380d;         (* arm_LDP X13 X14 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95e400f;         (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa9574ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b0d7d74;         (* arm_MUL X20 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab140129;         (* arm_ADDS X9 X9 X20 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b107d8b;         (* arm_MUL X11 X12 X16 *)
  w 0x9bd07d8c;         (* arm_UMULH X12 X12 X16 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0f7e2b;         (* arm_MUL X11 X17 X15 *)
  w 0x9bcf7e2c;         (* arm_UMULH X12 X17 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0e7e6b;         (* arm_MUL X11 X19 X14 *)
  w 0x9bce7e6c;         (* arm_UMULH X12 X19 X14 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0149;         (* arm_ADC X9 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e122;         (* arm_EXTR X2 X9 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa95427e4;         (* arm_LDP X4 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95d300b;         (* arm_LDP X11 X12 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa9553bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95c400f;         (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b0c7c91;         (* arm_MUL X17 X4 X12 *)
  w 0x9bcc7c84;         (* arm_UMULH X4 X4 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c022b;         (* arm_ADDS X11 X17 X12 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b107da9;         (* arm_MUL X9 X13 X16 *)
  w 0x9bd07dac;         (* arm_UMULH X12 X13 X16 *)
  w 0xab090169;         (* arm_ADDS X9 X11 X9 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b0f7dcb;         (* arm_MUL X11 X14 X15 *)
  w 0x9bcf7dcc;         (* arm_UMULH X12 X14 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9424ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0e7d74;         (* arm_MUL X20 X11 X14 *)
  w 0x9bce7d6b;         (* arm_UMULH X11 X11 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e028d;         (* arm_ADDS X13 X20 X14 *)
  w 0x9a0c016b;         (* arm_ADC X11 X11 X12 *)
  w 0x9b137dec;         (* arm_MUL X12 X15 X19 *)
  w 0x9bd37dee;         (* arm_UMULH X14 X15 X19 *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0x9b117e0d;         (* arm_MUL X13 X16 X17 *)
  w 0x9bd17e0e;         (* arm_UMULH X14 X16 X17 *)
  w 0xab0d018c;         (* arm_ADDS X12 X12 X13 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xda04016b;         (* arm_SBC X11 X11 X4 *)
  w 0xa9563bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95f400f;         (* arm_LDP X15 X16 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa9574ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95e5414;         (* arm_LDP X20 X21 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b107db6;         (* arm_MUL X22 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab160129;         (* arm_ADDS X9 X9 X22 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b157e2d;         (* arm_MUL X13 X17 X21 *)
  w 0x9bd57e2e;         (* arm_UMULH X14 X17 X21 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b147e6d;         (* arm_MUL X13 X19 X20 *)
  w 0x9bd47e6e;         (* arm_UMULH X14 X19 X20 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc49;         (* arm_AND X9 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e082;         (* arm_EXTR X2 X4 X2 56 *)
  w 0xa905240a;         (* arm_STP X10 X9 X0 (Immediate_Offset (iword (&80))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0164;         (* arm_ADC X4 X11 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9072407;         (* arm_STP X7 X9 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b020062;         (* arm_ADD X2 X3 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa9040404;         (* arm_STP X4 X1 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9060803;         (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9540be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95513e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9582be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0x8b050031;         (* arm_ADD X17 X1 X5 *)
  w 0x8b060053;         (* arm_ADD X19 X2 X6 *)
  w 0x8b070074;         (* arm_ADD X20 X3 X7 *)
  w 0x8b080095;         (* arm_ADD X21 X4 X8 *)
  w 0x8b0d0136;         (* arm_ADD X22 X9 X13 *)
  w 0x8b0e0157;         (* arm_ADD X23 X10 X14 *)
  w 0x8b0f0178;         (* arm_ADD X24 X11 X15 *)
  w 0x8b100199;         (* arm_ADD X25 X12 X16 *)
  w 0xa9004ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90157f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9025ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90367f8;         (* arm_STP X24 X25 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097c3a;         (* arm_MUL X26 X1 X9 *)
  w 0x9bc97c21;         (* arm_UMULH X1 X1 X9 *)
  w 0x9b0c7c49;         (* arm_MUL X9 X2 X12 *)
  w 0x9bcc7c42;         (* arm_UMULH X2 X2 X12 *)
  w 0xeb090349;         (* arm_SUBS X9 X26 X9 *)
  w 0xda020022;         (* arm_SBC X2 X1 X2 *)
  w 0x9b0b7c6c;         (* arm_MUL X12 X3 X11 *)
  w 0x9bcb7c63;         (* arm_UMULH X3 X3 X11 *)
  w 0xeb0c0129;         (* arm_SUBS X9 X9 X12 *)
  w 0xda030042;         (* arm_SBC X2 X2 X3 *)
  w 0x9b0a7c83;         (* arm_MUL X3 X4 X10 *)
  w 0x9bca7c84;         (* arm_UMULH X4 X4 X10 *)
  w 0xeb030123;         (* arm_SUBS X3 X9 X3 *)
  w 0xda040042;         (* arm_SBC X2 X2 X4 *)
  w 0x9b197e64;         (* arm_MUL X4 X19 X25 *)
  w 0x9bd97e69;         (* arm_UMULH X9 X19 X25 *)
  w 0x9b187e8a;         (* arm_MUL X10 X20 X24 *)
  w 0x9bd87e8b;         (* arm_UMULH X11 X20 X24 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b177eaa;         (* arm_MUL X10 X21 X23 *)
  w 0x9bd77eab;         (* arm_UMULH X11 X21 X23 *)
  w 0xab0a0084;         (* arm_ADDS X4 X4 X10 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0xab040063;         (* arm_ADDS X3 X3 X4 *)
  w 0x9a090042;         (* arm_ADC X2 X2 X9 *)
  w 0xeb1a0084;         (* arm_SUBS X4 X4 X26 *)
  w 0xda010121;         (* arm_SBC X1 X9 X1 *)
  w 0x9b167e29;         (* arm_MUL X9 X17 X22 *)
  w 0x9bd67e2a;         (* arm_UMULH X10 X17 X22 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0x9a0a0021;         (* arm_ADC X1 X1 X10 *)
  w 0x9b0d7ca9;         (* arm_MUL X9 X5 X13 *)
  w 0x9bcd7ca5;         (* arm_UMULH X5 X5 X13 *)
  w 0xab090063;         (* arm_ADDS X3 X3 X9 *)
  w 0x9a050042;         (* arm_ADC X2 X2 X5 *)
  w 0x9b107cc5;         (* arm_MUL X5 X6 X16 *)
  w 0x9bd07cc6;         (* arm_UMULH X6 X6 X16 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0f7ce5;         (* arm_MUL X5 X7 X15 *)
  w 0x9bcf7ce6;         (* arm_UMULH X6 X7 X15 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9b0e7d05;         (* arm_MUL X5 X8 X14 *)
  w 0x9bce7d06;         (* arm_UMULH X6 X8 X14 *)
  w 0xab050084;         (* arm_ADDS X4 X4 X5 *)
  w 0x9a060021;         (* arm_ADC X1 X1 X6 *)
  w 0x9240dc65;         (* arm_AND X5 X3 (rvalue (word 72057594037927935)) *)
  w 0x93c3e042;         (* arm_EXTR X2 X2 X3 56 *)
  w 0x9240dc83;         (* arm_AND X3 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e021;         (* arm_EXTR X1 X1 X4 56 *)
  w 0xa9541be4;         (* arm_LDP X4 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b087c89;         (* arm_MUL X9 X4 X8 *)
  w 0x9bc87c84;         (* arm_UMULH X4 X4 X8 *)
  w 0x9b077cc8;         (* arm_MUL X8 X6 X7 *)
  w 0x9bc77cc6;         (* arm_UMULH X6 X6 X7 *)
  w 0xab080127;         (* arm_ADDS X7 X9 X8 *)
  w 0x9a060084;         (* arm_ADC X4 X4 X6 *)
  w 0xa95523e6;         (* arm_LDP X6 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x9bca7cc6;         (* arm_UMULH X6 X6 X10 *)
  w 0xeb0b00ea;         (* arm_SUBS X10 X7 X11 *)
  w 0xda060086;         (* arm_SBC X6 X4 X6 *)
  w 0x9b097d0b;         (* arm_MUL X11 X8 X9 *)
  w 0x9bc97d08;         (* arm_UMULH X8 X8 X9 *)
  w 0xeb0b0149;         (* arm_SUBS X9 X10 X11 *)
  w 0xda0800c6;         (* arm_SBC X6 X6 X8 *)
  w 0xa9412be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0x9b0b7d4c;         (* arm_MUL X12 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0c01ab;         (* arm_ADDS X11 X13 X12 *)
  w 0x9a0a0108;         (* arm_ADC X8 X8 X10 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0xeb070167;         (* arm_SUBS X7 X11 X7 *)
  w 0xda040104;         (* arm_SBC X4 X8 X4 *)
  w 0xa9402be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94233eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a080084;         (* arm_ADC X4 X4 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0800e7;         (* arm_ADDS X7 X7 X8 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9562be8;         (* arm_LDP X8 X10 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95a33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0c7d0d;         (* arm_MUL X13 X8 X12 *)
  w 0x9bcc7d08;         (* arm_UMULH X8 X8 X12 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0x9b0b7d48;         (* arm_MUL X8 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab080128;         (* arm_ADDS X8 X9 X8 *)
  w 0x9a0a00c6;         (* arm_ADC X6 X6 X10 *)
  w 0xa9572be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b0c7d2d;         (* arm_MUL X13 X9 X12 *)
  w 0x9bcc7d29;         (* arm_UMULH X9 X9 X12 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b0b7d49;         (* arm_MUL X9 X10 X11 *)
  w 0x9bcb7d4a;         (* arm_UMULH X10 X10 X11 *)
  w 0xab0900e7;         (* arm_ADDS X7 X7 X9 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xab020102;         (* arm_ADDS X2 X8 X2 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9240dc48;         (* arm_AND X8 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e0c2;         (* arm_EXTR X2 X6 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc26;         (* arm_AND X6 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa9541fe4;         (* arm_LDP X4 X7 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95833eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9553bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c8f;         (* arm_MUL X15 X4 X9 *)
  w 0x9bc97c84;         (* arm_UMULH X4 X4 X9 *)
  w 0x9b0c7ce9;         (* arm_MUL X9 X7 X12 *)
  w 0x9bcc7ce7;         (* arm_UMULH X7 X7 X12 *)
  w 0xab0901e9;         (* arm_ADDS X9 X15 X9 *)
  w 0x9a070084;         (* arm_ADC X4 X4 X7 *)
  w 0x9b0b7da7;         (* arm_MUL X7 X13 X11 *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab070127;         (* arm_ADDS X7 X9 X7 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0x9b0a7dc9;         (* arm_MUL X9 X14 X10 *)
  w 0x9bca7dca;         (* arm_UMULH X10 X14 X10 *)
  w 0xeb0900e9;         (* arm_SUBS X9 X7 X9 *)
  w 0xda0a008a;         (* arm_SBC X10 X4 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b0e7d8f;         (* arm_MUL X15 X12 X14 *)
  w 0x9bce7d8c;         (* arm_UMULH X12 X12 X14 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0xeb0701e7;         (* arm_SUBS X7 X15 X7 *)
  w 0xda040184;         (* arm_SBC X4 X12 X4 *)
  w 0xa9403bec;         (* arm_LDP X12 X14 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94243ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab1100e7;         (* arm_ADDS X7 X7 X17 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b107dcc;         (* arm_MUL X12 X14 X16 *)
  w 0x9bd07dcd;         (* arm_UMULH X13 X14 X16 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7d6c;         (* arm_MUL X12 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x9a0b0084;         (* arm_ADC X4 X4 X11 *)
  w 0xa95633eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9574ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b0d7d74;         (* arm_MUL X20 X11 X13 *)
  w 0x9bcd7d6b;         (* arm_UMULH X11 X11 X13 *)
  w 0xab140129;         (* arm_ADDS X9 X9 X20 *)
  w 0x9a0b014a;         (* arm_ADC X10 X10 X11 *)
  w 0x9b107d8b;         (* arm_MUL X11 X12 X16 *)
  w 0x9bd07d8c;         (* arm_UMULH X12 X12 X16 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0f7e2b;         (* arm_MUL X11 X17 X15 *)
  w 0x9bcf7e2c;         (* arm_UMULH X12 X17 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c014a;         (* arm_ADC X10 X10 X12 *)
  w 0x9b0e7e6b;         (* arm_MUL X11 X19 X14 *)
  w 0x9bce7e6c;         (* arm_UMULH X12 X19 X14 *)
  w 0xab0b00e7;         (* arm_ADDS X7 X7 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0149;         (* arm_ADC X9 X10 XZR *)
  w 0x9240dc4a;         (* arm_AND X10 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e122;         (* arm_EXTR X2 X9 X2 56 *)
  w 0xab0100e1;         (* arm_ADDS X1 X7 X1 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc27;         (* arm_AND X7 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa95427e4;         (* arm_LDP X4 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9553bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95843ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0c7c91;         (* arm_MUL X17 X4 X12 *)
  w 0x9bcc7c84;         (* arm_UMULH X4 X4 X12 *)
  w 0x9b0b7d2c;         (* arm_MUL X12 X9 X11 *)
  w 0x9bcb7d29;         (* arm_UMULH X9 X9 X11 *)
  w 0xab0c022b;         (* arm_ADDS X11 X17 X12 *)
  w 0x9a090084;         (* arm_ADC X4 X4 X9 *)
  w 0x9b107da9;         (* arm_MUL X9 X13 X16 *)
  w 0x9bd07dac;         (* arm_UMULH X12 X13 X16 *)
  w 0xab090169;         (* arm_ADDS X9 X11 X9 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0x9b0f7dcb;         (* arm_MUL X11 X14 X15 *)
  w 0x9bcf7dcc;         (* arm_UMULH X12 X14 X15 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x9a0c0084;         (* arm_ADC X4 X4 X12 *)
  w 0xa94033eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9424ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b0e7d74;         (* arm_MUL X20 X11 X14 *)
  w 0x9bce7d6b;         (* arm_UMULH X11 X11 X14 *)
  w 0x9b0d7d8e;         (* arm_MUL X14 X12 X13 *)
  w 0x9bcd7d8c;         (* arm_UMULH X12 X12 X13 *)
  w 0xab0e028d;         (* arm_ADDS X13 X20 X14 *)
  w 0x9a0c016b;         (* arm_ADC X11 X11 X12 *)
  w 0x9b137dec;         (* arm_MUL X12 X15 X19 *)
  w 0x9bd37dee;         (* arm_UMULH X14 X15 X19 *)
  w 0xab0c01ac;         (* arm_ADDS X12 X13 X12 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0x9b117e0d;         (* arm_MUL X13 X16 X17 *)
  w 0x9bd17e0e;         (* arm_UMULH X14 X16 X17 *)
  w 0xab0d018c;         (* arm_ADDS X12 X12 X13 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0xeb09018c;         (* arm_SUBS X12 X12 X9 *)
  w 0xda04016b;         (* arm_SBC X11 X11 X4 *)
  w 0xa9563bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9574ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95a57f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b107db6;         (* arm_MUL X22 X13 X16 *)
  w 0x9bd07dad;         (* arm_UMULH X13 X13 X16 *)
  w 0xab160129;         (* arm_ADDS X9 X9 X22 *)
  w 0x9a0d0084;         (* arm_ADC X4 X4 X13 *)
  w 0x9b0f7dcd;         (* arm_MUL X13 X14 X15 *)
  w 0x9bcf7dce;         (* arm_UMULH X14 X14 X15 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b157e2d;         (* arm_MUL X13 X17 X21 *)
  w 0x9bd57e2e;         (* arm_UMULH X14 X17 X21 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0x9b147e6d;         (* arm_MUL X13 X19 X20 *)
  w 0x9bd47e6e;         (* arm_UMULH X14 X19 X20 *)
  w 0xab0d0129;         (* arm_ADDS X9 X9 X13 *)
  w 0x9a0e0084;         (* arm_ADC X4 X4 X14 *)
  w 0xab020122;         (* arm_ADDS X2 X9 X2 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9240dc49;         (* arm_AND X9 X2 (rvalue (word 72057594037927935)) *)
  w 0x93c2e082;         (* arm_EXTR X2 X4 X2 56 *)
  w 0xa909240a;         (* arm_STP X10 X9 X0 (Immediate_Offset (iword (&144))) *)
  w 0xab010181;         (* arm_ADDS X1 X12 X1 *)
  w 0x9a1f0164;         (* arm_ADC X4 X11 XZR *)
  w 0x9240dc29;         (* arm_AND X9 X1 (rvalue (word 72057594037927935)) *)
  w 0x93c1e081;         (* arm_EXTR X1 X4 X1 56 *)
  w 0xa90b2407;         (* arm_STP X7 X9 X0 (Immediate_Offset (iword (&176))) *)
  w 0x8b020062;         (* arm_ADD X2 X3 X2 *)
  w 0x8b010042;         (* arm_ADD X2 X2 X1 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x9240dc43;         (* arm_AND X3 X2 (rvalue (word 72057594037927935)) *)
  w 0xd378fc42;         (* arm_LSR X2 X2 56 *)
  w 0x8b0200c2;         (* arm_ADD X2 X6 X2 *)
  w 0x9240dc24;         (* arm_AND X4 X1 (rvalue (word 72057594037927935)) *)
  w 0xd378fc21;         (* arm_LSR X1 X1 56 *)
  w 0x8b010101;         (* arm_ADD X1 X8 X1 *)
  w 0xa9080404;         (* arm_STP X4 X1 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90a0803;         (* arm_STP X3 X2 X0 (Immediate_Offset (iword (&160))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9581404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9591c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95c340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9582407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95c2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9592c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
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
  w 0xa95a340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95b340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95f3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9582807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95c3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95f4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95e5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa9583007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95c5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&448))) *)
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
  w 0xa95a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95e6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&480))) *)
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
  w 0xa90d300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&208))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90f300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&240))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa90c1007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa90e1406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&224))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9441c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&64))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9461c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91617e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9471c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9501404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9541c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&320))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9511404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9551c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&336))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91917e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9521404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9561c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&352))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9531404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9571c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&368))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91b17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9411c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9422408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9432c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa950340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9513c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9524410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9535013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&304))) *)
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
  w 0xa9502c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&256))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9412c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa951340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&272))) *)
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
  w 0xa9523c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&288))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa943340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9533c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&304))) *)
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
  w 0xa951340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9503c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&256))) *)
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
  w 0xa9534410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9525013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&288))) *)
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
  w 0xa9513c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9414410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9505013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&256))) *)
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
  w 0xa9535013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9435815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9526017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&288))) *)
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
  w 0xa90933ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90b33ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa90813e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90a17e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9462408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9472c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa954340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9553c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9564410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9575013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&368))) *)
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
  w 0xa9542c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&320))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9452c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa955340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&352))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa947340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9573c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&368))) *)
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
  w 0xa955340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9543c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&320))) *)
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
  w 0xa9574410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9565013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&352))) *)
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
  w 0xa9553c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9454410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9545013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&320))) *)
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
  w 0xa9575013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9475815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9566017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&352))) *)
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
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa958340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9593c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9582c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa959340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa95b3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa959340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa9583c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95b4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95a5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9593c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa9585013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&384))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95b5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa95a6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&416))) *)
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
  w 0xa95417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95627e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9572fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa95427e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9582fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9552fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95637eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa9542be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9583fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa95433e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&416))) *)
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
  w 0xa91d33ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&464))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa91f33ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&496))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa91c13e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91e17e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&480))) *)
  w 0xa9481404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa9491c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa94a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa94b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa95c340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9482407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95c2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9492c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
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
  w 0xa94a340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa95e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94b340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa95f3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9482807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95c3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa9494410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&144))) *)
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
  w 0xa94a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa95f4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95e5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&176))) *)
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
  w 0xa9483007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa9494410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa95c5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&448))) *)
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
  w 0xa94a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa94b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa95e6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&480))) *)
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
  w 0xa91533ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&336))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa91733ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&368))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa91413e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91617e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&352))) *)
  w 0xb27fdfe4;         (* arm_MOV X4 (rvalue (word 144115188075855870)) *)
  w 0xb27edbe5;         (* arm_MOV X5 (rvalue (word 144115188075855868)) *)
  w 0xa9541fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95027e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91823ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9141fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95127e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&272))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91923ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9151fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9561fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95227e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&288))) *)
  w 0x8b0500ca;         (* arm_ADD X10 X6 X5 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91a23ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9161fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9571fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95327e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&304))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91b23ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9171fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&368))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94827e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xa91c1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa94d1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xa91d1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa94e1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0xcb0800a5;         (* arm_SUB X5 X5 X8 *)
  w 0x8b0400e6;         (* arm_ADD X6 X7 X4 *)
  w 0xcb0900c6;         (* arm_SUB X6 X6 X9 *)
  w 0xa91e1805;         (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0xcb0700a5;         (* arm_SUB X5 X5 X7 *)
  w 0x8b0400c4;         (* arm_ADD X4 X6 X4 *)
  w 0xcb080084;         (* arm_SUB X4 X4 X8 *)
  w 0xa91f1005;         (* arm_STP X5 X4 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd29fffa4;         (* arm_MOV X4 (rvalue (word 65533)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e05fe4;         (* arm_MOVK X4 (word 767) 48 *)
  w 0xd29fff45;         (* arm_MOV X5 (rvalue (word 65530)) *)
  w 0xf2bfffe5;         (* arm_MOVK X5 (word 65535) 16 *)
  w 0xf2dfffe5;         (* arm_MOVK X5 (word 65535) 32 *)
  w 0xf2e05fe5;         (* arm_MOVK X5 (word 767) 48 *)
  w 0xa95c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&448))) *)
  w 0xa94827e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&192))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0xcb0a00c6;         (* arm_SUB X6 X6 X10 *)
  w 0x9240dcc8;         (* arm_AND X8 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0600e6;         (* arm_ADD X6 X7 X6 *)
  w 0x9240dcc7;         (* arm_AND X7 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&208))) *)
  w 0x8b040129;         (* arm_ADD X9 X9 X4 *)
  w 0xcb0b0129;         (* arm_SUB X9 X9 X11 *)
  w 0xcb0d0129;         (* arm_SUB X9 X9 X13 *)
  w 0x8b060126;         (* arm_ADD X6 X9 X6 *)
  w 0x9240dcc9;         (* arm_AND X9 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0x8b04014a;         (* arm_ADD X10 X10 X4 *)
  w 0xcb0c014a;         (* arm_SUB X10 X10 X12 *)
  w 0xcb0e014a;         (* arm_SUB X10 X10 X14 *)
  w 0x8b060146;         (* arm_ADD X6 X10 X6 *)
  w 0x9240dcca;         (* arm_AND X10 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0xa9192809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xa94a33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0xcb0b00a5;         (* arm_SUB X5 X5 X11 *)
  w 0xcb0d00a5;         (* arm_SUB X5 X5 X13 *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b040149;         (* arm_ADD X9 X10 X4 *)
  w 0xcb0c0129;         (* arm_SUB X9 X9 X12 *)
  w 0xcb0e0129;         (* arm_SUB X9 X9 X14 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dca9;         (* arm_AND X9 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0xa95f2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&496))) *)
  w 0xa94b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b04014a;         (* arm_ADD X10 X10 X4 *)
  w 0xcb0c014a;         (* arm_SUB X10 X10 X12 *)
  w 0xcb0e014a;         (* arm_SUB X10 X10 X14 *)
  w 0x8b050145;         (* arm_ADD X5 X10 X5 *)
  w 0x9240dcaa;         (* arm_AND X10 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xcb0d0084;         (* arm_SUB X4 X4 X13 *)
  w 0xcb0f0084;         (* arm_SUB X4 X4 X15 *)
  w 0x8b050084;         (* arm_ADD X4 X4 X5 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0xa91b140a;         (* arm_STP X10 X5 X0 (Immediate_Offset (iword (&432))) *)
  w 0x8b040105;         (* arm_ADD X5 X8 X4 *)
  w 0xa9181c05;         (* arm_STP X5 X7 X0 (Immediate_Offset (iword (&384))) *)
  w 0x8b0400c4;         (* arm_ADD X4 X6 X4 *)
  w 0xa91a2404;         (* arm_STP X4 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa9581404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9591c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa9582407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9582fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9592c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95b340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa9582807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9583fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa9583007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa95a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&416))) *)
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
  w 0xa901300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&16))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa903300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9001007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9021406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa95417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95627e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9572fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95c340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa95427e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95c2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9552fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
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
  w 0xa95637eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95f3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9542be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95c3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95f4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95e5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa95433e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95c5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&448))) *)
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
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95e6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&480))) *)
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
  w 0xa905300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&80))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa907300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9041007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9061406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa95817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9591fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95437ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9553fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa95827e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9542fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9592fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95537ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa95a37eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9573fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa9582be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95537ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95947f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95747f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95653f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa95833e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9553fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95947f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95453f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&320))) *)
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
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95663f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&352))) *)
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
  w 0xa909300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&144))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90b300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&176))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9081007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90a1406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9441c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&64))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9411404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91517e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9421404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9461c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91617e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9431404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9471c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91717e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9501404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9541c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&320))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91817e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9511404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9551c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&336))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91917e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9521404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9561c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&352))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91a17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9531404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9571c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&368))) *)
  w 0x8b060084;         (* arm_ADD X4 X4 X6 *)
  w 0x8b0700a5;         (* arm_ADD X5 X5 X7 *)
  w 0xa91b17e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9401404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9411c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9422408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9432c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa950340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9513c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9524410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9535013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&304))) *)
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
  w 0xa9502c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&256))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9412c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa951340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&272))) *)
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
  w 0xa9523c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&288))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa943340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9533c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&304))) *)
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
  w 0xa951340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9503c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&256))) *)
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
  w 0xa9534410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9525013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&288))) *)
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
  w 0xa9513c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9414410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9505013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&256))) *)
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
  w 0xa9535013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9435815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9526017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&288))) *)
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
  w 0xa90933ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90b33ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa90813e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90a17e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9441404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9451c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9462408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa9472c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa954340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9553c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9564410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9575013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&368))) *)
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
  w 0xa9542c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&320))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9452c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa955340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&352))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa947340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9573c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&368))) *)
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
  w 0xa955340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9543c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&320))) *)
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
  w 0xa9574410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9565013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&352))) *)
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
  w 0xa9553c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9454410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&80))) *)
  w 0xa9545013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&320))) *)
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
  w 0xa9575013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9475815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&112))) *)
  w 0xa9566017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&352))) *)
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
  w 0xa94c1404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa94d1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa94e2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa94f2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa958340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9593c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa94c2407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9582c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa94d2c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa959340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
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
  w 0xa94e340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa94f340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa95b3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa94c2807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa959340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa9583c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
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
  w 0xa94e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95b4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95a5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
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
  w 0xa94c3007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&192))) *)
  w 0xa9593c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94d4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&208))) *)
  w 0xa9585013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&384))) *)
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
  w 0xa94e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&224))) *)
  w 0xa95b5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa94f5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&240))) *)
  w 0xa95a6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&416))) *)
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
  w 0xa95417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95627e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9572fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa95427e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9582fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9552fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95637eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa9542be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9583fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa95433e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&416))) *)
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
  w 0xa91d33ed;         (* arm_STP X13 X12 SP (Immediate_Offset (iword (&464))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa91f33ea;         (* arm_STP X10 X12 SP (Immediate_Offset (iword (&496))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa91c13e7;         (* arm_STP X7 X4 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91e17e6;         (* arm_STP X6 X5 SP (Immediate_Offset (iword (&480))) *)
  w 0xb27fdfe4;         (* arm_MOV X4 (rvalue (word 144115188075855870)) *)
  w 0xb27edbe5;         (* arm_MOV X5 (rvalue (word 144115188075855868)) *)
  w 0xa9481c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa95027e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91423ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9181fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9491c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&144))) *)
  w 0xa95127e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&272))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91523ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9191fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&400))) *)
  w 0xa94a1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&160))) *)
  w 0xa95227e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&288))) *)
  w 0x8b0500ca;         (* arm_ADD X10 X6 X5 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91623ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91a1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&416))) *)
  w 0xa94b1c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&176))) *)
  w 0xa95327e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&304))) *)
  w 0x8b0400ca;         (* arm_ADD X10 X6 X4 *)
  w 0xcb08014a;         (* arm_SUB X10 X10 X8 *)
  w 0x8b0800c6;         (* arm_ADD X6 X6 X8 *)
  w 0x8b0400e8;         (* arm_ADD X8 X7 X4 *)
  w 0xcb090108;         (* arm_SUB X8 X8 X9 *)
  w 0x8b0900e7;         (* arm_ADD X7 X7 X9 *)
  w 0xa91723ea;         (* arm_STP X10 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa91b1fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94827e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xa91c1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa94d1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xa91d1c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa94e1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0xcb0800a5;         (* arm_SUB X5 X5 X8 *)
  w 0x8b0400e6;         (* arm_ADD X6 X7 X4 *)
  w 0xcb0900c6;         (* arm_SUB X6 X6 X9 *)
  w 0xa91e1805;         (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0xcb0700a5;         (* arm_SUB X5 X5 X7 *)
  w 0x8b0400c4;         (* arm_ADD X4 X6 X4 *)
  w 0xcb080084;         (* arm_SUB X4 X4 X8 *)
  w 0xa91f1005;         (* arm_STP X5 X4 X0 (Immediate_Offset (iword (&496))) *)
  w 0xd29fffa4;         (* arm_MOV X4 (rvalue (word 65533)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2e05fe4;         (* arm_MOVK X4 (word 767) 48 *)
  w 0xd29fff45;         (* arm_MOV X5 (rvalue (word 65530)) *)
  w 0xf2bfffe5;         (* arm_MOVK X5 (word 65535) 16 *)
  w 0xf2dfffe5;         (* arm_MOVK X5 (word 65535) 32 *)
  w 0xf2e05fe5;         (* arm_MOVK X5 (word 767) 48 *)
  w 0xa95c1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&448))) *)
  w 0xa94827e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&192))) *)
  w 0x8b0400c6;         (* arm_ADD X6 X6 X4 *)
  w 0xcb0800c6;         (* arm_SUB X6 X6 X8 *)
  w 0xcb0a00c6;         (* arm_SUB X6 X6 X10 *)
  w 0x9240dcc8;         (* arm_AND X8 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0x8b0400e7;         (* arm_ADD X7 X7 X4 *)
  w 0xcb0900e7;         (* arm_SUB X7 X7 X9 *)
  w 0xcb0b00e7;         (* arm_SUB X7 X7 X11 *)
  w 0x8b0600e6;         (* arm_ADD X6 X7 X6 *)
  w 0x9240dcc7;         (* arm_AND X7 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94d3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&208))) *)
  w 0x8b040129;         (* arm_ADD X9 X9 X4 *)
  w 0xcb0b0129;         (* arm_SUB X9 X9 X11 *)
  w 0xcb0d0129;         (* arm_SUB X9 X9 X13 *)
  w 0x8b060126;         (* arm_ADD X6 X9 X6 *)
  w 0x9240dcc9;         (* arm_AND X9 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0x8b04014a;         (* arm_ADD X10 X10 X4 *)
  w 0xcb0c014a;         (* arm_SUB X10 X10 X12 *)
  w 0xcb0e014a;         (* arm_SUB X10 X10 X14 *)
  w 0x8b060146;         (* arm_ADD X6 X10 X6 *)
  w 0x9240dcca;         (* arm_AND X10 X6 (rvalue (word 72057594037927935)) *)
  w 0xd378fcc6;         (* arm_LSR X6 X6 56 *)
  w 0xa9192809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xa94a33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0xcb0b00a5;         (* arm_SUB X5 X5 X11 *)
  w 0xcb0d00a5;         (* arm_SUB X5 X5 X13 *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b040149;         (* arm_ADD X9 X10 X4 *)
  w 0xcb0c0129;         (* arm_SUB X9 X9 X12 *)
  w 0xcb0e0129;         (* arm_SUB X9 X9 X14 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dca9;         (* arm_AND X9 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0xa95f2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&496))) *)
  w 0xa94b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94f3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&240))) *)
  w 0x8b04014a;         (* arm_ADD X10 X10 X4 *)
  w 0xcb0c014a;         (* arm_SUB X10 X10 X12 *)
  w 0xcb0e014a;         (* arm_SUB X10 X10 X14 *)
  w 0x8b050145;         (* arm_ADD X5 X10 X5 *)
  w 0x9240dcaa;         (* arm_AND X10 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xcb0d0084;         (* arm_SUB X4 X4 X13 *)
  w 0xcb0f0084;         (* arm_SUB X4 X4 X15 *)
  w 0x8b050084;         (* arm_ADD X4 X4 X5 *)
  w 0x9240dc85;         (* arm_AND X5 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0xa91b140a;         (* arm_STP X10 X5 X0 (Immediate_Offset (iword (&432))) *)
  w 0x8b040105;         (* arm_ADD X5 X8 X4 *)
  w 0xa9181c05;         (* arm_STP X5 X7 X0 (Immediate_Offset (iword (&384))) *)
  w 0x8b0400c4;         (* arm_ADD X4 X6 X4 *)
  w 0xa91a2404;         (* arm_STP X4 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa9581404;         (* arm_LDP X4 X5 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9591c06;         (* arm_LDP X6 X7 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95a2408;         (* arm_LDP X8 X9 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95b2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95437ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9553fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa9582407;         (* arm_LDP X7 X9 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9542fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9592c09;         (* arm_LDP X9 X11 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95537ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa95a340b;         (* arm_LDP X11 X13 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95b340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa9573fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa9582807;         (* arm_LDP X7 X10 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa95537ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95747f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95653f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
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
  w 0xa9583007;         (* arm_LDP X7 X12 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9553fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9594410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa95453f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&320))) *)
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
  w 0xa95a4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa95753f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b5815;         (* arm_LDP X21 X22 X0 (Immediate_Offset (iword (&432))) *)
  w 0xa95663f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&352))) *)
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
  w 0xa901300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&16))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa903300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9001007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9021406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa95817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9591fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95e4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa95827e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95c2c0a;         (* arm_LDP X10 X11 X0 (Immediate_Offset (iword (&448))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9592fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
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
  w 0xa95a37eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95e3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&480))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95b37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95f3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&496))) *)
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
  w 0xa9582be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95d340c;         (* arm_LDP X12 X13 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95c3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&448))) *)
  w 0xa95947f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95f4410;         (* arm_LDP X16 X17 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95e5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&480))) *)
  w 0xa95b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa95833e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95d3c0e;         (* arm_LDP X14 X15 X0 (Immediate_Offset (iword (&464))) *)
  w 0xa95947f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95c5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&448))) *)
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
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95f5013;         (* arm_LDP X19 X20 X0 (Immediate_Offset (iword (&496))) *)
  w 0xa95b5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95e6017;         (* arm_LDP X23 X24 X0 (Immediate_Offset (iword (&480))) *)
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
  w 0xa905300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&80))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa907300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&112))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9041007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&64))) *)
  w 0xa9061406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&96))) *)
  w 0xa95417e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95627e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9572fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95837ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95a47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa95427e7;         (* arm_LDP X7 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9582fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b0b7cec;         (* arm_MUL X12 X7 X11 *)
  w 0x9bcb7ce7;         (* arm_UMULH X7 X7 X11 *)
  w 0x9b0a7d2b;         (* arm_MUL X11 X9 X10 *)
  w 0x9bca7d29;         (* arm_UMULH X9 X9 X10 *)
  w 0xab0b018a;         (* arm_ADDS X10 X12 X11 *)
  w 0x9a0900e7;         (* arm_ADC X7 X7 X9 *)
  w 0xa9552fe9;         (* arm_LDP X9 X11 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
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
  w 0xa95637eb;         (* arm_LDP X11 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95a3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b0f7d70;         (* arm_MUL X16 X11 X15 *)
  w 0x9bcf7d6b;         (* arm_UMULH X11 X11 X15 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x9a0b0129;         (* arm_ADC X9 X9 X11 *)
  w 0x9b0e7dab;         (* arm_MUL X11 X13 X14 *)
  w 0x9bce7dad;         (* arm_UMULH X13 X13 X14 *)
  w 0xab0b018b;         (* arm_ADDS X11 X12 X11 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xa95737ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&432))) *)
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
  w 0xa9542be7;         (* arm_LDP X7 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95937ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9583fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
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
  w 0xa9563fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95a53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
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
  w 0xa95433e7;         (* arm_LDP X7 X12 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9593fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&400))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95853f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&384))) *)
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
  w 0xa95647f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95b53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9575bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95a63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&416))) *)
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
  w 0xa909300d;         (* arm_STP X13 X12 X0 (Immediate_Offset (iword (&144))) *)
  w 0xab0401e4;         (* arm_ADDS X4 X15 X4 *)
  w 0x9a1f01c7;         (* arm_ADC X7 X14 XZR *)
  w 0x9240dc8c;         (* arm_AND X12 X4 (rvalue (word 72057594037927935)) *)
  w 0x93c4e0e4;         (* arm_EXTR X4 X7 X4 56 *)
  w 0xa90b300a;         (* arm_STP X10 X12 X0 (Immediate_Offset (iword (&176))) *)
  w 0x8b0500c5;         (* arm_ADD X5 X6 X5 *)
  w 0x8b0400a5;         (* arm_ADD X5 X5 X4 *)
  w 0x8b040104;         (* arm_ADD X4 X8 X4 *)
  w 0x9240dca6;         (* arm_AND X6 X5 (rvalue (word 72057594037927935)) *)
  w 0xd378fca5;         (* arm_LSR X5 X5 56 *)
  w 0x8b050125;         (* arm_ADD X5 X9 X5 *)
  w 0x9240dc87;         (* arm_AND X7 X4 (rvalue (word 72057594037927935)) *)
  w 0xd378fc84;         (* arm_LSR X4 X4 56 *)
  w 0x8b040164;         (* arm_ADD X4 X11 X4 *)
  w 0xa9081007;         (* arm_STP X7 X4 X0 (Immediate_Offset (iword (&128))) *)
  w 0xa90a1406;         (* arm_STP X6 X5 X0 (Immediate_Offset (iword (&160))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xb27fdfe4;         (* arm_MOV X4 (rvalue (word 144115188075855870)) *)
  w 0xb27edbe5;         (* arm_MOV X5 (rvalue (word 144115188075855868)) *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0xa9401822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9101802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9411822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9111802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9421822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&32))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9121802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9431822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&48))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9131802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9441822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9141802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9451822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9151802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9461822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9161802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9471822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa9171802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9481822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&128))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9181802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9491822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&144))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9191802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94a1822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&160))) *)
  w 0xcb0200a5;         (* arm_SUB X5 X5 X2 *)
  w 0x9a8210a2;         (* arm_CSEL X2 X5 X2 Condition_NE *)
  w 0xcb060085;         (* arm_SUB X5 X4 X6 *)
  w 0x9a8610a5;         (* arm_CSEL X5 X5 X6 Condition_NE *)
  w 0xa91a1402;         (* arm_STP X2 X5 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94b1422;         (* arm_LDP X2 X5 X1 (Immediate_Offset (iword (&176))) *)
  w 0xcb020086;         (* arm_SUB X6 X4 X2 *)
  w 0x9a8210c2;         (* arm_CSEL X2 X6 X2 Condition_NE *)
  w 0xcb050084;         (* arm_SUB X4 X4 X5 *)
  w 0x9a851084;         (* arm_CSEL X4 X4 X5 Condition_NE *)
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
  w 0xb27fdfe4;         (* arm_MOV X4 (rvalue (word 144115188075855870)) *)
  w 0xb27edbe5;         (* arm_MOV X5 (rvalue (word 144115188075855868)) *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0xa9401822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9101802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&256))) *)
  w 0xa9411822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9111802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&272))) *)
  w 0xa9421822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&32))) *)
  w 0xcb0200a7;         (* arm_SUB X7 X5 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9121802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&288))) *)
  w 0xa9431822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&48))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9131802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&304))) *)
  w 0xa9441822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&64))) *)
  w 0xa9141802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&320))) *)
  w 0xa9451822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&80))) *)
  w 0xa9151802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&336))) *)
  w 0xa9461822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&96))) *)
  w 0xa9161802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&352))) *)
  w 0xa9471822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&112))) *)
  w 0xa9171802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&368))) *)
  w 0xa9481822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&128))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9181802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&384))) *)
  w 0xa9491822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&144))) *)
  w 0xcb020087;         (* arm_SUB X7 X4 X2 *)
  w 0x9a8210e2;         (* arm_CSEL X2 X7 X2 Condition_NE *)
  w 0xcb060087;         (* arm_SUB X7 X4 X6 *)
  w 0x9a8610e6;         (* arm_CSEL X6 X7 X6 Condition_NE *)
  w 0xa9191802;         (* arm_STP X2 X6 X0 (Immediate_Offset (iword (&400))) *)
  w 0xa94a1822;         (* arm_LDP X2 X6 X1 (Immediate_Offset (iword (&160))) *)
  w 0xcb0200a5;         (* arm_SUB X5 X5 X2 *)
  w 0x9a8210a2;         (* arm_CSEL X2 X5 X2 Condition_NE *)
  w 0xcb060085;         (* arm_SUB X5 X4 X6 *)
  w 0x9a8610a5;         (* arm_CSEL X5 X5 X6 Condition_NE *)
  w 0xa91a1402;         (* arm_STP X2 X5 X0 (Immediate_Offset (iword (&416))) *)
  w 0xa94b0821;         (* arm_LDP X1 X2 X1 (Immediate_Offset (iword (&176))) *)
  w 0xcb010085;         (* arm_SUB X5 X4 X1 *)
  w 0x9a8110a1;         (* arm_CSEL X1 X5 X1 Condition_NE *)
  w 0xcb020084;         (* arm_SUB X4 X4 X2 *)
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

let edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data =
  last edwards448_scalarmuldouble_VARIABLE_TIME_alt_const_data_list;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC =
  ARM_MK_EXEC_RULE edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc;;

let d448_x = EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_EXEC;;

(* ------------------------------------------------------------------------- *)
(* Layout. After the prologue (saving X19..X30 in 96 bytes, then reserving   *)
(* 4032 bytes) SP = stackpointer + 304 in the statements below, where the    *)
(* frame, relative to stackpointer, has                                      *)
(*                                                                           *)
(*   304   scratch of the field operations (128 bytes)                       *)
(*   432   temporaries (d at 432, the new K = d * T of a table entry at 496) *)
(*   816   (= X0) the accumulator X, Y, Z, T at X0, ..., X0 + 192 and        *)
(*         the selected entry SX, SY, SK, SZ at X0 + 256, ..., X0 + 448,     *)
(*         with the factors E, H of the next T at X0 + 384 and X0 + 448      *)
(*         (8 words each, radix 2^56)                                        *)
(*   1328  the table of P, 3 P, ..., 15 P, entries X, Y, K = d * T, Z of 256 *)
(*         bytes (first the 8-word copies of n and m for the recoding)       *)
(*   3376  the 449 digits of the width-5 wNAF of n (bytes)                   *)
(*   3840  the 449 digits of the width-8 wNAF of m                           *)
(*   4304  the result pointer, 4312 the point pointer, 4320 the table        *)
(*         address, 4328 the digit index                                     *)
(*                                                                           *)
(* with the 304 bytes below SP used by the inverse. The main code (0x0 ..    *)
(* 0x4038: the recoding 0x1c .. 0x9c, the table of P 0x9c .. 0x3344, the     *)
(* main loop 0x3344 .. 0x3428, the conversion to affine 0x3428 .. 0x4018)    *)
(* is followed by the local subroutines recode (0x4038), dbl (0x40a4),       *)
(* tmul (0x5ebc, T := E * H), add (0x633c), madd (0x89fc), selp (0xac40,     *)
(* the selection of a P-table entry), selb (0xad50, of a B-table entry) and  *)
(* a copy of bignum_inv_p448 (0xae40).                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pieces of the code proved separately, as byte lists taken from        *)
(* the object file (ARM_SUBROUTINE_SIM_TAC checks that they are the          *)
(* bytes of the code at the offsets where they are used): the loads          *)
(* of the input point, the multiplications by d and the copies of            *)
(* the entries of the table of P, the conversion of Z to 7 words,            *)
(* the final multiplications and the local subroutines.                      *)
(* ------------------------------------------------------------------------- *)

let d448_text,_,_ =
  load_elf_arm
    (load_file "arm/curve448/edwards448_scalarmuldouble_VARIABLE_TIME_alt.o");;

let d448_piece p off len =
  define_word_list
    ("edwards448_scalarmuldouble_VARIABLE_TIME_alt_" ^ p ^ "_mc")
    (term_of_bytes (Bytes.sub d448_text off len));;

let d448_loadpt_mc = d448_piece "loadpt" 0x9c 376;;
let d448_tdmul_mc = d448_piece "tdmul" 0x218 1208;;
let d448_tozinv_mc = d448_piece "tozinv" 0x3428 176;;
let d448_final_mc = d448_piece "final" 0x34e8 2864;;
let d448_recode_mc = d448_piece "recode" 0x4038 108;;
let d448_dbl_mc = d448_piece "dbl" 0x40a4 7704;;
let d448_tmul_mc = d448_piece "tmul" 0x5ebc 1152;;
let d448_add_mc = d448_piece "add" 0x633c 9920;;
let d448_madd_mc = d448_piece "madd" 0x89fc 8772;;
let d448_selp_mc = d448_piece "selp" 0xac40 272;;
let d448_selb_mc = d448_piece "selb" 0xad50 240;;

let d448_copy_mcs =
  map (fun (i,off) ->
         d448_piece ("copy" ^ string_of_int i) (off + 1208) 132)
    [0,0x218; 1,0xe28; 2,0x1378; 3,0x18c8; 4,0x1e18; 5,0x2368; 6,0x28b8;
     7,0x2e08];;

let D448_LOADPT_EXEC = ARM_MK_EXEC_RULE d448_loadpt_mc;;
let D448_TDMUL_EXEC = ARM_MK_EXEC_RULE d448_tdmul_mc;;
let D448_TOZINV_EXEC = ARM_MK_EXEC_RULE d448_tozinv_mc;;
let D448_FINAL_EXEC = ARM_MK_EXEC_RULE d448_final_mc;;
let D448_RECODE_EXEC = ARM_MK_EXEC_RULE d448_recode_mc;;
let D448_DBL_EXEC = ARM_MK_EXEC_RULE d448_dbl_mc;;
let D448_TMUL_EXEC = ARM_MK_EXEC_RULE d448_tmul_mc;;
let D448_ADD_EXEC = ARM_MK_EXEC_RULE d448_add_mc;;
let D448_MADD_EXEC = ARM_MK_EXEC_RULE d448_madd_mc;;
let D448_SELP_EXEC = ARM_MK_EXEC_RULE d448_selp_mc;;
let D448_SELB_EXEC = ARM_MK_EXEC_RULE d448_selb_mc;;
let D448_COPY_EXECS = map ARM_MK_EXEC_RULE d448_copy_mcs;;

(* ------------------------------------------------------------------------- *)
(* The proof hints emitted by the code generator for the field               *)
(* arithmetic of the subroutines dbl, tmul, add and madd, the                *)
(* multiplications by d and the final multiplications.                       *)
(* ------------------------------------------------------------------------- *)

let d448_dbl_hints = [
  ("LEND", 20, [], [1; 320], "T3");
  ("MBEG", 21, [], [1; 0; 0; 0; 0; 1; 128], "T0=X^2");
  ("MCOL", 86, ["X5"; "X2"], [0], "");
  ("MCOL", 88, ["X4"; "X1"], [4], "");
  ("MCOL", 128, ["X8"; "X2"], [1], "");
  ("MCOL", 132, ["X6"; "X1"], [5], "");
  ("MCOL", 181, ["X10"; "X2"], [2], "");
  ("MCOL", 185, ["X7"; "X1"], [6], "");
  ("MCOL", 217, ["X11"; "X2"], [3], "");
  ("MCOL", 222, ["X9"; "X1"], [7], "");
  ("MFIN", 232, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 234, [], [1; 128], "T0");
  ("MBEG", 235, [], [1; 0; 64; 0; 64; 1; 192], "T1=Y^2");
  ("MCOL", 300, ["X5"; "X2"], [0], "");
  ("MCOL", 302, ["X4"; "X1"], [4], "");
  ("MCOL", 342, ["X8"; "X2"], [1], "");
  ("MCOL", 346, ["X6"; "X1"], [5], "");
  ("MCOL", 395, ["X10"; "X2"], [2], "");
  ("MCOL", 399, ["X7"; "X1"], [6], "");
  ("MCOL", 431, ["X11"; "X2"], [3], "");
  ("MCOL", 436, ["X9"; "X1"], [7], "");
  ("MFIN", 446, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 448, [], [1; 192], "T1");
  ("MBEG", 449, [], [1; 0; 128; 0; 128; 1; 256], "T2=Z^2");
  ("MCOL", 514, ["X5"; "X2"], [0], "");
  ("MCOL", 516, ["X4"; "X1"], [4], "");
  ("MCOL", 556, ["X8"; "X2"], [1], "");
  ("MCOL", 560, ["X6"; "X1"], [5], "");
  ("MCOL", 609, ["X10"; "X2"], [2], "");
  ("MCOL", 613, ["X7"; "X1"], [6], "");
  ("MCOL", 645, ["X11"; "X2"], [3], "");
  ("MCOL", 650, ["X9"; "X1"], [7], "");
  ("MFIN", 660, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 662, [], [1; 256], "T2");
  ("MBEG", 663, [], [1; 1; 320; 1; 320; 1; 384], "T4=T3^2");
  ("MCOL", 728, ["X5"; "X2"], [0], "");
  ("MCOL", 730, ["X4"; "X1"], [4], "");
  ("MCOL", 770, ["X8"; "X2"], [1], "");
  ("MCOL", 774, ["X6"; "X1"], [5], "");
  ("MCOL", 823, ["X10"; "X2"], [2], "");
  ("MCOL", 827, ["X7"; "X1"], [6], "");
  ("MCOL", 859, ["X11"; "X2"], [3], "");
  ("MCOL", 864, ["X9"; "X1"], [7], "");
  ("MFIN", 874, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 876, [], [1; 384], "T4");
  ("LEND", 918, [], [1; 320], "T3");
  ("LEND", 918, [], [0; 448], "H");
  ("LC", 934, ["X5"; "X3"], [], "");
  ("LC", 940, ["X4"; "X3"], [], "");
  ("LC", 949, ["X6"; "X3"], [], "");
  ("LC", 955, ["X7"; "X3"], [], "");
  ("LC", 965, ["X6"; "X3"], [], "");
  ("LC", 971, ["X7"; "X3"], [], "");
  ("LC", 980, ["X8"; "X3"], [], "");
  ("LC", 986, ["X9"; "X3"], [], "");
  ("LEND", 991, [], [0; 384], "E");
  ("LC", 1000, ["X5"; "X3"], [], "");
  ("LC", 1007, ["X4"; "X3"], [], "");
  ("LC", 1017, ["X6"; "X3"], [], "");
  ("LC", 1024, ["X7"; "X3"], [], "");
  ("LC", 1035, ["X3"; "X2"], [], "");
  ("LC", 1042, ["X6"; "X2"], [], "");
  ("LC", 1052, ["X7"; "X2"], [], "");
  ("LC", 1059, ["X2"; "X1"], [], "");
  ("LEND", 1064, [], [1; 384], "F");
  ("MBEG", 1065, [], [0; 0; 384; 1; 384; 0; 0], "X=E*T4");
  ("MCOL", 1134, ["X5"; "X2"], [0], "");
  ("MCOL", 1136, ["X3"; "X1"], [4], "");
  ("MCOL", 1200, ["X8"; "X2"], [1], "");
  ("MCOL", 1204, ["X6"; "X1"], [5], "");
  ("MCOL", 1268, ["X10"; "X2"], [2], "");
  ("MCOL", 1272, ["X7"; "X1"], [6], "");
  ("MCOL", 1334, ["X9"; "X2"], [3], "");
  ("MCOL", 1339, ["X9"; "X1"], [7], "");
  ("MFIN", 1349, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1351, [], [0; 0], "X");
  ("MBEG", 1352, [], [0; 1; 320; 0; 448; 0; 64], "Y=T3*H");
  ("MCOL", 1421, ["X5"; "X2"], [0], "");
  ("MCOL", 1423, ["X3"; "X1"], [4], "");
  ("MCOL", 1487, ["X8"; "X2"], [1], "");
  ("MCOL", 1491, ["X6"; "X1"], [5], "");
  ("MCOL", 1555, ["X10"; "X2"], [2], "");
  ("MCOL", 1559, ["X7"; "X1"], [6], "");
  ("MCOL", 1621, ["X9"; "X2"], [3], "");
  ("MCOL", 1626, ["X9"; "X1"], [7], "");
  ("MFIN", 1636, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1638, [], [0; 64], "Y");
  ("MBEG", 1639, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("MCOL", 1708, ["X5"; "X2"], [0], "");
  ("MCOL", 1710, ["X3"; "X1"], [4], "");
  ("MCOL", 1774, ["X8"; "X2"], [1], "");
  ("MCOL", 1778, ["X6"; "X1"], [5], "");
  ("MCOL", 1842, ["X10"; "X2"], [2], "");
  ("MCOL", 1846, ["X7"; "X1"], [6], "");
  ("MCOL", 1908, ["X9"; "X2"], [3], "");
  ("MCOL", 1913, ["X9"; "X1"], [7], "");
  ("MFIN", 1923, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1925, [], [0; 128], "Z")
];;

let d448_tmul_hints = [
  ("MBEG", 1, [], [0; 0; 384; 0; 448; 0; 192], "T=E*H");
  ("MCOL", 70, ["X8"; "X5"], [0], "");
  ("MCOL", 72, ["X6"; "X4"], [4], "");
  ("MCOL", 136, ["X11"; "X5"], [1], "");
  ("MCOL", 140, ["X9"; "X4"], [5], "");
  ("MCOL", 204, ["X13"; "X5"], [2], "");
  ("MCOL", 208, ["X10"; "X4"], [6], "");
  ("MCOL", 270, ["X12"; "X5"], [3], "");
  ("MCOL", 275, ["X12"; "X4"], [7], "");
  ("MFIN", 285, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 287, [], [0; 192], "T")
];;

let d448_add_hints = [
  ("LEND", 20, [], [1; 320], "T3");
  ("LEND", 40, [], [1; 384], "T4");
  ("MBEG", 41, [], [0; 0; 0; 0; 256; 1; 128], "T0=X*SX");
  ("MCOL", 110, ["X8"; "X5"], [0], "");
  ("MCOL", 112, ["X6"; "X4"], [4], "");
  ("MCOL", 176, ["X11"; "X5"], [1], "");
  ("MCOL", 180, ["X9"; "X4"], [5], "");
  ("MCOL", 244, ["X13"; "X5"], [2], "");
  ("MCOL", 248, ["X10"; "X4"], [6], "");
  ("MCOL", 310, ["X12"; "X5"], [3], "");
  ("MCOL", 315, ["X12"; "X4"], [7], "");
  ("MFIN", 325, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 327, [], [1; 128], "T0");
  ("MBEG", 328, [], [0; 0; 64; 0; 320; 1; 192], "T1=Y*SY");
  ("MCOL", 397, ["X8"; "X5"], [0], "");
  ("MCOL", 399, ["X6"; "X4"], [4], "");
  ("MCOL", 463, ["X11"; "X5"], [1], "");
  ("MCOL", 467, ["X9"; "X4"], [5], "");
  ("MCOL", 531, ["X13"; "X5"], [2], "");
  ("MCOL", 535, ["X10"; "X4"], [6], "");
  ("MCOL", 597, ["X12"; "X5"], [3], "");
  ("MCOL", 602, ["X12"; "X4"], [7], "");
  ("MFIN", 612, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 614, [], [1; 192], "T1");
  ("MBEG", 615, [], [0; 0; 192; 0; 384; 1; 256], "T2=T*SK");
  ("MCOL", 684, ["X8"; "X5"], [0], "");
  ("MCOL", 686, ["X6"; "X4"], [4], "");
  ("MCOL", 750, ["X11"; "X5"], [1], "");
  ("MCOL", 754, ["X9"; "X4"], [5], "");
  ("MCOL", 818, ["X13"; "X5"], [2], "");
  ("MCOL", 822, ["X10"; "X4"], [6], "");
  ("MCOL", 884, ["X12"; "X5"], [3], "");
  ("MCOL", 889, ["X12"; "X4"], [7], "");
  ("MFIN", 899, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 901, [], [1; 256], "T2");
  ("MBEG", 902, [], [0; 1; 320; 1; 384; 1; 448], "T5=T3*T4");
  ("MCOL", 971, ["X8"; "X5"], [0], "");
  ("MCOL", 973, ["X6"; "X4"], [4], "");
  ("MCOL", 1037, ["X11"; "X5"], [1], "");
  ("MCOL", 1041, ["X9"; "X4"], [5], "");
  ("MCOL", 1105, ["X13"; "X5"], [2], "");
  ("MCOL", 1109, ["X10"; "X4"], [6], "");
  ("MCOL", 1171, ["X12"; "X5"], [3], "");
  ("MCOL", 1176, ["X12"; "X4"], [7], "");
  ("MFIN", 1186, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1188, [], [1; 448], "T5");
  ("MBEG", 1189, [], [0; 0; 128; 0; 448; 1; 320], "T3=Z*SZ");
  ("MCOL", 1258, ["X8"; "X5"], [0], "");
  ("MCOL", 1260, ["X6"; "X4"], [4], "");
  ("MCOL", 1324, ["X11"; "X5"], [1], "");
  ("MCOL", 1328, ["X9"; "X4"], [5], "");
  ("MCOL", 1392, ["X13"; "X5"], [2], "");
  ("MCOL", 1396, ["X10"; "X4"], [6], "");
  ("MCOL", 1458, ["X12"; "X5"], [3], "");
  ("MCOL", 1463, ["X12"; "X4"], [7], "");
  ("MFIN", 1473, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1475, [], [1; 320], "T3");
  ("LEND", 1517, [], [1; 384], "T4");
  ("LEND", 1517, [], [1; 320], "T3");
  ("LEND", 1545, [], [0; 448], "H");
  ("LC", 1561, ["X8"; "X6"], [], "");
  ("LC", 1567, ["X7"; "X6"], [], "");
  ("LC", 1576, ["X9"; "X6"], [], "");
  ("LC", 1582, ["X10"; "X6"], [], "");
  ("LC", 1592, ["X6"; "X5"], [], "");
  ("LC", 1598, ["X9"; "X5"], [], "");
  ("LC", 1607, ["X10"; "X5"], [], "");
  ("LC", 1613, ["X5"; "X4"], [], "");
  ("LEND", 1618, [], [0; 384], "E");
  ("MBEG", 1619, [], [0; 0; 384; 1; 384; 0; 0], "X=E*T4");
  ("MCOL", 1688, ["X8"; "X5"], [0], "");
  ("MCOL", 1690, ["X6"; "X4"], [4], "");
  ("MCOL", 1754, ["X11"; "X5"], [1], "");
  ("MCOL", 1758, ["X9"; "X4"], [5], "");
  ("MCOL", 1822, ["X13"; "X5"], [2], "");
  ("MCOL", 1826, ["X10"; "X4"], [6], "");
  ("MCOL", 1888, ["X12"; "X5"], [3], "");
  ("MCOL", 1893, ["X12"; "X4"], [7], "");
  ("MFIN", 1903, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1905, [], [0; 0], "X");
  ("MBEG", 1906, [], [0; 1; 320; 0; 448; 0; 64], "Y=T3*H");
  ("MCOL", 1975, ["X8"; "X5"], [0], "");
  ("MCOL", 1977, ["X6"; "X4"], [4], "");
  ("MCOL", 2041, ["X11"; "X5"], [1], "");
  ("MCOL", 2045, ["X9"; "X4"], [5], "");
  ("MCOL", 2109, ["X13"; "X5"], [2], "");
  ("MCOL", 2113, ["X10"; "X4"], [6], "");
  ("MCOL", 2175, ["X12"; "X5"], [3], "");
  ("MCOL", 2180, ["X12"; "X4"], [7], "");
  ("MFIN", 2190, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 2192, [], [0; 64], "Y");
  ("MBEG", 2193, [], [0; 1; 384; 1; 320; 0; 128], "Z=T4*T3");
  ("MCOL", 2262, ["X8"; "X5"], [0], "");
  ("MCOL", 2264, ["X6"; "X4"], [4], "");
  ("MCOL", 2328, ["X11"; "X5"], [1], "");
  ("MCOL", 2332, ["X9"; "X4"], [5], "");
  ("MCOL", 2396, ["X13"; "X5"], [2], "");
  ("MCOL", 2400, ["X10"; "X4"], [6], "");
  ("MCOL", 2462, ["X12"; "X5"], [3], "");
  ("MCOL", 2467, ["X12"; "X4"], [7], "");
  ("MFIN", 2477, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 2479, [], [0; 128], "Z")
];;

let d448_madd_hints = [
  ("LEND", 20, [], [1; 320], "T3");
  ("LEND", 40, [], [1; 384], "T4");
  ("MBEG", 41, [], [0; 0; 0; 0; 256; 1; 128], "T0=X*SX");
  ("MCOL", 110, ["X8"; "X5"], [0], "");
  ("MCOL", 112, ["X6"; "X4"], [4], "");
  ("MCOL", 176, ["X11"; "X5"], [1], "");
  ("MCOL", 180, ["X9"; "X4"], [5], "");
  ("MCOL", 244, ["X13"; "X5"], [2], "");
  ("MCOL", 248, ["X10"; "X4"], [6], "");
  ("MCOL", 310, ["X12"; "X5"], [3], "");
  ("MCOL", 315, ["X12"; "X4"], [7], "");
  ("MFIN", 325, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 327, [], [1; 128], "T0");
  ("MBEG", 328, [], [0; 0; 64; 0; 320; 1; 192], "T1=Y*SY");
  ("MCOL", 397, ["X8"; "X5"], [0], "");
  ("MCOL", 399, ["X6"; "X4"], [4], "");
  ("MCOL", 463, ["X11"; "X5"], [1], "");
  ("MCOL", 467, ["X9"; "X4"], [5], "");
  ("MCOL", 531, ["X13"; "X5"], [2], "");
  ("MCOL", 535, ["X10"; "X4"], [6], "");
  ("MCOL", 597, ["X12"; "X5"], [3], "");
  ("MCOL", 602, ["X12"; "X4"], [7], "");
  ("MFIN", 612, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 614, [], [1; 192], "T1");
  ("MBEG", 615, [], [0; 0; 192; 0; 384; 1; 256], "T2=T*SK");
  ("MCOL", 684, ["X8"; "X5"], [0], "");
  ("MCOL", 686, ["X6"; "X4"], [4], "");
  ("MCOL", 750, ["X11"; "X5"], [1], "");
  ("MCOL", 754, ["X9"; "X4"], [5], "");
  ("MCOL", 818, ["X13"; "X5"], [2], "");
  ("MCOL", 822, ["X10"; "X4"], [6], "");
  ("MCOL", 884, ["X12"; "X5"], [3], "");
  ("MCOL", 889, ["X12"; "X4"], [7], "");
  ("MFIN", 899, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 901, [], [1; 256], "T2");
  ("MBEG", 902, [], [0; 1; 320; 1; 384; 1; 448], "T5=T3*T4");
  ("MCOL", 971, ["X8"; "X5"], [0], "");
  ("MCOL", 973, ["X6"; "X4"], [4], "");
  ("MCOL", 1037, ["X11"; "X5"], [1], "");
  ("MCOL", 1041, ["X9"; "X4"], [5], "");
  ("MCOL", 1105, ["X13"; "X5"], [2], "");
  ("MCOL", 1109, ["X10"; "X4"], [6], "");
  ("MCOL", 1171, ["X12"; "X5"], [3], "");
  ("MCOL", 1176, ["X12"; "X4"], [7], "");
  ("MFIN", 1186, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1188, [], [1; 448], "T5");
  ("LEND", 1230, [], [1; 320], "T3");
  ("LEND", 1230, [], [1; 384], "T4");
  ("LEND", 1258, [], [0; 448], "H");
  ("LC", 1274, ["X8"; "X6"], [], "");
  ("LC", 1280, ["X7"; "X6"], [], "");
  ("LC", 1289, ["X9"; "X6"], [], "");
  ("LC", 1295, ["X10"; "X6"], [], "");
  ("LC", 1305, ["X6"; "X5"], [], "");
  ("LC", 1311, ["X9"; "X5"], [], "");
  ("LC", 1320, ["X10"; "X5"], [], "");
  ("LC", 1326, ["X5"; "X4"], [], "");
  ("LEND", 1331, [], [0; 384], "E");
  ("MBEG", 1332, [], [0; 0; 384; 1; 320; 0; 0], "X=E*T3");
  ("MCOL", 1401, ["X8"; "X5"], [0], "");
  ("MCOL", 1403, ["X6"; "X4"], [4], "");
  ("MCOL", 1467, ["X11"; "X5"], [1], "");
  ("MCOL", 1471, ["X9"; "X4"], [5], "");
  ("MCOL", 1535, ["X13"; "X5"], [2], "");
  ("MCOL", 1539, ["X10"; "X4"], [6], "");
  ("MCOL", 1601, ["X12"; "X5"], [3], "");
  ("MCOL", 1606, ["X12"; "X4"], [7], "");
  ("MFIN", 1616, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1618, [], [0; 0], "X");
  ("MBEG", 1619, [], [0; 1; 384; 0; 448; 0; 64], "Y=T4*H");
  ("MCOL", 1688, ["X8"; "X5"], [0], "");
  ("MCOL", 1690, ["X6"; "X4"], [4], "");
  ("MCOL", 1754, ["X11"; "X5"], [1], "");
  ("MCOL", 1758, ["X9"; "X4"], [5], "");
  ("MCOL", 1822, ["X13"; "X5"], [2], "");
  ("MCOL", 1826, ["X10"; "X4"], [6], "");
  ("MCOL", 1888, ["X12"; "X5"], [3], "");
  ("MCOL", 1893, ["X12"; "X4"], [7], "");
  ("MFIN", 1903, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 1905, [], [0; 64], "Y");
  ("MBEG", 1906, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("MCOL", 1975, ["X8"; "X5"], [0], "");
  ("MCOL", 1977, ["X6"; "X4"], [4], "");
  ("MCOL", 2041, ["X11"; "X5"], [1], "");
  ("MCOL", 2045, ["X9"; "X4"], [5], "");
  ("MCOL", 2109, ["X13"; "X5"], [2], "");
  ("MCOL", 2113, ["X10"; "X4"], [6], "");
  ("MCOL", 2175, ["X12"; "X5"], [3], "");
  ("MCOL", 2180, ["X12"; "X4"], [7], "");
  ("MFIN", 2190, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 2192, [], [0; 128], "Z")
];;

let d448_tdmul_hints = [
  ("MBEG", 16, [], [0; 0; 192; 1; 128; 1; 192], "T1=T*T0");
  ("MCOL", 85, ["X8"; "X5"], [0], "");
  ("MCOL", 87, ["X6"; "X4"], [4], "");
  ("MCOL", 151, ["X11"; "X5"], [1], "");
  ("MCOL", 155, ["X9"; "X4"], [5], "");
  ("MCOL", 219, ["X13"; "X5"], [2], "");
  ("MCOL", 223, ["X10"; "X4"], [6], "");
  ("MCOL", 285, ["X12"; "X5"], [3], "");
  ("MCOL", 290, ["X12"; "X4"], [7], "");
  ("MFIN", 300, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 302, [], [1; 192], "T1")
];;

let d448_final_hints = [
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
(* Point representations and point steps of the edwards448 double scalar     *)
(* multiplication, in congruence form (radix-2^56 values modulo p_448), on   *)
(* top of the comb's c448_exprojective, c448_niels and c448_selrep           *)
(* (arm/proofs/utils/edwards448_scalarmulbase_common.ml).                    *)
(*                                                                           *)
(* Since the input point need not be on the curve, the representations of    *)
(* the multiples of the input point have a guard ok: the limb bounds hold    *)
(* unconditionally (the code relies on them), the projective facts only if   *)
(* ok (which will be that the input point is in the group).                  *)
(* ------------------------------------------------------------------------- *)

(* The accumulator after a doubling or an addition: projective X, Y, Z,     *)
(* with the extended coordinate as the product T = E * H of two factors.    *)

let d448_accrep = define
 `d448_accrep ok P (x,y,z,e,h) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 72058693549555711 z /\ r56_bounded 72057594037927939 e /\
    r56_bounded 216172782113783830 h /\
    (ok ==> c448_exprojective P
             (r56_value x,r56_value y,r56_value z,
              r56_value e * r56_value h))`;;

(* The accumulator with T = E * H computed. *)

let d448_taccrep = define
 `d448_taccrep ok P (x,y,z,t) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 72058693549555711 z /\ r56_bounded 72058693549555711 t /\
    (ok ==> c448_exprojective P
             (r56_value x,r56_value y,r56_value z,r56_value t))`;;

(* An entry (X, Y, K, Z) of the table of odd multiples of P, K = d * T. *)

let d448_pentry = define
 `d448_pentry ok P (x,y,k,z) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 72058693549555711 k /\ r56_bounded 72058693549555711 z /\
    (ok ==> ?w. c448_exprojective P (r56_value x,r56_value y,r56_value z,w) /\
                (&(r56_value k):int == &d_448 * &w) (mod &p_448))`;;

(* The selected (possibly negated) P-table entry. *)

let d448_pselrep = define
 `d448_pselrep ok P (x,y,k,z) <=>
    r56_bounded 144115188075855870 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 144115188075855870 k /\ r56_bounded 72058693549555711 z /\
    (ok ==> ?w. c448_exprojective P (r56_value x,r56_value y,r56_value z,w) /\
                (&(r56_value k):int == &d_448 * &w) (mod &p_448))`;;

(* The accumulator at the loop head, projective only. *)

let d448_projrep = define
 `d448_projrep ok P (x,y,z) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 72058693549555711 z /\
    (ok ==> ?w. c448_exprojective P (r56_value x,r56_value y,r56_value z,w))`;;

(* The postconditions of the point operations as relations between inputs    *)
(* and outputs (the outputs as five numbers x3, y3, z3, e3, h3).             *)

let d448_dblpost = define
 `d448_dblpost (x,y,z) (x3,y3,z3,e3,h3) <=>
    r56_bounded 72058693549555711 x3 /\ r56_bounded 72058693549555711 y3 /\
    r56_bounded 72058693549555711 z3 /\ r56_bounded 72057594037927939 e3 /\
    r56_bounded 216172782113783830 h3 /\
    (&(r56_value x3):int ==
     ((&(r56_value x) + &(r56_value y)) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
     (&2 * &(r56_value z) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2))) (mod &p_448) /\
    (&(r56_value y3):int ==
     (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
     (&(r56_value y) pow 2 - &(r56_value x) pow 2)) (mod &p_448) /\
    (&(r56_value z3):int ==
     (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
     (&2 * &(r56_value z) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2))) (mod &p_448) /\
    (&(r56_value e3):int ==
     (&(r56_value x) + &(r56_value y)) pow 2 -
     (&(r56_value x) pow 2 + &(r56_value y) pow 2)) (mod &p_448) /\
    (&(r56_value h3):int ==
     &(r56_value y) pow 2 - &(r56_value x) pow 2) (mod &p_448)`;;

let d448_addpost = define
 `d448_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,e3,h3) <=>
    r56_bounded 72058693549555711 x3 /\ r56_bounded 72058693549555711 y3 /\
    r56_bounded 72058693549555711 z3 /\ r56_bounded 72057594037927939 e3 /\
    r56_bounded 216172782113783830 h3 /\
    (&(r56_value x3):int ==
     ((&(r56_value x) + &(r56_value y)) *
      (&(r56_value sx) + &(r56_value sy)) -
      (&(r56_value x) * &(r56_value sx) +
       &(r56_value y) * &(r56_value sy))) *
     (&(r56_value z) * &(r56_value sz) -
      &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value y3):int ==
     (&(r56_value z) * &(r56_value sz) +
      &(r56_value t) * &(r56_value sk)) *
     (&(r56_value y) * &(r56_value sy) -
      &(r56_value x) * &(r56_value sx))) (mod &p_448) /\
    (&(r56_value z3):int ==
     (&(r56_value z) * &(r56_value sz) -
      &(r56_value t) * &(r56_value sk)) *
     (&(r56_value z) * &(r56_value sz) +
      &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value e3):int ==
     (&(r56_value x) + &(r56_value y)) *
     (&(r56_value sx) + &(r56_value sy)) -
     (&(r56_value x) * &(r56_value sx) +
      &(r56_value y) * &(r56_value sy))) (mod &p_448) /\
    (&(r56_value h3):int ==
     &(r56_value y) * &(r56_value sy) -
     &(r56_value x) * &(r56_value sx)) (mod &p_448)`;;

let d448_maddpost = define
 `d448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,e3,h3) <=>
    r56_bounded 72058693549555711 x3 /\ r56_bounded 72058693549555711 y3 /\
    r56_bounded 72058693549555711 z3 /\ r56_bounded 72057594037927939 e3 /\
    r56_bounded 216172782113783830 h3 /\
    (&(r56_value x3):int ==
     ((&(r56_value x) + &(r56_value y)) *
      (&(r56_value sx) + &(r56_value sy)) -
      (&(r56_value x) * &(r56_value sx) +
       &(r56_value y) * &(r56_value sy))) *
     (&(r56_value z) - &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value y3):int ==
     (&(r56_value z) + &(r56_value t) * &(r56_value sk)) *
     (&(r56_value y) * &(r56_value sy) -
      &(r56_value x) * &(r56_value sx))) (mod &p_448) /\
    (&(r56_value z3):int ==
     (&(r56_value z) - &(r56_value t) * &(r56_value sk)) *
     (&(r56_value z) + &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value e3):int ==
     (&(r56_value x) + &(r56_value y)) *
     (&(r56_value sx) + &(r56_value sy)) -
     (&(r56_value x) * &(r56_value sx) +
      &(r56_value y) * &(r56_value sy))) (mod &p_448) /\
    (&(r56_value h3):int ==
     &(r56_value y) * &(r56_value sy) -
     &(r56_value x) * &(r56_value sx)) (mod &p_448)`;;

(* ------------------------------------------------------------------------- *)
(* Congruence and negation facts for exprojective coordinates.               *)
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

(* The general extended addition (both points in extended coordinates, the   *)
(* second with k congruent to d * WQ).                                       *)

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

(* ------------------------------------------------------------------------- *)
(* The point steps on the representations.                                   *)
(* ------------------------------------------------------------------------- *)

let D448_ACCREP_PROJ = prove
 (`!ok P x y z e h.
     d448_accrep ok P (x,y,z,e,h) ==> d448_projrep ok P (x,y,z)`,
  REWRITE_TAC[d448_accrep; d448_projrep] THEN MESON_TAC[]);;

let D448_TACCREP_PROJ = prove
 (`!ok P x y z t.
     d448_taccrep ok P (x,y,z,t) ==> d448_projrep ok P (x,y,z)`,
  REWRITE_TAC[d448_taccrep; d448_projrep] THEN MESON_TAC[]);;

let D448_EXPROJECTIVE_NEUTRAL = prove
 (`c448_exprojective (group_id edwards448_group) (0,1,1,0)`,
  REWRITE_TAC[c448_exprojective; EDWARDS448_GROUP; edwards_0] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let D448_PROJREP_NEUTRAL = prove
 (`!ok. d448_projrep ok (group_id edwards448_group) (0,1,1)`,
  REWRITE_TAC[d448_projrep; C448_R56_ONE] THEN
  REWRITE_TAC[r56_bounded; r56_value; bigdigit; DIV_0; MOD_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[D448_EXPROJECTIVE_NEUTRAL]);;

let D448_PROJREP_DBL = prove
 (`!ok P x y z x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_projrep ok P (x,y,z) /\ d448_dblpost (x,y,z) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok (group_mul edwards448_group P P) (x3,y3,z3,e3,h3)`,
  REWRITE_TAC[d448_projrep; d448_dblpost; d448_accrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `w:num`] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC R56_CONG_MUL THEN ASM_REWRITE_TAC[]);;

let D448_ACCREP_TMUL = prove
 (`!ok P x y z e h t.
     d448_accrep ok P (x,y,z,e,h) /\ r56_bounded 72058693549555711 t /\
     (&(r56_value t):int == &(r56_value e) * &(r56_value h)) (mod &p_448)
     ==> d448_taccrep ok P (x,y,z,t)`,
  REWRITE_TAC[d448_accrep; d448_taccrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC D448_EXPROJECTIVE_CONG THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`;
    `r56_value e * r56_value h`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL; GSYM INT_OF_NUM_MUL]);;

let D448_ACCREP_ADD = prove
 (`!ok P Q x y z t sx sy sk sz x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group /\
             Q IN group_carrier edwards448_group) /\
     d448_taccrep ok P (x,y,z,t) /\ d448_pselrep ok Q (sx,sy,sk,sz) /\
     d448_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok (group_mul edwards448_group P Q) (x3,y3,z3,e3,h3)`,
  REWRITE_TAC[d448_taccrep; d448_pselrep; d448_addpost; d448_accrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC D448_ADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `r56_value t`;
    `r56_value sx`; `r56_value sy`; `r56_value sz`; `w:num`;
    `r56_value sk`] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC R56_CONG_MUL THEN ASM_REWRITE_TAC[]);;

let D448_ACCREP_MADD = prove
 (`!ok P Q x y z t sx sy sk x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     Q IN group_carrier edwards448_group /\
     d448_taccrep ok P (x,y,z,t) /\ c448_selrep Q (sx,sy,sk) /\
     d448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok (group_mul edwards448_group P Q) (x3,y3,z3,e3,h3)`,
  REWRITE_TAC[d448_taccrep; c448_selrep; d448_maddpost; d448_accrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `r56_value t`;
    `r56_value sx`; `r56_value sy`; `r56_value sk`] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC R56_CONG_MUL THEN ASM_REWRITE_TAC[]);;

(* A table entry from the extended accumulator and k = d * t. *)

let D448_PENTRY_STORE = prove
 (`!ok P x y z t k.
     d448_taccrep ok P (x,y,z,t) /\ r56_bounded 72058693549555711 k /\
     (&(r56_value k):int == &(r56_value t) * &d_448) (mod &p_448)
     ==> d448_pentry ok P (x,y,k,z)`,
  REWRITE_TAC[d448_taccrep; d448_pentry] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `r56_value t` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl)) THEN
  CONV_TAC INTEGER_RULE);;

(* The selection of a P-table entry, negated under nb. *)

let D448_NEG_WITNESS = prove
 (`!w. (&((p_448 - 1) * w) + &w:int == &0) (mod &p_448)`,
  GEN_TAC THEN REWRITE_TAC[INT_OF_NUM_ADD] THEN
  SUBGOAL_THEN `(p_448 - 1) * w + w = p_448 * w` SUBST1_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

let D448_PSEL = prove
 (`!ok P x y k z sx sk nb.
     d448_pentry ok P (x,y,k,z) /\
     r56_bounded 144115188075855870 sx /\
     r56_bounded 144115188075855870 sk /\
     (&(r56_value sx):int == (if nb then -- &1 else &1) * &(r56_value x))
     (mod &p_448) /\
     (&(r56_value sk):int == (if nb then -- &1 else &1) * &(r56_value k))
     (mod &p_448)
     ==> d448_pselrep ok (if nb then group_inv edwards448_group P else P)
                      (sx,y,sk,z)`,
  REWRITE_TAC[d448_pentry; d448_pselrep] THEN
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (is_cond o lhand o rand o rator o concl))) THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[INT_MUL_LID] THEN
  REPEAT DISCH_TAC THENL
   [EXISTS_TAC `(p_448 - 1) * w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC D448_EXPROJECTIVE_NEG THEN
      MAP_EVERY EXISTS_TAC [`r56_value x`; `w:num`] THEN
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
       [`r56_value x`; `r56_value y`; `r56_value z`; `w:num`] THEN
      ASM_REWRITE_TAC[INT_CONG_REFL];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check
        (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
      CONV_TAC INTEGER_RULE]]);;

(* The selection of a B-table entry (in Niels form), negated under nb. *)

let D448_BSEL = prove
 (`!Q x y k sx sk nb.
     r56_bounded 72057594037927935 y /\
     c448_niels Q (r56_value x,r56_value y,r56_value k) /\
     r56_bounded 144115188075855870 sx /\
     r56_bounded 144115188075855870 sk /\
     (&(r56_value sx):int == (if nb then -- &1 else &1) * &(r56_value x))
     (mod &p_448) /\
     (&(r56_value sk):int == (if nb then -- &1 else &1) * &(r56_value k))
     (mod &p_448)
     ==> c448_selrep (if nb then group_inv edwards448_group Q else Q)
                     (sx,y,sk)`,
  REWRITE_TAC[c448_selrep] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (is_cond o lhand o rand o rator o concl))) THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[INT_MUL_LID] THEN
  REPEAT DISCH_TAC THENL
   [MATCH_MP_TAC C448_NIELS_NEG THEN
    MAP_EVERY EXISTS_TAC [`r56_value x`; `r56_value k`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `c448_niels Q (r56_value x,r56_value y,r56_value k)` THEN
    REWRITE_TAC[c448_niels] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PAIR_EQ; INT_REM_EQ] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
    CONV_TAC INTEGER_RULE]);;

(* The loaded affine input point (X, Y, Z = 1, T = x * y) represents the     *)
(* decoded point, whatever ok is.                                            *)

let D448_LOADPT_TACCREP = prove
 (`!ok P x y X Y Z T.
     paired (modular_decode (448,p_448)) (x,y) = P /\
     r56_bounded 72058693549555711 X /\ r56_value X = x /\
     r56_bounded 72058693549555711 Y /\ r56_value Y = y /\
     Z = 1 /\ r56_bounded 72058693549555711 T /\
     (&(r56_value T):int == &x * &y) (mod &p_448)
     ==> d448_taccrep ok P (X,Y,Z,T)`,
  REWRITE_TAC[d448_taccrep] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[C448_R56_ONE] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC C448_FIRST_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `d_448 * x * y`] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL; c448_niels] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `P:int#int`)) THEN
  REWRITE_TAC[paired; modular_decode; INT_OF_NUM_MUL; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Group steps of the main loop (as for P-384).                              *)
(* ------------------------------------------------------------------------- *)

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
(* The steps of the main loop on the accumulator                             *)
(*   group_mul (group_zpow P a) (group_zpow F_448 b):                        *)
(* the doubling, the addition of the signed P-table entry for the digit d    *)
(* and the mixed addition of the signed B-table entry for the digit d.       *)
(* ------------------------------------------------------------------------- *)

let D448_LOOP_DBL = prove
 (`!ok P a b x y z x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_projrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z) /\
     d448_dblpost (x,y,z) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok
          (group_mul edwards448_group
            (group_zpow edwards448_group P (&2 * a))
            (group_zpow edwards448_group F_448 (&2 * b)))
          (x3,y3,z3,e3,h3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d448_projrep; d448_accrep; d448_dblpost] THEN
    SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM D448_DOUBLE_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  MP_TAC(SPECL
   [`ok:bool`;
    `group_mul edwards448_group (group_zpow edwards448_group P a)
                                (group_zpow edwards448_group F_448 b)`;
    `x:num`; `y:num`; `z:num`;
    `x3:num`; `y3:num`; `z3:num`; `e3:num`; `h3:num`] D448_PROJREP_DBL) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let D448_LOOP_PADD = prove
 (`!ok P a b d idx x y z t sx sy sk sz x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     d448_taccrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z,t) /\
     d448_pselrep ok
      (if d < &0
       then group_inv edwards448_group
             (group_pow edwards448_group P (2 * idx + 1))
       else group_pow edwards448_group P (2 * idx + 1))
      (sx,sy,sk,sz) /\
     d448_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok
          (group_mul edwards448_group (group_zpow edwards448_group P (a + d))
                                      (group_zpow edwards448_group F_448 b))
          (x3,y3,z3,e3,h3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d448_taccrep; d448_pselrep; d448_accrep;
                    d448_addpost] THEN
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
    `sz:num`; `x3:num`; `y3:num`; `z3:num`; `e3:num`; `h3:num`]
   D448_ACCREP_ADD) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let D448_LOOP_BADD = prove
 (`!ok P a b d idx x y z t sx sy sk x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     d448_taccrep ok
      (group_mul edwards448_group (group_zpow edwards448_group P a)
                                  (group_zpow edwards448_group F_448 b))
      (x,y,z,t) /\
     c448_selrep
      (if d < &0
       then group_inv edwards448_group
             (group_pow edwards448_group F_448 (2 * idx + 1))
       else group_pow edwards448_group F_448 (2 * idx + 1))
      (sx,sy,sk) /\
     d448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok
          (group_mul edwards448_group
            (group_zpow edwards448_group P a)
            (group_zpow edwards448_group F_448 (b + d)))
          (x3,y3,z3,e3,h3)`,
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
    `x3:num`; `y3:num`; `z3:num`; `e3:num`; `h3:num`]
   D448_ACCREP_MADD) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[d448_accrep] THEN SIMP_TAC[]]);;

(* The precomputation: the odd multiples from P and P * P. *)

let D448_PRE_DBL = prove
 (`!ok P x y z t x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_taccrep ok P (x,y,z,t) /\ d448_dblpost (x,y,z) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok (group_pow edwards448_group P 2) (x3,y3,z3,e3,h3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d448_taccrep; d448_accrep; d448_dblpost] THEN
    SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  MATCH_MP_TAC D448_PROJREP_DBL THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `y:num`; `z:num`] THEN
  ASM_MESON_TAC[D448_TACCREP_PROJ]);;

let D448_PRE_ADD = prove
 (`!ok P j x y z t sx sy sk sz x3 y3 z3 e3 h3.
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_taccrep ok (group_pow edwards448_group P (2 * j + 1)) (x,y,z,t) /\
     d448_pselrep ok (group_pow edwards448_group P 2) (sx,sy,sk,sz) /\
     d448_addpost (x,y,z,t) (sx,sy,sk,sz) (x3,y3,z3,e3,h3)
     ==> d448_accrep ok (group_pow edwards448_group P (2 * (j + 1) + 1))
                     (x3,y3,z3,e3,h3)`,
  GEN_TAC THEN ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[d448_taccrep; d448_pselrep; d448_accrep;
                    d448_addpost] THEN
    SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow edwards448_group P (2 * (j + 1) + 1) =
    group_mul edwards448_group (group_pow edwards448_group P (2 * j + 1))
                               (group_pow edwards448_group P 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC D448_ACCREP_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`;
    `sx:num`; `sy:num`; `sk:num`; `sz:num`] THEN
  ASM_SIMP_TAC[GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The tmul subroutine: T := E * H (st + 192 := (st + 384) * (st + 448),     *)
(* radix 2^56).                                                              *)
(* ------------------------------------------------------------------------- *)

let d448_tmul_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer e h pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1152) (stackpointer,512) /\
     nonoverlapping (word pc,1152) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (word_add st (word 384),8) s = e /\
               bignum_from_memory (word_add st (word 448),8) s = h /\
               r56_bounded 72057594037927939 e /\
               r56_bounded 216172782113783830 h)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                &(r56_value e) * &(r56_value h)) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(word_add st (word 192),64)])`;;

let D448_TMUL_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "e_"
   `bignum_from_memory (word_add st (word 384),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "h_"
   `bignum_from_memory (word_add st (word 448),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`e:num`; `h:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("E", c448_r56_atoms "e_"); ("H", c448_r56_atoms "h_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC execth 0 d448_tmul_hints THEN
  N28_STEPS_TAC execth [288] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

let D448_LOCAL_TMUL_CORRECT = time prove
 (d448_tmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul_mc`,
  D448_TMUL_TAC D448_TMUL_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The selections selp (P-table entry X, Y, K, Z at X1, 256 bytes)           *)
(* and selb (B-table entry x, y, k at X1, 192 bytes) into SEL at             *)
(* st + 256, with X (x) and K (k) replaced by 2 p - X, 2 p - K               *)
(* limbwise if X2 = -1.                                                      *)
(* ------------------------------------------------------------------------- *)

let D448_NEG2P_LEMMA = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7:int64.
     val x0 <= 144115188075855870 /\ val x1 <= 144115188075855870 /\
     val x2 <= 144115188075855870 /\ val x3 <= 144115188075855870 /\
     val x4 <= 144115188075855868 /\ val x5 <= 144115188075855870 /\
     val x6 <= 144115188075855870 /\ val x7 <= 144115188075855870
     ==> r56_value(bignum_of_wordlist
          [word_sub (word 144115188075855870) x0;
           word_sub (word 144115188075855870) x1;
           word_sub (word 144115188075855870) x2;
           word_sub (word 144115188075855870) x3;
           word_sub (word 144115188075855868) x4;
           word_sub (word 144115188075855870) x5;
           word_sub (word 144115188075855870) x6;
           word_sub (word 144115188075855870) x7]) +
         r56_value(bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7]) =
         2 * p_448 /\
         r56_bounded 144115188075855870
          (bignum_of_wordlist
          [word_sub (word 144115188075855870) x0;
           word_sub (word 144115188075855870) x1;
           word_sub (word 144115188075855870) x2;
           word_sub (word 144115188075855870) x3;
           word_sub (word 144115188075855868) x4;
           word_sub (word 144115188075855870) x5;
           word_sub (word 144115188075855870) x6;
           word_sub (word 144115188075855870) x7])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[r56_value; r56_bounded] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[p_448] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let D448_SEL_CONG = prove
 (`!a b:num nb.
     (if nb then a + b = 2 * p_448 else a = b)
     ==> (&a:int == (if nb then -- &1 else &1) * &b) (mod &p_448)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `nb:bool` THEN
  REWRITE_TAC[INT_MUL_LID] THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INT_CONG; INT_ARITH `a - --(&1) * b:int = a + b`] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

let d448_selp_goal mc = vsubst [mc,`mc:byte list`]
 `!st tab x y k z nb pc returnaddress.
     nonoverlapping (word pc,272) (word_add st (word 256),256) /\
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
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 k)
          (\s. read PC s = returnaddress /\
               r56_bounded 144115188075855870
                (bignum_from_memory (word_add st (word 256),8) s) /\
               (&(r56_value(bignum_from_memory
                   (word_add st (word 256),8) s)):int ==
                (if nb then -- &1 else &1) * &(r56_value x)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 320),8) s = y /\
               r56_bounded 144115188075855870
                (bignum_from_memory (word_add st (word 384),8) s) /\
               (&(r56_value(bignum_from_memory
                   (word_add st (word 384),8) s)):int ==
                (if nb then -- &1 else &1) * &(r56_value k)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 448),8) s = z)
          (MAYCHANGE [PC; X1; X2; X4; X5; X6; X7] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),256)])`;;

let d448_selb_goal mc = vsubst [mc,`mc:byte list`]
 `!st tab x y k nb pc returnaddress.
     nonoverlapping (word pc,240) (word_add st (word 256),192) /\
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
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 k)
          (\s. read PC s = returnaddress /\
               r56_bounded 144115188075855870
                (bignum_from_memory (word_add st (word 256),8) s) /\
               (&(r56_value(bignum_from_memory
                   (word_add st (word 256),8) s)):int ==
                (if nb then -- &1 else &1) * &(r56_value x)) (mod &p_448) /\
               bignum_from_memory (word_add st (word 320),8) s = y /\
               r56_bounded 144115188075855870
                (bignum_from_memory (word_add st (word 384),8) s) /\
               (&(r56_value(bignum_from_memory
                   (word_add st (word 384),8) s)):int ==
                (if nb then -- &1 else &1) * &(r56_value k)) (mod &p_448))
          (MAYCHANGE [PC; X1; X2; X4; X5; X6; X7] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

(* The limbwise bound of a radix-2^56 number with limbs <= ACC_HI by the     *)
(* 2p limb bound, and the selection tactic: case split on nb, simulate,      *)
(* then the negation lemma for nb.                                           *)

let D448_ACC_SEL_BOUND = prove
 (`!x0 x1 x2 x3 x4 x5 x6 x7:int64.
     val x0 <= 72058693549555711 /\ val x1 <= 72058693549555711 /\
     val x2 <= 72058693549555711 /\ val x3 <= 72058693549555711 /\
     val x4 <= 72058693549555711 /\ val x5 <= 72058693549555711 /\
     val x6 <= 72058693549555711 /\ val x7 <= 72058693549555711
     ==> r56_bounded 144115188075855870
          (bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7]) /\
         val x0 <= 144115188075855870 /\ val x1 <= 144115188075855870 /\
         val x2 <= 144115188075855870 /\ val x3 <= 144115188075855870 /\
         val x4 <= 144115188075855868 /\ val x5 <= 144115188075855870 /\
         val x6 <= 144115188075855870 /\ val x7 <= 144115188075855870`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[r56_bounded] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN ASM_ARITH_TAC);;

let D448_SEL_TAC execth nsteps names =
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
  R56_EXPAND_BOUNDS_TAC THEN
  MAP_EVERY (fun p ->
    MP_TAC(SPECL (dest_list(wl p)) D448_ACC_SEL_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) ["x"; "k"] THEN
  ARM_STEPS_TAC execth (1--nsteps) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRY(MAP_EVERY (fun p ->
    MP_TAC(SPECL (dest_list(wl p)) D448_NEG2P_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) ["x"; "k"]) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_binop `(+):num->num->num` (lhs(concl th))
    then MP_TAC(AP_TERM `int_of_num` th) else failwith "no")) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INTEGER_RULE;;

let D448_LOCAL_SELP_CORRECT = time prove
 (d448_selp_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_selp_mc`,
  D448_SEL_TAC D448_SELP_EXEC 68 ["x",0; "y",64; "k",128; "z",192]);;

let D448_LOCAL_SELB_CORRECT = time prove
 (d448_selb_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_selb_mc`,
  D448_SEL_TAC D448_SELB_EXEC 60 ["x",0; "y",64; "k",128]);;

(* ------------------------------------------------------------------------- *)
(* The dbl subroutine: the doubling of the accumulator (X, Y, Z at           *)
(* X0 = st, projective), with the factors E, H of the new T at               *)
(* st + 384 and st + 448.                                                    *)
(* ------------------------------------------------------------------------- *)

let d448_dbl_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,7704) (stackpointer,512) /\
     nonoverlapping (word pc,7704) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72057594037927939
                 (bignum_from_memory (word_add st (word 384),8) s) /\
               r56_bounded 216172782113783830
                 (bignum_from_memory (word_add st (word 448),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&(r56_value y) pow 2 - &(r56_value x) pow 2))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 384),8) s)):int ==
                (&(r56_value x) + &(r56_value y)) pow 2 -
                (&(r56_value x) pow 2 + &(r56_value y) pow 2))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 448),8) s)):int ==
                &(r56_value y) pow 2 - &(r56_value x) pow 2)
               (mod &p_448))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,192);
                      memory :> bytes(word_add st (word 384),128)])`;;

let D448_DBL_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `bignum_from_memory (word_add st (word 128),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `z:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_"); ("Y", c448_r56_atoms "y_");
                       ("Z", c448_r56_atoms "z_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC execth 0 d448_dbl_hints THEN
  N28_STEPS_TAC execth [1926] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

let D448_LOCAL_DBL_CORRECT = time prove
 (d448_dbl_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl_mc`,
  D448_DBL_TAC D448_DBL_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The add subroutine: ACC := ACC + SEL, ACC (X, Y, Z, T) at st,             *)
(* SEL (X, Y, K = d * T, Z) at st + 256, projective output with              *)
(* the factors E, H of the new T at st + 384 and st + 448.                   *)
(* ------------------------------------------------------------------------- *)

let d448_add_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z t sx sy sk sz pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,9920) (stackpointer,512) /\
     nonoverlapping (word pc,9920) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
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
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z /\
               r56_bounded 72058693549555711 t /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 72058693549555711 sy /\
               r56_bounded 144115188075855870 sk /\
               r56_bounded 72058693549555711 sz)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72057594037927939
                 (bignum_from_memory (word_add st (word 384),8) s) /\
               r56_bounded 216172782113783830
                 (bignum_from_memory (word_add st (word 448),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value z) * &(r56_value sz) -
                 &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value z) * &(r56_value sz) +
                 &(r56_value t) * &(r56_value sk)) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value z) * &(r56_value sz) -
                 &(r56_value t) * &(r56_value sk)) *
                (&(r56_value z) * &(r56_value sz) +
                 &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 384),8) s)):int ==
                (&(r56_value x) + &(r56_value y)) *
                (&(r56_value sx) + &(r56_value sy)) -
                (&(r56_value x) * &(r56_value sx) +
                 &(r56_value y) * &(r56_value sy)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 448),8) s)):int ==
                &(r56_value y) * &(r56_value sy) -
                &(r56_value x) * &(r56_value sx))
               (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,192);
                      memory :> bytes(word_add st (word 384),128)])`;;

let D448_ADDS_INTRO_TAC names =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun (v,_,off) ->
    let tm = if off = 0 then `bignum_from_memory (st,8) s0` else
      subst [mk_small_numeral off,`k:num`]
       `bignum_from_memory (word_add st (word k),8) s0` in
    BIGNUM_LDIGITIZE_TAC (v^"_") tm) names THEN
  MAP_EVERY (fun (v,_,_) ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = mk_var(v,`:num`))))
    names THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := map (fun (v,n,_) -> (n, c448_r56_atoms (v^"_"))) names;
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g);;

let d448_add_names =
  ["x","X",0; "y","Y",64; "z","Z",128; "t","T",192;
   "sx","SX",256; "sy","SY",320; "sk","SK",384; "sz","SZ",448];;

let D448_ADD_TAC execth =
  D448_ADDS_INTRO_TAC d448_add_names THEN
  R56N_HINTS_TAC execth 0 d448_add_hints THEN
  N28_STEPS_TAC execth [2480] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

let D448_LOCAL_ADD_CORRECT = time prove
 (d448_add_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_add_mc`,
  D448_ADD_TAC D448_ADD_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The madd subroutine: ACC := ACC + SEL, ACC (X, Y, Z, T) at st,            *)
(* SEL (x, y, k = d * x * y) at st + 256, projective output with             *)
(* the factors E, H of the new T at st + 384 and st + 448.                   *)
(* ------------------------------------------------------------------------- *)

let d448_madd_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z t sx sy sk pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,8772) (stackpointer,512) /\
     nonoverlapping (word pc,8772) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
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
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z /\
               r56_bounded 72058693549555711 t /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 72057594037927935 sy /\
               r56_bounded 144115188075855870 sk)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72057594037927939
                 (bignum_from_memory (word_add st (word 384),8) s) /\
               r56_bounded 216172782113783830
                 (bignum_from_memory (word_add st (word 448),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)) *
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 384),8) s)):int ==
                (&(r56_value x) + &(r56_value y)) *
                (&(r56_value sx) + &(r56_value sy)) -
                (&(r56_value x) * &(r56_value sx) +
                 &(r56_value y) * &(r56_value sy)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 448),8) s)):int ==
                &(r56_value y) * &(r56_value sy) -
                &(r56_value x) * &(r56_value sx))
               (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,192);
                      memory :> bytes(word_add st (word 384),128)])`;;

let d448_madd_names =
  ["x","X",0; "y","Y",64; "z","Z",128; "t","T",192;
   "sx","SX",256; "sy","SY",320; "sk","SK",384];;

let D448_MADD_TAC execth =
  D448_ADDS_INTRO_TAC d448_madd_names THEN
  R56N_HINTS_TAC execth 0 d448_madd_hints THEN
  N28_STEPS_TAC execth [2193] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

let D448_LOCAL_MADD_CORRECT = time prove
 (d448_madd_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_madd_mc`,
  D448_MADD_TAC D448_MADD_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The wNAF digits for 449 digits (with the generic material of              *)
(* common/p384_scalarmuldouble.ml: wnaf_win, wnaf_digit, wnaf_bytes)         *)
(* and the local recoding subroutine (that of the P-384 double scalar        *)
(* multiplications, for 449 digits of an 8-word scalar).                     *)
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
                    edwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_mc /\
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
    ARM_STEPS_TAC D448_RECODE_EXEC (1--8) THEN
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
    ARM_STEPS_TAC D448_RECODE_EXEC (1--9) THEN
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
    ARM_STEPS_TAC D448_RECODE_EXEC (10--10) THEN
    SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X12 s10 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC D448_RECODE_EXEC (11--17) THEN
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
    ARM_STEPS_TAC D448_RECODE_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC D448_RECODE_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC]);;

let D448_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 448 /\
        nonoverlapping (out,449) (word pc,108) /\
        nonoverlapping (out,449) (sc,64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    edwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_mc /\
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
(* The static table of the odd multiples B, 3 B, ..., 127 B of the           *)
(* basepoint: entry i, at offset 192 * i, holds x, y and                     *)
(* k = d * x * y mod p_448 of (2 * i + 1) * B as 8 normalized                *)
(* radix-2^56 limbs each.                                                    *)
(* ------------------------------------------------------------------------- *)

let D448_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data
   <=>
   read (memory :> bytes(tab,12288)) s =
     num_of_bytelist edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
              edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data)]);;

(* |- c448_niels (group_pow edwards448_group F_448 (2 * i + 1)) (x,y,k),   *)
(* i = 0, ..., 63, with numerals: one doubling and 63 additions.           *)

let d448_btable_entries () =
  let f1 = EDWARDS448_COMB_F_THM in
  let f2 = EDWARDS448_COMB_ADD_RULE f1 f1 in
  let rec loop i acc =
    if i >= 64 then rev acc
    else loop (i + 1) (EDWARDS448_COMB_ADD_RULE (hd acc) f2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW] o c448_niels_rule)
      (loop 1 [f1]);;

let d448_btable_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,12288)) s = num_of_bytelist data
   ==> !i. i < 64
           ==> r56_bounded 72057594037927935
                (bignum_from_memory (word_add wpc (word(192 * i)),8) s) /\
               r56_bounded 72057594037927935
                (bignum_from_memory (word_add wpc (word(192 * i + 64)),8) s) /\
               r56_bounded 72057594037927935
                (bignum_from_memory
                  (word_add wpc (word(192 * i + 128)),8) s) /\
               c448_niels (group_pow edwards448_group F_448 (2 * i + 1))
                (r56_value(bignum_from_memory
                   (word_add wpc (word(192 * i)),8) s),
                 r56_value(bignum_from_memory
                   (word_add wpc (word(192 * i + 64)),8) s),
                 r56_value(bignum_from_memory
                   (word_add wpc (word(192 * i + 128)),8) s))`;;

let D448_BTABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith ("D448_BTABLE_TAC: read not found: " ^
                                  string_of_term tm)
    else failwith "D448_BTABLE_TAC" in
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
  REWRITE_TAC[r56_value; r56_bounded; bigdigit; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(d448_btable_entries ());;

let D448_BTABLE_LEMMA = time prove
 (d448_btable_goal edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data,
  D448_BTABLE_TAC D448_BYTES_LOADED_DATA
    edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data);;

(* ------------------------------------------------------------------------- *)
(* The pieces of the table computation: the load of the point                *)
(* (loadpt), the multiplication by d of an entry (tdmul, the same code       *)
(* for all entries) and the copy into entry E.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* d_448 in radix 2^56, as the code writes it into T0.                       *)
(* ------------------------------------------------------------------------- *)

let d448_d56_tm =
 `bignum_of_wordlist
   [word 72057594037888854; word 72057594037927935; word 72057594037927935;
    word 72057594037927935; word 72057594037927934; word 72057594037927935;
    word 72057594037927935; word 72057594037927935]`;;

let D448_D56_VALUE = prove
 (vsubst [d448_d56_tm,`dd:num`]
   `r56_value dd = d_448 /\ r56_bounded 72057594037927935 dd`,
  REWRITE_TAC[r56_value; r56_bounded; d_448] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* tdmul: T0 := d (by immediates), T1 := T * T0 (T at X0 + 192).             *)
(* ------------------------------------------------------------------------- *)

let d448_tdmul_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer t pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1208) (stackpointer,512) /\
     nonoverlapping (st,256) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               r56_bounded 72058693549555711 t)
          (\s. read PC s = word(pc + 1208) /\
               r56_bounded 72058693549555711
                (bignum_from_memory (word_add stackpointer (word 192),8) s) /\
               (&(r56_value(bignum_from_memory
                   (word_add stackpointer (word 192),8) s)):int ==
                &(r56_value t) * &d_448) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512)])`;;

let D448_TDMUL_TAC execth hints =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 60`
   (vsubst [d448_d56_tm,`dd:num`]
     `\s. read X0 s = st /\ read SP s = stackpointer /\
          bignum_from_memory (word_add st (word 192),8) s = t /\
          r56_bounded 72058693549555711 t /\
          bignum_from_memory (word_add stackpointer (word 128),8) s = dd`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC execth (1--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBST1_TAC(SYM(CONJUNCT1 D448_D56_VALUE)) THEN
  MP_TAC(CONJUNCT2 D448_D56_VALUE) THEN
  SPEC_TAC(d448_d56_tm,`dd:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ENSURES_INIT_TAC "s15" THEN
  BIGNUM_LDIGITIZE_TAC "t_"
   `bignum_from_memory (word_add st (word 192),8) s15` THEN
  BIGNUM_LDIGITIZE_TAC "d_"
   `bignum_from_memory (word_add stackpointer (word 128),8) s15` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`t:num`; `dd:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("T", c448_r56_atoms "t_"); ("D", c448_r56_atoms "d_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC execth 15 hints THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* copy E: the entry at stackpointer + E := (X, Y, T1, Z).                   *)
(* ------------------------------------------------------------------------- *)

let d448_copy_goal mc e =
  let et k = mk_small_numeral(e + k) in
  subst [mc,`mc:byte list`; et 0,`e0:num`; et 64,`e1:num`; et 128,`e2:num`;
         et 192,`e3:num`]
  `!st stackpointer x y k z pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,132) (word_add stackpointer (word e0),256) /\
     nonoverlapping (st,192) (word_add stackpointer (word e0),256) /\
     nonoverlapping (word_add stackpointer (word 192),64)
                    (word_add stackpointer (word e0),256)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add stackpointer (word 192),8) s = k /\
               bignum_from_memory (word_add st (word 128),8) s = z)
          (\s. read PC s = word(pc + 132) /\
               bignum_from_memory (word_add stackpointer (word e0),8) s = x /\
               bignum_from_memory (word_add stackpointer (word e1),8) s = y /\
               bignum_from_memory (word_add stackpointer (word e2),8) s = k /\
               bignum_from_memory (word_add stackpointer (word e3),8) s = z)
          (MAYCHANGE [PC; X1; X4; X5] ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word e0),256)])`;;

let D448_COPY_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "k_"
   `bignum_from_memory (word_add stackpointer (word 192),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `bignum_from_memory (word_add st (word 128),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `k:num`; `z:num`] THEN
  ARM_STEPS_TAC execth (1--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* loadpt: X, E := from7 x, Y, H := from7 y, Z := 1 for the point at the     *)
(* pointer at stackpointer + 4008.                                           *)
(* ------------------------------------------------------------------------- *)

let d448_loadpt_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer pt x y pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,376) (st,512) /\
     nonoverlapping (pt,112) (st,512) /\
     nonoverlapping (word_add stackpointer (word 4008),8) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read (memory :> bytes64(word_add stackpointer (word 4008))) s =
               pt /\
               bignum_from_memory (pt,7) s = x /\
               bignum_from_memory (word_add pt (word 56),7) s = y)
          (\s. read PC s = word(pc + 376) /\
               r56_bounded 72057594037927935 (bignum_from_memory (st,8) s) /\
               r56_value (bignum_from_memory (st,8) s) = x /\
               r56_bounded 72057594037927935
                (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_value (bignum_from_memory (word_add st (word 64),8) s) = y
                 /\
               bignum_from_memory (word_add st (word 128),8) s = 1 /\
               r56_bounded 72057594037927935
                (bignum_from_memory (word_add st (word 384),8) s) /\
               r56_value (bignum_from_memory (word_add st (word 384),8) s) = x
                 /\
               r56_bounded 72057594037927935
                (bignum_from_memory (word_add st (word 448),8) s) /\
               r56_value (bignum_from_memory (word_add st (word 448),8) s) = y)
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(st,192);
                      memory :> bytes(word_add st (word 384),128)])`;;

let D448_F7_BOUNDED = prove
 (`!l0 l1 l2 l3 l4 l5 l6 l7:int64.
     val l0 < 2 EXP 56 /\ val l1 < 2 EXP 56 /\ val l2 < 2 EXP 56 /\
     val l3 < 2 EXP 56 /\ val l4 < 2 EXP 56 /\ val l5 < 2 EXP 56 /\
     val l6 < 2 EXP 56 /\ val l7 < 2 EXP 56
     ==> r56_bounded 72057594037927935
          (bignum_of_wordlist [l0;l1;l2;l3;l4;l5;l6;l7])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[r56_bounded] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN ASM_ARITH_TAC);;

let D448_LOADPT_TAC execth =
  let xs = map (fun i -> mk_var("x_" ^ string_of_int i, `:int64`)) (0--6)
  and ys = map (fun i -> mk_var("y_" ^ string_of_int i, `:int64`)) (0--6) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (pt,7) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add pt (word 56),7) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`] THEN
  (fun g -> n28_reset(); ALL_TAC g) THEN
  N28_STEPS_TAC execth (1--94) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL xs R56_FROM7_LEMMA) THEN MP_TAC(SPECL ys R56_FROM7_LEMMA) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC D448_F7_BOUNDED THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN
         CONV_TAC NUM_REDUCE_CONV];;

let D448_LOADPT_CORRECT = time prove
 (d448_loadpt_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_loadpt_mc`,
  D448_LOADPT_TAC D448_LOADPT_EXEC);;

let D448_TDMUL_CORRECT = time prove
 (d448_tdmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tdmul_mc`,
  D448_TDMUL_TAC D448_TDMUL_EXEC d448_tdmul_hints);;

let D448_COPY_CORRECTS =
  map (fun (i,(mc,execth)) ->
         let e = 1024 + 256 * i in
         time prove(d448_copy_goal (lhs(concl mc)) e, D448_COPY_TAC execth))
      (zip (0--7) (zip d448_copy_mcs D448_COPY_EXECS));;

(* ------------------------------------------------------------------------- *)
(* The pieces of the end, 0x3428 .. 0x4018: Z to 7 words at                  *)
(* stackpointer + 1024, its inverse there, the products X * zi,              *)
(* Y * zi and their reductions into res. They are those of the comb          *)
(* with the offsets 1120 (zi) and 1096 (res) of the comb frame               *)
(* replaced by 1024 and 4000.                                                *)
(* ------------------------------------------------------------------------- *)

let d448_offs tm = subst [`1024`,`1120`; `4000`,`1096`] tm;;

let D448_FINAL_MUL_TAC execth hints nlast : tactic =
  let ws = map (fun i -> mk_var("w_" ^ string_of_int i, `:int64`)) (0--6) in
  let ls = map (subst (zip ws r56_f7_vars)) r56_f7_limbs in
  let is = c448_r56_atoms "i_" in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1024),7) s0` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `zi:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_");
                       ("Y", c448_r56_atoms "y_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  N28_STEPS_TAC execth (1--23) THEN
  MP_TAC(SPECL ws R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l))) (zip is ls) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `val(x:int64) < 2 EXP 56`) (concl th)
    then MATCH_MP (ARITH_RULE `x < 2 EXP 56 ==> x <= 72057594037927935`) th
    else th) THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_");
                       ("Y", c448_r56_atoms "y_"); ("I56", is)];
            ALL_TAC g) THEN
  R56N_HINTS_TAC execth 23 (filter (fun (_,p,_,_,_) -> 23 < p) hints) THEN
  ARM_STEPS_TAC execth [nlast] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN R56_FINISH_TAC;;

let D448_TOZINV_CORRECT = time prove
 (d448_offs
   (c448_tozinv_goal
     `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tozinv_mc` 128),
  C448_TOZINV_TAC D448_TOZINV_EXEC
    `bignum_from_memory (word_add st (word 128),8) s0`);;

let D448_FINAL_MUL_CORRECT = time prove
 (d448_offs
   (c448_final_mul_goal
     `edwards448_scalarmuldouble_VARIABLE_TIME_alt_final_mc`),
  D448_FINAL_MUL_TAC D448_FINAL_EXEC d448_final_hints 598);;

let D448_TO7A_CORRECT = time prove
 (c448_to7full_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_alt_final_mc` 2864 2392 192 0,
  C448_TO7FULL_TAC D448_FINAL_EXEC 192);;

let D448_TO7B_CORRECT = time prove
 (c448_to7full_goal
   `edwards448_scalarmuldouble_VARIABLE_TIME_alt_final_mc` 2864 2628 256 56,
  C448_TO7FULL_TAC D448_FINAL_EXEC 256);;

(* ------------------------------------------------------------------------- *)
(* The simulation tactics of the local subroutines in the whole code,        *)
(* and the table of P.                                                       *)
(* ------------------------------------------------------------------------- *)

let d448_cmc =
  SPECL [`pc:num`; `tables:num`]
        edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc;;

let D448_DBL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x40a4,d448_dbl_mc,D448_LOCAL_DBL_CORRECT);;
let D448_TMUL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x5ebc,d448_tmul_mc,D448_LOCAL_TMUL_CORRECT);;
let D448_ADD_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x633c,d448_add_mc,D448_LOCAL_ADD_CORRECT);;
let D448_MADD_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x89fc,d448_madd_mc,D448_LOCAL_MADD_CORRECT);;
let D448_SELP_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0xac40,d448_selp_mc,D448_LOCAL_SELP_CORRECT);;
let D448_SELB_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0xad50,d448_selb_mc,D448_LOCAL_SELB_CORRECT);;

(* The argument lists, with s for the state before the call. *)

let d448_st = `word_add stackpointer (word 816):int64`;;

let d448_dbl_args x y z =
  [d448_st; `read SP s`; x; y; z; `pc + 0x40a4`; `read X30 s`];;
let d448_tmul_args e h =
  [d448_st; `read SP s`; e; h; `pc + 0x5ebc`; `read X30 s`];;
let d448_add_args l =
  [d448_st; `read SP s`] @ l @ [`pc + 0x633c`; `read X30 s`];;
let d448_madd_args l =
  [d448_st; `read SP s`] @ l @ [`pc + 0x89fc`; `read X30 s`];;
let d448_selp_args tab l nb =
  [d448_st; tab] @ l @ [nb; `pc + 0xac40`; `read X30 s`];;
let d448_selb_args tab l nb =
  [d448_st; tab] @ l @ [nb; `pc + 0xad50`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* The P table: 8 entries of 256 bytes (X, Y, K, Z of 8 words each).         *)
(* ------------------------------------------------------------------------- *)

let d448_tent = new_definition
 `d448_tent ptv i j = (ptv DIV 2 EXP (2048 * i + 512 * j)) MOD 2 EXP 512`;;

let d448_ptable = new_definition
 `d448_ptable ok P ptv <=>
    !i. i < 8
        ==> d448_pentry ok (group_pow edwards448_group P (2 * i + 1))
             (d448_tent ptv i 0,d448_tent ptv i 1,d448_tent ptv i 2,
              d448_tent ptv i 3)`;;

let D448_READ_PENTRY = prove
 (`!b off ptv i s.
     read (memory :> bytes(word_add b (word off),2048)) s = ptv /\ i < 8
     ==> read (memory :> bytes(word_add b (word(off + 256 * i)),8 * 8)) s =
         d448_tent ptv i 0 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 64)),
                               8 * 8)) s =
         d448_tent ptv i 1 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 128)),
                               8 * 8)) s =
         d448_tent ptv i 2 /\
         read (memory :> bytes(word_add b (word((off + 256 * i) + 192)),
                               8 * 8)) s =
         d448_tent ptv i 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[d448_tent; READ_COMPONENT_COMPOSE] THEN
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

(* An entry of the table read in state s, the table at stackpointer + 1328. *)

let D448_PENTRY_TAC sv =
  let th = SPECL [`stackpointer:int64`; `1328`; `ptv:num`; `idx:num`; sv]
                 D448_READ_PENTRY in
  MP_TAC th THEN ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The digits.                                                               *)
(* ------------------------------------------------------------------------- *)

let D448_IVAL_IWORD_SMALL = prove
 (`!d. abs d < &128 ==> ival(iword d:int64) = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main loop, 0x3344 (the neutral point) .. 0x3428, and its body         *)
(* segments: the doubling and the P digit (0x3390 .. 0x33d4), the B          *)
(* digit (0x33d4 .. 0x3418) and the counter (0x3418 .. 0x3424).              *)
(* ------------------------------------------------------------------------- *)

let D448_R56_BOUNDED_MONO = prove
 (`!a b x. r56_bounded a x /\ a <= b ==> r56_bounded b x`,
  REWRITE_TAC[r56_bounded] THEN ARITH_TAC);;

let D448_HALF_ODD = prove
 (`!k. (2 * k + 1) DIV 2 EXP 1 = k`,
  GEN_TAC THEN REWRITE_TAC[EXP_1] THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `1` THEN ARITH_TAC);;

let D448_PTAB_ADDR = prove
 (`!sp k. k < 8
          ==> word_add (word_add sp (word 1328)) (word_shl (word k) 8):int64 =
              word_add sp (word(1328 + 256 * k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DMUL_WORD_SHL_WORD_SMALL; ARITH_RULE `k < 8 ==> k < 2 EXP 64`]
  THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let D448_BTAB_ADDR = prove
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
(* Tactics for the steps of the loop.                                        *)
(* ------------------------------------------------------------------------- *)

(* Ghosts for the accumulator words at the offsets, then the initial state. *)

let D448_GHOST_TAC names offs =
  MAP_EVERY (fun (nm,off) ->
    GHOST_INTRO_TAC (mk_var(nm,`:num`))
     (vsubst [mk_small_numeral off,`off:num`]
       `bignum_from_memory (word_add stackpointer (word off),8)`))
   (zip names offs) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* Names for the 8-word values at the offsets in state n. *)

let D448_ABBREV_TAC n names offs =
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [mk_small_numeral off,`off:num`; dmul_state n,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 8)) s`)))
   (zip names offs);;

(* Replace the assumption read r s_n = ... by read r s_n = tm, by tac. *)

let D448_REG_TAC r n tm (tac:tactic) =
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

let D448_DIGIT_TAC off w k n =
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
  ARM_STEPS_TAC d448_x [n+1] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl));;

(* The branch on the digit at state n + 1 (cbz at state n). *)

let D448_CBZ_TAC w k n =
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  ARM_STEPS_TAC d448_x [n+1] THEN
  DMUL_PC_REWRITE_TAC (n+1) [MATCH_MP DMUL_IWORD_EQ_0 bth];;

(* After the cmp, cneg, csetm, lsr ending at state n, for the nonzero digit  *)
(* d = +/-(2 * idx + 1): X4 = word idx and X2 = the sign mask.               *)

let D448_SIGN_TAC w k idx n =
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
   [ASM_REWRITE_TAC[WORD_SUB_0; MATCH_MP D448_IVAL_IWORD_SMALL bth] THEN
    UNDISCH_TAC disj THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`;
                INT_ARITH `~(&n:int < &0)`; BITVAL_CLAUSES] THEN
    REWRITE_TAC[IWORD_INT_NEG; WORD_NEG_NEG; GSYM WORD_IWORD] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL; D448_HALF_ODD;
                 ARITH_RULE `idx < 64 ==> 2 * idx + 1 < 2 EXP 64`;
                 ARITH_RULE `idx < 8 ==> 2 * idx + 1 < 2 EXP 64`];
    ALL_TAC] THEN
  MAP_EVERY (fun r ->
    let ltm = vsubst [s,`s:armstate`]
      (mk_comb(mk_comb(`read:(armstate,int64)component->armstate->int64`,r),
               `s:armstate`)) in
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = ltm))) [`X4`; `X2`] THEN
  STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The loop invariant and the midpoints.                                     *)
(* ------------------------------------------------------------------------- *)

let d448_mframe =
 `read SP s = word_add stackpointer (word 304) /\
  read X0 s = word_add stackpointer (word 816) /\
  read (memory :> bytes(word tables,12288)) s =
    num_of_bytelist edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data /\
  read (memory :> bytes64(word_add stackpointer (word 4320))) s =
    word tables /\
  read (memory :> bytes(word_add stackpointer (word 3376),449)) s =
    wnaf_bytes 5 n 449 /\
  read (memory :> bytes(word_add stackpointer (word 3840),449)) s =
    wnaf_bytes 8 m 449 /\
  read (memory :> bytes(word_add stackpointer (word 1328),2048)) s = ptv`;;

let d448_loopinv =
  let body = subst [d448_mframe,`fr:bool`]
   `(fr /\
     read (memory :> bytes64(word_add stackpointer (word 4328))) s =
       word_sub (word i) (word 1) /\
     d448_projrep ok
      (group_mul edwards448_group
        (group_zpow edwards448_group P (wnaf_top448 5 n i))
        (group_zpow edwards448_group F_448 (wnaf_top448 8 m i)))
      (bignum_from_memory (word_add stackpointer (word 816),8) s,
       bignum_from_memory (word_add stackpointer (word 880),8) s,
       bignum_from_memory (word_add stackpointer (word 944),8) s)) /\
    (read CF s <=> ~(i = 0))` in
  list_mk_abs([`i:num`; `s:armstate`],body);;

(* The accumulator with exponents a of P and b of F_448 at a midpoint. *)

let d448_mid a b =
  let body = subst [d448_mframe,`fr:bool`; a,`a:int`; b,`b:int`]
   `fr /\
    read (memory :> bytes64(word_add stackpointer (word 4328))) s = word i /\
    d448_accrep ok
     (group_mul edwards448_group (group_zpow edwards448_group P a)
                                 (group_zpow edwards448_group F_448 b))
     (bignum_from_memory (word_add stackpointer (word 816),8) s,
      bignum_from_memory (word_add stackpointer (word 880),8) s,
      bignum_from_memory (word_add stackpointer (word 944),8) s,
      bignum_from_memory (word_add stackpointer (word 1200),8) s,
      bignum_from_memory (word_add stackpointer (word 1264),8) s)` in
  mk_abs(`s:armstate`,body);;

let d448_m1 = d448_mid `wnaf_top448 5 n i` `&2 * wnaf_top448 8 m (i + 1)`;;
let d448_m2 = d448_mid `wnaf_top448 5 n i` `wnaf_top448 8 m i`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the main loop.                                           *)
(* ------------------------------------------------------------------------- *)

(* Substitution of the frame for fr:armstate->bool (applied to the state)  *)
(* followed by beta reduction, in a term without the outer quantifiers, so *)
(* that no bound variable is renamed.                                      *)

let d448_inst_frame tm =
  let tm' = subst [mk_abs(`s:armstate`,d448_mframe),`fr:armstate->bool`] tm in
  rand(concl(TOP_DEPTH_CONV BETA_CONV tm'));;

let d448_mainloop_goal =
  let body = d448_inst_frame
 `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (stackpointer,4336) (word tables,12288) /\
     n < 2 EXP 448 /\ m < 2 EXP 448 /\
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_ptable ok P ptv
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x3344) /\
               fr s)
          (\s. read PC s = word(pc + 0x3428) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               d448_projrep ok
                (group_mul edwards448_group
                  (group_pow edwards448_group P n)
                  (group_pow edwards448_group F_448 m))
                (bignum_from_memory (word_add stackpointer (word 816),8) s,
                 bignum_from_memory (word_add stackpointer (word 880),8) s,
                 bignum_from_memory (word_add stackpointer (word 944),8) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 4328),8)])`
  in
  list_mk_forall
   ([`ok:bool`; `P:int#int`; `n:num`; `m:num`; `ptv:num`; `tables:num`;
     `pc:num`; `stackpointer:int64`],body);;

(* ------------------------------------------------------------------------- *)
(* The initialization: the neutral point (0, 1, 1, 0) and J := 448.          *)
(* ------------------------------------------------------------------------- *)

(* The final state, with the lengths 8 * 8 of the reads evaluated in both    *)
(* the assumptions and the goal (they appear in either form).                *)

let D448_CLOSE_TAC ths =
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC ths;;

let D448_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC d448_x (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
  REWRITE_TAC[WNAF_TOP448_449; GROUP_ZPOW_0] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
  SUBGOAL_THEN
   `bignum_from_memory (word_add stackpointer (word 816),8) s19 = 0 /\
    bignum_from_memory (word_add stackpointer (word 880),8) s19 = 1 /\
    bignum_from_memory (word_add stackpointer (word 944),8) s19 = 1`
   (fun th -> REWRITE_TAC[th; D448_PROJREP_NEUTRAL]) THEN
  REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The doubling and the P digit: 0x3390 .. 0x33d4.                           *)
(* ------------------------------------------------------------------------- *)

let d448_ppt a b = subst [a,`a:int`; b,`b:int`]
  `group_mul edwards448_group (group_zpow edwards448_group P a)
                              (group_zpow edwards448_group F_448 b)`;;

let D448_PSEG_TAC =
  SUBGOAL_THEN
   `wnaf_top448 5 n i = &2 * wnaf_top448 5 n (i + 1) + wnaf_digit 5 n i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WNAF_TOP448_STEP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  D448_GHOST_TAC ["xa";"ya";"za"] [816;880;944] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_projrep] o
    check (can (term_match [] `d448_projrep ok Q (x:num,y:num,z:num)`) o
           concl)) THEN
  ARM_STEPS_TAC d448_x [1] THEN
  D448_DBL_SIM (d448_dbl_args `xa:num` `ya:num` `za:num`) 2 THEN
  D448_ABBREV_TAC 2 ["X2a";"Y2a";"Z2a";"E2a";"H2a"]
    [816;880;944;1200;1264] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 5 n (i + 1)`;
                `wnaf_top448 8 m (i + 1)`; `xa:num`; `ya:num`; `za:num`;
                `X2a:num`; `Y2a:num`; `Z2a:num`; `E2a:num`; `H2a:num`]
               D448_LOOP_DBL) THEN
  ASM_REWRITE_TAC[d448_dblpost] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x (3--4) THEN
  D448_DIGIT_TAC 3376 `5` `n:num` 4 THEN
  D448_CBZ_TAC `5` `n:num` 5 THEN
  ASM_CASES_TAC `wnaf_digit 5 n i = &0` THENL
   [DMUL_PC_REWRITE_TAC 6 [ASSUME `wnaf_digit 5 n i = &0`] THEN
    D448_CLOSE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 6 [ASSUME `~(wnaf_digit 5 n i = &0)`] THEN
  MP_TAC(SPECL [`5`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d448_x [7] THEN
  D448_TMUL_SIM (d448_tmul_args `E2a:num` `H2a:num`) 8 THEN
  D448_ABBREV_TAC 8 ["T3a"] [1008] THEN
  MP_TAC(SPECL [`ok:bool`;
                d448_ppt `&2 * wnaf_top448 5 n (i + 1)`
                         `&2 * wnaf_top448 8 m (i + 1)`;
                `X2a:num`; `Y2a:num`; `Z2a:num`; `E2a:num`; `H2a:num`;
                `T3a:num`] D448_ACCREP_TMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x (9--10) THEN
  D448_DIGIT_TAC 3376 `5` `n:num` 10 THEN
  ARM_STEPS_TAC d448_x (12--15) THEN
  D448_SIGN_TAC `5` `n:num` `idx:num` 15 THEN
  ARM_STEPS_TAC d448_x (16--17) THEN
  D448_REG_TAC `X1` 17 `word_add stackpointer (word(1328 + 256 * idx)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D448_PTAB_ADDR]) THEN
  ARM_STEPS_TAC d448_x [18] THEN
  FIRST_ASSUM(MP_TAC o SPEC `idx:num` o REWRITE_RULE[d448_ptable] o
    check (can (term_match [] `d448_ptable ok P ptv`) o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_pentry] o
    check (can (term_match [] `d448_pentry ok Q (x,y,k,z)`) o concl)) THEN
  D448_PENTRY_TAC `s18:armstate` THEN
  D448_SELP_SIM
   (d448_selp_args `word_add stackpointer (word(1328 + 256 * idx)):int64`
     [`d448_tent ptv idx 0`; `d448_tent ptv idx 1`; `d448_tent ptv idx 2`;
      `d448_tent ptv idx 3`] `wnaf_digit 5 n i < &0`) 19 THEN
  D448_ABBREV_TAC 19 ["SXa";"SKa"] [1072;1200] THEN
  MP_TAC(SPECL [`ok:bool`; `group_pow edwards448_group P (2 * idx + 1)`;
                `d448_tent ptv idx 0`; `d448_tent ptv idx 1`;
                `d448_tent ptv idx 2`; `d448_tent ptv idx 3`;
                `SXa:num`; `SKa:num`; `wnaf_digit 5 n i < &0`] D448_PSEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x [20] THEN
  D448_ADD_SIM
   (d448_add_args [`X2a:num`; `Y2a:num`; `Z2a:num`; `T3a:num`; `SXa:num`;
                   `d448_tent ptv idx 1`; `SKa:num`; `d448_tent ptv idx 3`])
   21 THEN
  D448_ABBREV_TAC 21 ["X4a";"Y4a";"Z4a";"E4a";"H4a"]
    [816;880;944;1200;1264] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `&2 * wnaf_top448 5 n (i + 1)`;
                `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 5 n i`;
                `idx:num`; `X2a:num`; `Y2a:num`; `Z2a:num`; `T3a:num`;
                `SXa:num`; `d448_tent ptv idx 1`; `SKa:num`;
                `d448_tent ptv idx 3`; `X4a:num`; `Y4a:num`; `Z4a:num`;
                `E4a:num`; `H4a:num`] D448_LOOP_PADD) THEN
  ASM_REWRITE_TAC[d448_addpost] THEN DISCH_TAC THEN
  D448_CLOSE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The B digit: 0x33d4 .. 0x3418.                                            *)
(* ------------------------------------------------------------------------- *)

let D448_BSEG_TAC =
  SUBGOAL_THEN
   `wnaf_top448 8 m i = &2 * wnaf_top448 8 m (i + 1) + wnaf_digit 8 m i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WNAF_TOP448_STEP THEN ASM_ARITH_TAC; ALL_TAC] THEN
  D448_GHOST_TAC ["xb";"yb";"zb";"eb";"hb"] [816;880;944;1200;1264] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_accrep] o
    check (can (term_match []
      `d448_accrep ok Q (x:num,y:num,z:num,e:num,h:num)`) o concl)) THEN
  ARM_STEPS_TAC d448_x (1--2) THEN
  D448_DIGIT_TAC 3840 `8` `m:num` 2 THEN
  D448_CBZ_TAC `8` `m:num` 3 THEN
  ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
   [DMUL_PC_REWRITE_TAC 4 [ASSUME `wnaf_digit 8 m i = &0`] THEN
    D448_CLOSE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 4 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
  MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d448_x [5] THEN
  D448_TMUL_SIM (d448_tmul_args `eb:num` `hb:num`) 6 THEN
  D448_ABBREV_TAC 6 ["T5a"] [1008] THEN
  MP_TAC(SPECL [`ok:bool`;
                d448_ppt `wnaf_top448 5 n i` `&2 * wnaf_top448 8 m (i + 1)`;
                `xb:num`; `yb:num`; `zb:num`; `eb:num`; `hb:num`;
                `T5a:num`] D448_ACCREP_TMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x (7--8) THEN
  D448_DIGIT_TAC 3840 `8` `m:num` 8 THEN
  ARM_STEPS_TAC d448_x (10--13) THEN
  D448_SIGN_TAC `8` `m:num` `idx2:num` 13 THEN
  ARM_STEPS_TAC d448_x (14--16) THEN
  D448_REG_TAC `X1` 16 `word_add (word tables) (word(192 * idx2)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D448_BTAB_ADDR]) THEN
  ARM_STEPS_TAC d448_x [17] THEN
  FIRST_ASSUM(MP_TAC o SPEC `idx2:num` o
    MATCH_MP (INST [`word tables:int64`,`wpc:int64`;
                    `s17:armstate`,`s:armstate`]
                   D448_BTABLE_LEMMA)) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN STRIP_TAC THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      subst [off,`off:num`]
       `read (memory :> bytes(word_add (word tables) (word off),8 * 8)) s17`)))
   ["BXa",`192 * idx2`; "BYa",`192 * idx2 + 64`; "BKa",`192 * idx2 + 128`] THEN
  MAP_EVERY (fun v ->
    MP_TAC(SPECL [`72057594037927935`; `72058693549555711`; v]
                 D448_R56_BOUNDED_MONO) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) [`BXa:num`; `BKa:num`] THEN
  D448_SELB_SIM
   (d448_selb_args `word_add (word tables) (word(192 * idx2)):int64`
     [`BXa:num`; `BYa:num`; `BKa:num`] `wnaf_digit 8 m i < &0`) 18 THEN
  D448_ABBREV_TAC 18 ["SXb";"SKb"] [1072;1200] THEN
  MP_TAC(SPECL [`group_pow edwards448_group F_448 (2 * idx2 + 1)`;
                `BXa:num`; `BYa:num`; `BKa:num`; `SXb:num`; `SKb:num`;
                `wnaf_digit 8 m i < &0`] D448_BSEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x [19] THEN
  D448_MADD_SIM
   (d448_madd_args [`xb:num`; `yb:num`; `zb:num`; `T5a:num`; `SXb:num`;
                    `BYa:num`; `SKb:num`]) 20 THEN
  D448_ABBREV_TAC 20 ["X6a";"Y6a";"Z6a";"E6a";"H6a"]
    [816;880;944;1200;1264] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 5 n i`;
                `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 8 m i`;
                `idx2:num`; `xb:num`; `yb:num`; `zb:num`; `T5a:num`;
                `SXb:num`; `BYa:num`; `SKb:num`; `X6a:num`; `Y6a:num`;
                `Z6a:num`; `E6a:num`; `H6a:num`] D448_LOOP_BADD) THEN
  ASM_REWRITE_TAC[d448_maddpost] THEN DISCH_TAC THEN
  D448_CLOSE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The counter: 0x3418 .. 0x3424, the back edge and the exit.                *)
(* ------------------------------------------------------------------------- *)

let D448_NEXT_TAC =
  D448_GHOST_TAC ["xc";"yc";"zc";"ec";"hc"] [816;880;944;1200;1264] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP D448_ACCREP_PROJ) THEN
  ARM_STEPS_TAC d448_x (1--3) THEN
  D448_CLOSE_TAC[] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 449 ==> i < 2 EXP 64`] THEN
  ARITH_TAC;;

let D448_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  D448_GHOST_TAC ["xa";"ya";"za"] [816;880;944] THEN
  ARM_STEPS_TAC d448_x [1] THEN
  D448_CLOSE_TAC[];;

let D448_EXIT_TAC =
  D448_GHOST_TAC ["xa";"ya";"za"] [816;880;944] THEN
  ARM_STEPS_TAC d448_x [1] THEN
  D448_CLOSE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match []
    `d448_projrep ok Q (x:num,y:num,z:num)`) o concl)) THEN
  ASM_SIMP_TAC[WNAF_TOP448_0; ARITH; GROUP_ZPOW_POW];;

let D448_MAINLOOP_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `449` `pc + 0x3390` `pc + 0x3424` d448_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    D448_INIT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`]
    THEN ENSURES_SEQUENCE_TAC `pc + 0x3418` d448_m2 THEN CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC `pc + 0x33d4` d448_m1 THEN CONJ_TAC THENL
       [D448_PSEG_TAC; D448_BSEG_TAC];
      D448_NEXT_TAC];
    D448_BACK_TAC;
    D448_EXIT_TAC];;

let D448_MAINLOOP = time prove
 (d448_mainloop_goal, D448_MAINLOOP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The table of P, 0x9c .. 0x3344: the odd multiples P, 3 P, ..., 15 P       *)
(* of the input point at stackpointer + 1328.                                *)
(* ------------------------------------------------------------------------- *)

let D448_LOADPT_SIM off = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,off,d448_loadpt_mc,D448_LOADPT_CORRECT);;

let D448_TDMUL_SIM off = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,off,d448_tdmul_mc,D448_TDMUL_CORRECT);;

let D448_COPY_SIM i off = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,off,el i d448_copy_mcs,el i D448_COPY_CORRECTS);;

(* GROUP_POW_1 needs P in the group, so the facts on P are restated for     *)
(* group_pow P 1, as which P is entry 0 of the table.                       *)

let D448_TACCREP_POW1 = prove
 (`!ok P x y z t.
     (ok ==> P IN group_carrier edwards448_group) /\
     d448_taccrep ok P (x,y,z,t)
     ==> d448_taccrep ok (group_pow edwards448_group P 1) (x,y,z,t)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[d448_taccrep] THEN SIMP_TAC[]);;

let d448_pcoff off = mk_comb(`(+) (pc:num)`,mk_small_numeral off);;

let d448_gpow k =
  mk_comb(`group_pow edwards448_group P`,mk_small_numeral k);;

let D448_MONO_TAC a b v =
  MP_TAC(SPECL [a; b; v] D448_R56_BOUNDED_MONO) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC;;

(* The point load at off (state n): X, Y, E, H named with suffix sfx, then   *)
(* the multiplication T := E * H (states n + 1, n + 2) and the extended      *)
(* representation of P.                                                      *)

let D448_LOAD_TAC off n sfx =
  let v s = mk_var(s ^ sfx,`:num`) in
  D448_LOADPT_SIM off
   [`read X0 s`; `read SP s`; `pt:int64`; `x:num`; `y:num`; d448_pcoff off]
   n THEN
  D448_ABBREV_TAC n ["LX"^sfx; "LY"^sfx; "LE"^sfx; "LH"^sfx]
    [816;880;1200;1264] THEN
  D448_MONO_TAC `72057594037927935` `72058693549555711` (v "LX") THEN
  D448_MONO_TAC `72057594037927935` `72058693549555711` (v "LY") THEN
  D448_MONO_TAC `72057594037927935` `72057594037927939` (v "LE") THEN
  D448_MONO_TAC `72057594037927935` `216172782113783830` (v "LH") THEN
  ARM_STEPS_TAC d448_x [n+1] THEN
  D448_TMUL_SIM (d448_tmul_args (v "LE") (v "LH")) (n+2) THEN
  D448_ABBREV_TAC (n+2) ["LT"^sfx] [1008] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(a:int == b) (mod n)`) (concl th) &&
    free_in (v "LT") (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `x:num`; `y:num`; v "LX"; v "LY";
                `1`; v "LT"] D448_LOADPT_TACCREP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; v "LX"; v "LY"; `1`; v "LT"]
               D448_TACCREP_POW1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_taccrep] o
    check (can (term_match [] `d448_taccrep ok P (a:num,b:num,c:num,d:num)`)
           o concl));;

(* The d * T and the copy into entry i (code at off, states n, n + 1), for  *)
(* the extended representation of Q in (x, y, z, t); k named kn.            *)

let D448_ENTRY_TAC off i n q (x,y,z,t) kn =
  D448_TDMUL_SIM off [`read X0 s`; `read SP s`; t; d448_pcoff off] n THEN
  D448_ABBREV_TAC n [kn] [496] THEN
  D448_COPY_SIM i (off + 1208)
   [`read X0 s`; `read SP s`; x; y; mk_var(kn,`:num`); z;
    d448_pcoff (off + 1208)] (n+1) THEN
  MP_TAC(SPECL [`ok:bool`; q; x; y; z; t; mk_var(kn,`:num`)]
               D448_PENTRY_STORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* Block j = 0 .. 6: entry j + 1 := entry j + 2 P, states 15 + 10 j .. *)

let D448_BLOCK_TAC j (ax,ay,az,at) =
  let b = 15 + 10 * j and e = 0xe28 + 0x550 * j in
  let nm s = s ^ string_of_int (j + 1) in
  let v s = mk_var(nm s,`:num`) in
  ARM_STEPS_TAC d448_x [b; b+1] THEN
  D448_REG_TAC `X2` (b+1) `word_neg(word(bitval F)):int64`
   (ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0]) THEN
  ARM_STEPS_TAC d448_x [b+2] THEN
  D448_SELP_SIM
   (d448_selp_args `read X1 s` [`DX:num`; `DY:num`; `DK:num`; `DZ:num`] `F`)
   (b+3) THEN
  D448_ABBREV_TAC (b+3) [nm "SX"; nm "SK"] [1072;1200] THEN
  MP_TAC(SPECL [`ok:bool`; d448_gpow 2; `DX:num`; `DY:num`; `DK:num`;
                `DZ:num`; v "SX"; v "SK"; `F`] D448_PSEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x [b+4] THEN
  D448_ADD_SIM
   (d448_add_args [ax; ay; az; at; v "SX"; `DY:num`; v "SK"; `DZ:num`])
   (b+5) THEN
  D448_ABBREV_TAC (b+5) [nm "AX"; nm "AY"; nm "AZ"; nm "AE"; nm "AH"]
    [816;880;944;1200;1264] THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`ok:bool`; `P:int#int`; mk_small_numeral j; ax; ay; az; at;
           v "SX"; `DY:num`; v "SK"; `DZ:num`; v "AX"; v "AY"; v "AZ";
           v "AE"; v "AH"] D448_PRE_ADD)) THEN
  ASM_REWRITE_TAC[d448_addpost] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x [b+6] THEN
  D448_TMUL_SIM (d448_tmul_args (v "AE") (v "AH")) (b+7) THEN
  D448_ABBREV_TAC (b+7) [nm "AT"] [1008] THEN
  MP_TAC(SPECL [`ok:bool`; d448_gpow (2 * j + 3); v "AX"; v "AY"; v "AZ";
                v "AE"; v "AH"; v "AT"] D448_ACCREP_TMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  D448_ENTRY_TAC e (j + 1) (b+8) (d448_gpow (2 * j + 3))
    (v "AX",v "AY",v "AZ",v "AT") (nm "AK");;

let d448_precomp_goal =
 `!ok P x y pt tables pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (pt,112) (stackpointer,4336) /\
     paired (modular_decode (448,p_448)) (x,y) = P /\
     (ok ==> P IN group_carrier edwards448_group)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x9c) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 4312))) s =
               pt /\
               bignum_from_memory (pt,7) s = x /\
               bignum_from_memory (word_add pt (word 56),7) s = y)
          (\s. read PC s = word(pc + 0x3344) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               d448_ptable ok P
                (read (memory :> bytes(word_add stackpointer (word 1328),2048))
                      s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3376)])`;;

let D448_PTABLE_FINAL_TAC n =
  let s = dmul_state n in
  let ptv = vsubst [s,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 1328),2048)) s` in
  REWRITE_TAC[d448_ptable] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun i ->
    MP_TAC(REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
     (SPECL [`stackpointer:int64`; `1328`; ptv; mk_small_numeral i; s]
            D448_READ_PENTRY)))) (0--7) THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  ASM_REWRITE_TAC[];;

let D448_PRECOMP_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  (* P, its extended form and entry 0 *)
  D448_LOAD_TAC 0x9c 1 "" THEN
  D448_ENTRY_TAC 0x218 0 4 `group_pow edwards448_group P 1`
    (`LX:num`,`LY:num`,`1`,`LT:num`) "K0" THEN
  (* 2 P into entry 7 *)
  ARM_STEPS_TAC d448_x [6] THEN
  D448_DBL_SIM (d448_dbl_args `LX:num` `LY:num` `1`) 7 THEN
  D448_ABBREV_TAC 7 ["DX";"DY";"DZ";"DE";"DH"] [816;880;944;1200;1264] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `LX:num`; `LY:num`; `1`; `LT:num`;
                `DX:num`; `DY:num`; `DZ:num`; `DE:num`; `DH:num`]
               D448_PRE_DBL) THEN
  ASM_REWRITE_TAC[d448_dblpost] THEN DISCH_TAC THEN
  ARM_STEPS_TAC d448_x [8] THEN
  D448_TMUL_SIM (d448_tmul_args `DE:num` `DH:num`) 9 THEN
  D448_ABBREV_TAC 9 ["DT"] [1008] THEN
  MP_TAC(SPECL [`ok:bool`; d448_gpow 2; `DX:num`; `DY:num`; `DZ:num`;
                `DE:num`; `DH:num`; `DT:num`] D448_ACCREP_TMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  D448_ENTRY_TAC 0x75c 7 10 (d448_gpow 2)
    (`DX:num`,`DY:num`,`DZ:num`,`DT:num`) "DK" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_pentry] o
    check (can (term_match [] `d448_pentry ok Q (a:num,b:num,c:num,d:num)`)
           o concl) o
    check (free_in `DK:num` o concl)) THEN
  (* P again *)
  D448_LOAD_TAC 0xc98 12 "2" THEN
  (* the odd multiples 3 P, ..., 15 P into entries 1, ..., 7 *)
  D448_BLOCK_TAC 0 (`LX2:num`,`LY2:num`,`1`,`LT2:num`) THEN
  EVERY (map (fun j ->
    let v s = mk_var(s ^ string_of_int j,`:num`) in
    D448_BLOCK_TAC j (v "AX",v "AY",v "AZ",v "AT")) (1--6)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D448_PTABLE_FINAL_TAC 84;;

let D448_PRECOMP = time prove
 (d448_precomp_goal, D448_PRECOMP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of the computation as a lemma on the whole code.                  *)
(* ------------------------------------------------------------------------- *)

let D448_TOZINV_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x3428,d448_tozinv_mc,D448_TOZINV_CORRECT);;
let D448_INV_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0xae40,bignum_inv_p448_mc,
   BIGNUM_INV_P448_SUBROUTINE_CORRECT);;
let D448_FMUL_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x34e8,d448_final_mc,D448_FINAL_MUL_CORRECT);;
let D448_TO7A_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x34e8,d448_final_mc,D448_TO7A_CORRECT);;
let D448_TO7B_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x34e8,d448_final_mc,D448_TO7B_CORRECT);;

let d448_final_goal =
 `!ok Q x y z res tables pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (res,112) (word pc,0xc228) /\
     nonoverlapping (res,112) (stackpointer,4336) /\
     d448_projrep ok Q (x,y,z)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x3428) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 4304))) s =
               res /\
               bignum_from_memory (word_add stackpointer (word 816),8) s = x /\
               bignum_from_memory (word_add stackpointer (word 880),8) s = y /\
               bignum_from_memory (word_add stackpointer (word 944),8) s = z)
          (\s. read PC s = word(pc + 0x4018) /\
               (ok ==> bignum_pair_from_memory(res,7) s =
                       paired (modular_encode (448,p_448)) Q))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,112);
                      memory :> bytes(stackpointer,1384)])`;;

let D448_FINAL_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[d448_projrep] o
    check (can (term_match [] `d448_projrep ok Q (x:num,y:num,z:num)`) o
           concl)) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  D448_TOZINV_SIM [`read SP s`; `read X0 s`; `z:num`; `pc + 0x3428`] 1 THEN
  ABBREV_TAC `zw = read (memory :> bytes
    (word_add stackpointer (word 1328),8 * 7)) s1` THEN
  ARM_STEPS_TAC d448_x (2--4) THEN
  D448_INV_SIM [`read X0 s`; `read X1 s`; `zw:num`; `pc + 0xae40`;
                `read SP s`; `read X30 s`] 5 THEN
  ABBREV_TAC `zi = if p_448 divides zw then 0 else inverse_mod p_448 zw` THEN
  ARM_STEPS_TAC d448_x [6] THEN
  D448_FMUL_SIM [`read SP s`; `read X0 s`; `x:num`; `y:num`; `zi:num`;
                 `res:int64`; `pc + 0x34e8`] 7 THEN
  ABBREV_TAC `xz = read (memory :> bytes
    (word_add stackpointer (word 496),8 * 8)) s7` THEN
  ABBREV_TAC `yz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s7` THEN
  D448_TO7A_SIM [`read SP s`; `xz:num`; `res:int64`; `pc + 0x34e8`] 8 THEN
  D448_TO7B_SIM [`read SP s`; `yz:num`; `res:int64`; `pc + 0x34e8`] 9 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `ok:bool`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:num`) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC C448_AFFINE THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `w:num`; `zw:num`] THEN
  ASM_REWRITE_TAC[];;

let D448_FINAL = time prove
 (d448_final_goal, D448_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main code, 0x1c .. 0x4018, from the lemmas on          *)
(* the table of P, the main loop and the end.                                *)
(* ------------------------------------------------------------------------- *)

let D448_WORDLIST8_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;word 0] =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC);;

let D448_RECODE_SIM = ARM_SUBROUTINE_SIM_TAC
  (d448_cmc,d448_x,0x4038,d448_recode_mc,D448_LOCAL_RECODE_CORRECT);;

let D448_CORRECT_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`; `n:num`;
    `x:num`; `y:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              D448_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[bignum_pair_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN STRIP_TAC THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN BIGNUM_TERMRANGE_TAC `7` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 448 /\ m < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `448 = 64 * 7`]; ALL_TAC] THEN
  ABBREV_TAC `P = paired (modular_decode (448,p_448)) (x,y)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 7)) s0` THEN
  ARM_STEPS_TAC d448_x (1--20) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 1328),8 * 8)) s20 = n /\
    read (memory :> bytes(word_add stackpointer (word 1392),8 * 8)) s20 = m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[D448_WORDLIST8_0];
    ALL_TAC] THEN
  ARM_STEPS_TAC d448_x (21--24) THEN
  D448_RECODE_SIM [`read X0 s`; `read X1 s`; `5`; `n:num`; `pc + 0x4038`;
                   `read X30 s`] 25 THEN
  ARM_STEPS_TAC d448_x (26--29) THEN
  D448_RECODE_SIM [`read X0 s`; `read X1 s`; `8`; `m:num`; `pc + 0x4038`;
                   `read X30 s`] 30 THEN
  ARM_STEPS_TAC d448_x (31--32) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC d448_x (33--34) THEN
  DMUL_LOCAL_SIM_TAC (d448_x,D448_PRECOMP)
   [`P IN group_carrier edwards448_group`; `P:int#int`; `x:num`; `y:num`;
    `point:int64`; `tables:num`; `pc:num`; `stackpointer:int64`] 35 THEN
  ABBREV_TAC `ptv = read (memory :> bytes(word_add stackpointer (word 1328),
                                          2048)) s35` THEN
  DMUL_LOCAL_SIM_TAC (d448_x,D448_MAINLOOP)
   [`P IN group_carrier edwards448_group`; `P:int#int`; `n:num`; `m:num`;
    `ptv:num`; `tables:num`; `pc:num`; `stackpointer:int64`] 36 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MAP_EVERY (fun (nm,off) ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      subst [mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 8)) s36`)))
   ["xf",816; "yf",880; "zf",944] THEN
  DMUL_LOCAL_SIM_TAC (d448_x,D448_FINAL)
   [`P IN group_carrier edwards448_group`;
    `group_mul edwards448_group (group_pow edwards448_group P n)
                                (group_pow edwards448_group F_448 m)`;
    `xf:num`; `yf:num`; `zf:num`; `res:int64`; `tables:num`; `pc:num`;
    `stackpointer:int64`] 37 THEN
  ENSURES_FINAL_STATE_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p1:int`; `p2:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_imp(concl th) && can (term_match [] `p IN group_carrier G`)
                              (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT = time prove
 (`!res scalar point bscalar n xy m tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x8c)) /\
    ALL (nonoverlapping (stackpointer,4336))
        [(word pc,0xc228); (word tables,12288); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0xc228)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read PC s = word(pc + 0x1c) /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read SP s = word_add stackpointer (word 304) /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              bignum_from_memory (scalar,7) s = n /\
              bignum_pair_from_memory (point,7) s = xy /\
              bignum_from_memory (bscalar,7) s = m)
         (\s. read PC s = word(pc + 0x4018) /\
              !P. P IN group_carrier edwards448_group /\
                  paired (modular_decode (448,p_448)) xy = P
                  ==> bignum_pair_from_memory(res,7) s =
                      paired (modular_encode (448,p_448))
                       (group_mul edwards448_group
                         (group_pow edwards448_group P n)
                         (group_pow edwards448_group F_448 m)))
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                     X29; X30] ,,
          MAYCHANGE [memory :> bytes(res,112);
                     memory :> bytes(stackpointer,4336)])`,
  D448_CORRECT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_CORRECT =
  time prove
 (`!res scalar point bscalar n xy m tables pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x8c)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4432),4432))
        [(word pc,0xc228); (word tables,12288); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0xc228)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read PC s = word pc /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data /\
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
            memory :> bytes(word_sub stackpointer (word 4432),4432)])`,
  REWRITE_TAC[D448_BYTES_LOADED_DATA; fst d448_x] THEN
  ARM_ADD_RETURN_STACK_TAC d448_x
   (REWRITE_RULE[D448_BYTES_LOADED_DATA; fst d448_x]
     EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 4432);;

(* ------------------------------------------------------------------------- *)
(* Memory safety (the code is not constant-time). First the                  *)
(* constant-time and memory safety of the local subroutines and of           *)
(* the pieces of the main code (by PROVE_SAFETY_SPEC_TAC), then their        *)
(* memory safety parts alone.                                                *)
(* ------------------------------------------------------------------------- *)

(* The safety goal of a piece from the goal corr of its correctness lemma.   *)
(* ptrs are the quantified variables kept (in order); the others are         *)
(* dropped with the hypotheses and precondition conjuncts mentioning them,   *)
(* and the postcondition is the PC part of the original one and the memory   *)
(* accesses within rd (reads) and wr (writes).                               *)

let d448_safe_goal corr ptrs rd wr =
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

(* The memory safety part alone (from DMUL_MEMSAFE_OF_SAFE of the P-384    *)
(* double scalar multiplication).                                          *)

let D448_MEMSAFE_OF_SAFE th =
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

let d448_sub_regions = `[st:int64,512; stackpointer:int64,512]`;;

let d448_sub_safe_goal corr =
  d448_safe_goal corr
   [`st:int64`; `stackpointer:int64`; `pc:num`; `returnaddress:int64`]
   d448_sub_regions d448_sub_regions;;

let d448_dbl_safe_goal =
  d448_sub_safe_goal
    (d448_dbl_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl_mc`);;
let d448_tmul_safe_goal =
  d448_sub_safe_goal
    (d448_tmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul_mc`);;
let d448_add_safe_goal =
  d448_sub_safe_goal
    (d448_add_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_add_mc`);;
let d448_madd_safe_goal =
  d448_sub_safe_goal
    (d448_madd_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_madd_mc`);;

let d448_selp_safe_goal =
  d448_safe_goal
    (d448_selp_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_selp_mc`)
   [`st:int64`; `tab:int64`; `pc:num`; `returnaddress:int64`]
   `[tab:int64,256; word_add (st:int64) (word 256),256]`
   `[word_add (st:int64) (word 256),256]`;;

let d448_selb_safe_goal =
  d448_safe_goal
    (d448_selb_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_selb_mc`)
   [`st:int64`; `tab:int64`; `pc:num`; `returnaddress:int64`]
   `[tab:int64,192; word_add (st:int64) (word 256),192]`
   `[word_add (st:int64) (word 256),192]`;;

let d448_loadpt_safe_goal =
  d448_safe_goal
    (d448_loadpt_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_loadpt_mc`)
   [`st:int64`; `stackpointer:int64`; `pt:int64`; `pc:num`]
   `[pt:int64,112; word_add (stackpointer:int64) (word 4008),8;
     st:int64,512]`
   `[st:int64,512]`;;

let d448_tdmul_safe_goal =
  d448_safe_goal
    (d448_tdmul_goal `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tdmul_mc`)
   [`st:int64`; `stackpointer:int64`; `pc:num`]
   `[st:int64,256; stackpointer:int64,512]`
   `[stackpointer:int64,512]`;;

let d448_copy_safe_goal i =
  let e = 1024 + 256 * i in
  d448_safe_goal (d448_copy_goal (lhs(concl(el i d448_copy_mcs))) e)
   [`st:int64`; `stackpointer:int64`; `pc:num`]
   `[st:int64,192; word_add (stackpointer:int64) (word 192),64]`
   (subst [mk_small_numeral e,`e0:num`]
     `[word_add (stackpointer:int64) (word e0),256]`);;

let d448_tozinv_safe_goal =
  d448_safe_goal
   (d448_offs
     (c448_tozinv_goal
       `edwards448_scalarmuldouble_VARIABLE_TIME_alt_tozinv_mc` 128))
   [`stackpointer:int64`; `st:int64`; `pc:num`]
   `[word_add (st:int64) (word 128),64]`
   `[word_add (stackpointer:int64) (word 1024),56]`;;

let d448_final_safe_goal =
 `exists f_events.
   forall e stackpointer st res pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,2864) (stackpointer,512) /\
     nonoverlapping (st,128) (stackpointer,512) /\
     nonoverlapping (word pc,2864) (res,112)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 edwards448_scalarmuldouble_VARIABLE_TIME_alt_final_mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes64(word_add stackpointer (word 4000))) s =
               res /\
               read events s = e)
          (\s. read PC s = word(pc + 2864) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events stackpointer st res pc /\
                  memaccess_inbounds e2
                   [st,128; stackpointer,512;
                    word_add stackpointer (word 1024),56;
                    word_add stackpointer (word 4000),8]
                   [stackpointer,512; res,112]))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(res,112)])`;;

let D448_SELP_SAFE = time prove
 (d448_selp_safe_goal, PROVE_SAFETY_SPEC_TAC D448_SELP_EXEC);;

let D448_SELB_SAFE = time prove
 (d448_selb_safe_goal, PROVE_SAFETY_SPEC_TAC D448_SELB_EXEC);;

let D448_TMUL_SAFE = time prove
 (d448_tmul_safe_goal, PROVE_SAFETY_SPEC_TAC D448_TMUL_EXEC);;

let D448_LOADPT_SAFE = time prove
 (d448_loadpt_safe_goal, PROVE_SAFETY_SPEC_TAC D448_LOADPT_EXEC);;

let D448_TDMUL_SAFE = time prove
 (d448_tdmul_safe_goal, PROVE_SAFETY_SPEC_TAC D448_TDMUL_EXEC);;

let D448_COPY_SAFES =
  map (fun i -> time prove
        (d448_copy_safe_goal i, PROVE_SAFETY_SPEC_TAC (el i D448_COPY_EXECS)))
      (0--7);;

let D448_TOZINV_SAFE = time prove
 (d448_tozinv_safe_goal, PROVE_SAFETY_SPEC_TAC D448_TOZINV_EXEC);;

let D448_FINAL_SAFE = time prove
 (d448_final_safe_goal, PROVE_SAFETY_SPEC_TAC D448_FINAL_EXEC);;

let D448_DBL_SAFE = time prove
 (d448_dbl_safe_goal, PROVE_SAFETY_SPEC_TAC D448_DBL_EXEC);;

let D448_ADD_SAFE = time prove
 (d448_add_safe_goal, PROVE_SAFETY_SPEC_TAC D448_ADD_EXEC);;

let D448_MADD_SAFE = time prove
 (d448_madd_safe_goal, PROVE_SAFETY_SPEC_TAC D448_MADD_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The memory safety of the segments (table of P, main loop, end)            *)
(* and of the main code, from the memory safety parts of the piece           *)
(* safety theorems.                                                          *)
(* ------------------------------------------------------------------------- *)

let D448_DBL_MS = D448_MEMSAFE_OF_SAFE D448_DBL_SAFE;;
let D448_TMUL_MS = D448_MEMSAFE_OF_SAFE D448_TMUL_SAFE;;
let D448_ADD_MS = D448_MEMSAFE_OF_SAFE D448_ADD_SAFE;;
let D448_MADD_MS = D448_MEMSAFE_OF_SAFE D448_MADD_SAFE;;
let D448_SELP_MS = D448_MEMSAFE_OF_SAFE D448_SELP_SAFE;;
let D448_SELB_MS = D448_MEMSAFE_OF_SAFE D448_SELB_SAFE;;
let D448_LOADPT_MS = D448_MEMSAFE_OF_SAFE D448_LOADPT_SAFE;;
let D448_TDMUL_MS = D448_MEMSAFE_OF_SAFE D448_TDMUL_SAFE;;
let D448_COPY_MSS = map D448_MEMSAFE_OF_SAFE D448_COPY_SAFES;;
let D448_TOZINV_MS = D448_MEMSAFE_OF_SAFE D448_TOZINV_SAFE;;
let D448_FINAL_MS = D448_MEMSAFE_OF_SAFE D448_FINAL_SAFE;;
let D448_INV_MS = D448_MEMSAFE_OF_SAFE BIGNUM_INV_P448_SUBROUTINE_SAFE;;

(* ------------------------------------------------------------------------- *)
(* Simulation of the pieces and subroutines, with the current trace.         *)
(* ------------------------------------------------------------------------- *)

(* The trace in the state before the call is normalized first, as the       *)
(* instantiated precondition is (e.g. a digit address sp + 3376 + i).       *)

let D448_MS_SIM off mc th args =
  let simtac = ARM_SUBROUTINE_SIM_TAC (d448_cmc,d448_x,off,mc,th)
                (`read events s`::args) in
  fun n -> DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN simtac n;;

let d448_sub_ms_args off =
  [d448_st; `read SP s`; mk_comb(`(+) (pc:num)`,mk_small_numeral off);
   `read X30 s`];;

let D448_DBL_MS_SIM =
  D448_MS_SIM 0x40a4 d448_dbl_mc D448_DBL_MS (d448_sub_ms_args 0x40a4);;
let D448_TMUL_MS_SIM =
  D448_MS_SIM 0x5ebc d448_tmul_mc D448_TMUL_MS (d448_sub_ms_args 0x5ebc);;
let D448_ADD_MS_SIM =
  D448_MS_SIM 0x633c d448_add_mc D448_ADD_MS (d448_sub_ms_args 0x633c);;
let D448_MADD_MS_SIM =
  D448_MS_SIM 0x89fc d448_madd_mc D448_MADD_MS (d448_sub_ms_args 0x89fc);;
let D448_SELP_MS_SIM =
  D448_MS_SIM 0xac40 d448_selp_mc D448_SELP_MS
   [`read X0 s`; `read X1 s`; `pc + 0xac40`; `read X30 s`];;
let D448_SELB_MS_SIM =
  D448_MS_SIM 0xad50 d448_selb_mc D448_SELB_MS
   [`read X0 s`; `read X1 s`; `pc + 0xad50`; `read X30 s`];;
let D448_LOADPT_MS_SIM off =
  D448_MS_SIM off d448_loadpt_mc D448_LOADPT_MS
   [`read X0 s`; `read SP s`; `pt:int64`; d448_pcoff off];;
let D448_TDMUL_MS_SIM off =
  D448_MS_SIM off d448_tdmul_mc D448_TDMUL_MS
   [`read X0 s`; `read SP s`; d448_pcoff off];;
let D448_COPY_MS_SIM i off =
  D448_MS_SIM off (el i d448_copy_mcs) (el i D448_COPY_MSS)
   [`read X0 s`; `read SP s`; d448_pcoff off];;

(* Discharge of the memory safety of a trace: as DMUL_DISCHARGE_MEMSAFE_TAC  *)
(* but also with the containments proved from the assumptions (for the       *)
(* table entries at symbolic indices).                                       *)

let D448_MEMACCESS_VAR_TAC:tactic = fun (asl,w) ->
  let v = hd(snd(strip_comb w)) in
  if not (is_var v) then failwith "D448_MEMACCESS_VAR_TAC" else
  let th = snd(find (fun (_,th) ->
     let c = concl th in
     try let f,a = strip_comb c in
         fst(dest_const f) = "memaccess_inbounds" && hd a = v
     with Failure _ -> false) asl) in
  (MP_TAC th THEN MATCH_MP_TAC MEMACCESS_INBOUNDS_CONTAINED THEN
   REWRITE_TAC[ALL; EX; contained] THEN REPEAT CONJ_TAC THEN
   REPEAT((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
          CONTAINED_ASM_TAC) THEN NO_TAC) (asl,w);;

let D448_MEMACCESS_PIECE_TAC =
  DMUL_MEMACCESS_VAR_TAC ORELSE D448_MEMACCESS_VAR_TAC ORELSE
  (DISCHARGE_CONCRETE_MEMACCESS_INBOUNDS_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC[memaccess_inbounds; memaccess_inbounds_def;
               ALL; EX; FST; SND] THEN
   REPEAT CONJ_TAC THEN
   REPEAT ((DISJ1_TAC THEN CONTAINED_ASM_TAC) ORELSE DISJ2_TAC ORELSE
           CONTAINED_ASM_TAC) THEN NO_TAC);;

let D448_DISCHARGE_MEMSAFE_TAC:tactic =
  fun (asl,w) ->
    let v,bod = dest_exists w in
    let eqn = lhand bod in
    let etm = rand(rand eqn) and evs = lhs eqn in
    let wit = DMUL_E2_WITNESS etm evs in
    (EXISTS_TAC wit THEN CONJ_TAC THENL
      [REWRITE_TAC[APPEND; GSYM APPEND_ASSOC];
       REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
       D448_MEMACCESS_PIECE_TAC]) (asl,w);;

let D448_MEMSAFE_CONJ_TAC:tactic =
  let evty = `:(uarch_event)list` in
  fun (asl,w) ->
    let x = find (fun c -> is_exists c && type_of(fst(dest_exists c)) = evty)
                 (conjuncts w) in
    (SUBGOAL_THEN x MP_TAC THENL
      [D448_DISCHARGE_MEMSAFE_TAC;
       DISCH_THEN(fun th -> REWRITE_TAC[th])]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The precomputation, 0x9c .. 0x3344.                                       *)
(* ------------------------------------------------------------------------- *)

let d448_precomp_ms_goal =
 `!pt pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (pt,112) (stackpointer,4336)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x9c) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 4312))) s =
               pt /\
               read events s = e)
          (\s. read PC s = word(pc + 0x3344) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [pt,112; stackpointer,4336]
                                       [stackpointer,4336])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,3376)])`;;

let D448_PRECOMP_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  (* P, its extended form and entry 0 *)
  D448_LOADPT_MS_SIM 0x9c 1 THEN ARM_STEPS_TAC d448_x [2] THEN
  D448_TMUL_MS_SIM 3 THEN
  D448_TDMUL_MS_SIM 0x218 4 THEN D448_COPY_MS_SIM 0 (0x218 + 1208) 5 THEN
  (* 2 P into entry 7 *)
  ARM_STEPS_TAC d448_x [6] THEN D448_DBL_MS_SIM 7 THEN
  ARM_STEPS_TAC d448_x [8] THEN D448_TMUL_MS_SIM 9 THEN
  D448_TDMUL_MS_SIM 0x75c 10 THEN D448_COPY_MS_SIM 7 (0x75c + 1208) 11 THEN
  (* P again *)
  D448_LOADPT_MS_SIM 0xc98 12 THEN ARM_STEPS_TAC d448_x [13] THEN
  D448_TMUL_MS_SIM 14 THEN
  (* the odd multiples 3 P, ..., 15 P into entries 1, ..., 7 *)
  EVERY (map (fun j ->
    let b = 15 + 10 * j and e = 0xe28 + 0x550 * j in
    ARM_STEPS_TAC d448_x [b; b+1; b+2] THEN D448_SELP_MS_SIM (b+3) THEN
    ARM_STEPS_TAC d448_x [b+4] THEN D448_ADD_MS_SIM (b+5) THEN
    ARM_STEPS_TAC d448_x [b+6] THEN D448_TMUL_MS_SIM (b+7) THEN
    D448_TDMUL_MS_SIM e (b+8) THEN D448_COPY_MS_SIM (j + 1) (e + 1208) (b+9))
   (0--6)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D448_DISCHARGE_MEMSAFE_TAC;;

let D448_PRECOMP_MS = time prove
 (d448_precomp_ms_goal, D448_PRECOMP_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main loop, 0x3344 .. 0x3428.                                          *)
(* ------------------------------------------------------------------------- *)

let d448_ms_mframe =
 `read SP s = word_add stackpointer (word 304) /\
  read X0 s = word_add stackpointer (word 816) /\
  read (memory :> bytes64(word_add stackpointer (word 4320))) s =
    word tables /\
  read (memory :> bytes(word_add stackpointer (word 3376),449)) s =
    wnaf_bytes 5 n 449 /\
  read (memory :> bytes(word_add stackpointer (word 3840),449)) s =
    wnaf_bytes 8 m 449`;;

let d448_ms_ev =
 `exists ea. read events s = APPEND ea e /\
             memaccess_inbounds ea [word tables,12288; stackpointer,4336]
                                   [stackpointer,4336]`;;

let d448_ms_loopinv =
  let body = subst [d448_ms_mframe,`fr:bool`; d448_ms_ev,`ev:bool`]
   `(fr /\
     read (memory :> bytes64(word_add stackpointer (word 4328))) s =
       word_sub (word i) (word 1) /\
     ev) /\
    (read CF s <=> ~(i = 0))` in
  list_mk_abs([`i:num`; `s:armstate`],body);;

let d448_ms_mid =
  let body = subst [d448_ms_mframe,`fr:bool`; d448_ms_ev,`ev:bool`]
   `fr /\
    read (memory :> bytes64(word_add stackpointer (word 4328))) s = word i /\
    ev` in
  mk_abs(`s:armstate`,body);;

let d448_mainloop_ms_goal =
  let body = subst [mk_abs(`s:armstate`,d448_ms_mframe),`fr:armstate->bool`]
   `aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (stackpointer,4336) (word tables,12288)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x3344) /\
               fr s /\
               read events s = e)
          (\s. read PC s = word(pc + 0x3428) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,12288; stackpointer,4336]
                                       [stackpointer,4336])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,1328);
                      memory :> bytes(word_add stackpointer (word 4328),8)])`
  in
  let body' = rand(concl(TOP_DEPTH_CONV BETA_CONV body)) in
  list_mk_forall
   ([`n:num`; `m:num`; `tables:num`; `pc:num`; `stackpointer:int64`;
     `e:(uarch_event)list`],body');;

let D448_MS_CLOSE_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN D448_MEMSAFE_CONJ_TAC;;

let D448_MS_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC d448_x (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN D448_MEMSAFE_CONJ_TAC;;

let D448_MS_PSEG_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d448_x [1] THEN D448_DBL_MS_SIM 2 THEN
  ARM_STEPS_TAC d448_x (3--4) THEN
  D448_DIGIT_TAC 3376 `5` `n:num` 4 THEN
  D448_CBZ_TAC `5` `n:num` 5 THEN
  ASM_CASES_TAC `wnaf_digit 5 n i = &0` THENL
   [DMUL_PC_REWRITE_TAC 6 [ASSUME `wnaf_digit 5 n i = &0`] THEN
    D448_MS_CLOSE_TAC;
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 6 [ASSUME `~(wnaf_digit 5 n i = &0)`] THEN
  MP_TAC(SPECL [`5`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d448_x [7] THEN D448_TMUL_MS_SIM 8 THEN
  ARM_STEPS_TAC d448_x (9--10) THEN
  D448_DIGIT_TAC 3376 `5` `n:num` 10 THEN
  ARM_STEPS_TAC d448_x (12--15) THEN
  D448_SIGN_TAC `5` `n:num` `idx:num` 15 THEN
  ARM_STEPS_TAC d448_x (16--17) THEN
  D448_REG_TAC `X1` 17 `word_add stackpointer (word(1328 + 256 * idx)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D448_PTAB_ADDR]) THEN
  ARM_STEPS_TAC d448_x [18] THEN D448_SELP_MS_SIM 19 THEN
  ARM_STEPS_TAC d448_x [20] THEN D448_ADD_MS_SIM 21 THEN
  D448_MS_CLOSE_TAC;;

let D448_MS_BSEG_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d448_x (1--2) THEN
  D448_DIGIT_TAC 3840 `8` `m:num` 2 THEN
  D448_CBZ_TAC `8` `m:num` 3 THEN
  ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
   [DMUL_PC_REWRITE_TAC 4 [ASSUME `wnaf_digit 8 m i = &0`] THEN
    D448_MS_CLOSE_TAC;
    ALL_TAC] THEN
  DMUL_PC_REWRITE_TAC 4 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
  MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `idx2:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  ARM_STEPS_TAC d448_x [5] THEN D448_TMUL_MS_SIM 6 THEN
  ARM_STEPS_TAC d448_x (7--8) THEN
  D448_DIGIT_TAC 3840 `8` `m:num` 8 THEN
  ARM_STEPS_TAC d448_x (10--13) THEN
  D448_SIGN_TAC `8` `m:num` `idx2:num` 13 THEN
  ARM_STEPS_TAC d448_x (14--16) THEN
  D448_REG_TAC `X1` 16 `word_add (word tables) (word(192 * idx2)):int64`
   (ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[D448_BTAB_ADDR]) THEN
  ARM_STEPS_TAC d448_x [17] THEN D448_SELB_MS_SIM 18 THEN
  ARM_STEPS_TAC d448_x [19] THEN D448_MADD_MS_SIM 20 THEN
  D448_MS_CLOSE_TAC;;

let D448_MS_NEXT_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d448_x (1--3) THEN
  D448_MS_CLOSE_TAC THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT;
               ARITH_RULE `i < 449 ==> i < 2 EXP 64`] THEN
  ARITH_TAC;;

let D448_MS_BACK_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d448_x [1] THEN D448_MS_CLOSE_TAC;;

let D448_MS_EXIT_TAC =
  ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
  ARM_STEPS_TAC d448_x [1] THEN D448_MS_CLOSE_TAC;;

let D448_MAINLOOP_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `449` `pc + 0x3390` `pc + 0x3424` d448_ms_loopinv
  THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    D448_MS_INIT_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE `word_sub (word (i + 1)) (word 1):int64 = word i`]
    THEN ENSURES_SEQUENCE_TAC `pc + 0x3418` d448_ms_mid THEN CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC `pc + 0x33d4` d448_ms_mid THEN CONJ_TAC THENL
       [D448_MS_PSEG_TAC; D448_MS_BSEG_TAC];
      D448_MS_NEXT_TAC];
    D448_MS_BACK_TAC;
    D448_MS_EXIT_TAC];;

let D448_MAINLOOP_MS = time prove
 (d448_mainloop_ms_goal, D448_MAINLOOP_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end, 0x3428 .. 0x4018.                                                *)
(* ------------------------------------------------------------------------- *)

let D448_TOZINV_MS_SIM =
  D448_MS_SIM 0x3428 d448_tozinv_mc D448_TOZINV_MS
   [`read SP s`; `read X0 s`; `pc + 0x3428`];;
let D448_INV_MS_SIM =
  D448_MS_SIM 0xae40 bignum_inv_p448_mc D448_INV_MS
   [`read X0 s`; `read X1 s`; `pc + 0xae40`; `read SP s`; `read X30 s`];;
let D448_FINAL_MS_SIM =
  D448_MS_SIM 0x34e8 d448_final_mc D448_FINAL_MS
   [`read SP s`; `read X0 s`; `res:int64`; `pc + 0x34e8`];;

let d448_final_ms_goal =
 `!res pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4336) (word pc,0xc228) /\
     nonoverlapping (res,112) (word pc,0xc228) /\
     nonoverlapping (res,112) (stackpointer,4336)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
               read PC s = word(pc + 0x3428) /\
               read SP s = word_add stackpointer (word 304) /\
               read X0 s = word_add stackpointer (word 816) /\
               read (memory :> bytes64(word_add stackpointer (word 4304))) s =
               res /\
               read events s = e)
          (\s. read PC s = word(pc + 0x4018) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,4336]
                                       [res,112; stackpointer,4336])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,112);
                      memory :> bytes(stackpointer,1384)])`;;

let D448_FINAL_MS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  D448_TOZINV_MS_SIM 1 THEN ARM_STEPS_TAC d448_x (2--4) THEN
  D448_INV_MS_SIM 5 THEN ARM_STEPS_TAC d448_x [6] THEN
  D448_FINAL_MS_SIM 7 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D448_DISCHARGE_MEMSAFE_TAC;;

let D448_FINAL_MS_SEG = time prove
 (d448_final_ms_goal, D448_FINAL_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main code, 0x1c .. 0x4018.                                            *)
(* ------------------------------------------------------------------------- *)

let D448_RECODE_MS_SIM wtm ktm =
  let simtac = ARM_SUBROUTINE_SIM_TAC
    (d448_cmc,d448_x,0x4038,d448_recode_mc,D448_LOCAL_RECODE_MEMSAFE)
    [`read X0 s`; `read X1 s`; wtm; ktm; `pc + 0x4038`; `read X30 s`;
     `read events s`] in
  fun n -> DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN simtac n;;

let D448_MS_TAC =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              D448_BYTES_LOADED_DATA] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,7)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,7)` THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN BIGNUM_TERMRANGE_TAC `7` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 448 /\ m < 2 EXP 448` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `448 = 64 * 7`]; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 7)) s0` THEN
  ARM_STEPS_TAC d448_x (1--20) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 1328),8 * 8)) s20 = n /\
    read (memory :> bytes(word_add stackpointer (word 1392),8 * 8)) s20 = m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[D448_WORDLIST8_0];
    ALL_TAC] THEN
  ARM_STEPS_TAC d448_x (21--24) THEN
  D448_RECODE_MS_SIM `5` `n:num` 25 THEN
  ARM_STEPS_TAC d448_x (26--29) THEN
  D448_RECODE_MS_SIM `8` `m:num` 30 THEN
  ARM_STEPS_TAC d448_x (31--32) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC d448_x (33--34) THEN
  DMUL_LOCAL_MS_SIM_TAC (d448_x,D448_PRECOMP_MS)
   [`point:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 35 THEN
  DMUL_LOCAL_MS_SIM_TAC (d448_x,D448_MAINLOOP_MS)
   [`n:num`; `m:num`; `tables:num`; `pc:num`; `stackpointer:int64`;
    `read events s`] 36 THEN
  DMUL_LOCAL_MS_SIM_TAC (d448_x,D448_FINAL_MS_SEG)
   [`res:int64`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 37 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  D448_DISCHARGE_MEMSAFE_TAC;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE = time prove
 (`!e res scalar point bscalar tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x8c)) /\
    ALL (nonoverlapping (stackpointer,4336))
        [(word pc,0xc228); (word tables,12288); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0xc228)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read PC s = word(pc + 0x1c) /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read SP s = word_add stackpointer (word 304) /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read PC s = word(pc + 0x4018) /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,56; point,112; bscalar,56; res,112;
                   stackpointer,4336; word tables,12288]
                  [res,112; stackpointer,4336])
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                     X29; X30] ,,
          MAYCHANGE [memory :> bytes(res,112);
                     memory :> bytes(stackpointer,4336)])`,
  D448_MS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The standard ABI version. ARM_ADD_RETURN_STACK_TAC treats a theorem       *)
(* without f_events like a functional correctness theorem, so the core       *)
(* theorem is instantiated by hand with the trace after the register saves.  *)
(* ------------------------------------------------------------------------- *)

let D448_SUBSAFE_TAC =
  let th' = REWRITE_RULE[D448_BYTES_LOADED_DATA; fst d448_x]
              EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_MEMSAFE in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] in
  REWRITE_TAC[D448_BYTES_LOADED_DATA; fst d448_x] THEN
  REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4432 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
    `X29`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC d448_x (1--7) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s7:armstate`] `read events s7 = e:(uarch_event)list`)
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
  ARM_BIGSTEP_TAC d448_x "s8" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC d448_x (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

let EDWARDS448_SCALARMULDOUBLE_VARIABLE_TIME_ALT_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x8c)) /\
    ALL (nonoverlapping (word_sub stackpointer (word 4432),4432))
        [(word pc,0xc228); (word tables,12288); (res,112); (scalar,56);
         (point,112); (bscalar,56)] /\
    nonoverlapping (res,112) (word pc,0xc228)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (edwards448_scalarmuldouble_VARIABLE_TIME_alt_mc pc tables) /\
              read PC s = word pc /\
              bytes_loaded s (word tables)
                edwards448_scalarmuldouble_VARIABLE_TIME_alt_table_data /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS [res; scalar; point; bscalar] s /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              exists e2.
                read events s = APPEND e2 e /\
                memaccess_inbounds e2
                  [scalar,56; point,112; bscalar,56; res,112;
                   word_sub stackpointer (word 4432),4432;
                   word tables,12288]
                  [res,112; word_sub stackpointer (word 4432),4432])
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE
           [memory :> bytes(res,112);
            memory :> bytes(word_sub stackpointer (word 4432),4432)])`,
  D448_SUBSAFE_TAC);;
