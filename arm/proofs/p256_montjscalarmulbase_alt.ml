(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-256 generator by a four-table signed  *)
(* comb with 8 columns, using Jacobian additions in Montgomery coordinates,  *)
(* with the field arithmetic in general-purpose registers.                   *)
(*                                                                           *)
(* The code reduces the scalar n to k = n MOD n_256, sets K = n_256 - k if k *)
(* is even (flip) and K = k otherwise, and recodes B = K DIV 2 + 2^255, so   *)
(* that K = sum_i (2 B_i - 1) 2^i. Bit 64 t + 8 u + j of B is tooth u of     *)
(* column j in table t; table t holds the 128 multiples (2^(64 t + 56) +     *)
(* sum_(u<7) (2 e_u - 1) 2^(64 t + 8 u)) G_256 as (x/2, y/2 + H) mod p_256   *)
(* in Montgomery form, so that negation complements the y part, in a         *)
(* byte-plane layout. All 32 entries are looked up at the start, in          *)
(* constant time, by TBL scans of the whole 32768-byte table. With A_j and   *)
(* B_j the sums of the entries of tables 0, 1 and 2, 3 looked up for column  *)
(* j, R_8 = 0 and R_j = 2 R_(j+1) + A_j + B_j, so that R_0 = K G_256; the    *)
(* state after column j holds -(R_(j+1) + A_j) and -(R_(j+1) + B_j) with a   *)
(* common Z coordinate (column 7 negates its sums, the lower columns look up *)
(* their entries negated), the final addition, which negates its result,     *)
(* gives R_0, and Y is negated if flip.                                      *)
(*                                                                           *)
(* The proof composes the theorems of six straight-line segments (the entry  *)
(* with the scalar recoding, the table scan, column 7, the loop body, the    *)
(* final addition and the output) with the 7 iterations of the loop; the     *)
(* mathematics is in arm/proofs/utils/p256_comb4_math.ml, the tactics in     *)
(* p256_comb4_tactics.ml and the region driver data in p256_comb4_data.ml    *)
(* (arm/proofs/utils).                                                       *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p256_signed_comb.ml";;
needs "arm/proofs/utils/p256_comb4_spec.ml";;
needs "arm/proofs/utils/p256_comb4_math.ml";;
needs "arm/proofs/utils/p256_comb4_tactics.ml";;
needs "arm/proofs/utils/p256_comb4_data.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The code, with the table p256_montjscalarmulbase_alt_table as the         *)
(* read-only object at the variable address tables.                          *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_alt_mc,p256_montjscalarmulbase_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p256_montjscalarmulbase_alt_table"
      | "_p256_montjscalarmulbase_alt_table"
        -> "p256_montjscalarmulbase_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p256_montjscalarmulbase_alt_mc"
    "arm/p256/p256_montjscalarmulbase_alt.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x6dbf27e8;         (* arm_STP D8 D9 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x6dbf2fea;         (* arm_STP D10 D11 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x6dbf37ec;         (* arm_STP D12 D13 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x6dbf3fee;         (* arm_STP D14 D15 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd13243ff;         (* arm_SUB SP SP (rvalue (word 3216)) *)
  w 0xf90647e0;         (* arm_STR X0 SP (Immediate_Offset (word 3208)) *)
  w 0x910803fc;         (* arm_ADD X28 SP (rvalue (word 512)) *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd284aa2f;         (* arm_MOV X15 (rvalue (word 9553)) *)
  w 0xf2bf8c6f;         (* arm_MOVK X15 (word 64611) 16 *)
  w 0xf2d9584f;         (* arm_MOVK X15 (word 51906) 32 *)
  w 0xf2fe772f;         (* arm_MOVK X15 (word 62393) 48 *)
  w 0xd293d090;         (* arm_MOV X16 (rvalue (word 40580)) *)
  w 0xf2b4e2f0;         (* arm_MOVK X16 (word 42775) 16 *)
  w 0xf2df55b0;         (* arm_MOVK X16 (word 64173) 32 *)
  w 0xf2f79cd0;         (* arm_MOVK X16 (word 48358) 48 *)
  w 0x92800011;         (* arm_MOVN X17 (word 0) 0 *)
  w 0xd2800013;         (* arm_MOV X19 (rvalue (word 0)) *)
  w 0xf2dffff3;         (* arm_MOVK X19 (word 65535) 32 *)
  w 0xf2fffff3;         (* arm_MOVK X19 (word 65535) 48 *)
  w 0xeb0f0069;         (* arm_SUBS X9 X3 X15 *)
  w 0xfa10008a;         (* arm_SBCS X10 X4 X16 *)
  w 0xfa1100ab;         (* arm_SBCS X11 X5 X17 *)
  w 0xfa1300cc;         (* arm_SBCS X12 X6 X19 *)
  w 0x9a893063;         (* arm_CSEL X3 X3 X9 Condition_CC *)
  w 0x9a8a3084;         (* arm_CSEL X4 X4 X10 Condition_CC *)
  w 0x9a8b30a5;         (* arm_CSEL X5 X5 X11 Condition_CC *)
  w 0x9a8c30c6;         (* arm_CSEL X6 X6 X12 Condition_CC *)
  w 0xeb0301e9;         (* arm_SUBS X9 X15 X3 *)
  w 0xfa04020a;         (* arm_SBCS X10 X16 X4 *)
  w 0xfa05022b;         (* arm_SBCS X11 X17 X5 *)
  w 0xda06026c;         (* arm_SBC X12 X19 X6 *)
  w 0xf240007f;         (* arm_TST X3 (rvalue (word 1)) *)
  w 0x9a891063;         (* arm_CSEL X3 X3 X9 Condition_NE *)
  w 0x9a8a1084;         (* arm_CSEL X4 X4 X10 Condition_NE *)
  w 0x9a8b10a5;         (* arm_CSEL X5 X5 X11 Condition_NE *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a9f17f4;         (* arm_CSET X20 Condition_EQ *)
  w 0xf90643f4;         (* arm_STR X20 SP (Immediate_Offset (word 3200)) *)
  w 0x93c30489;         (* arm_EXTR X9 X4 X3 1 *)
  w 0x93c404aa;         (* arm_EXTR X10 X5 X4 1 *)
  w 0x93c504cb;         (* arm_EXTR X11 X6 X5 1 *)
  w 0xd341fccc;         (* arm_LSR X12 X6 1 *)
  w 0xb241018c;         (* arm_ORR X12 X12 (rvalue (word 9223372036854775808)) *)
  w 0xd2801555;         (* arm_MOV X21 (rvalue (word 170)) *)
  w 0xf2a01555;         (* arm_MOVK X21 (word 170) 16 *)
  w 0xf2c01555;         (* arm_MOVK X21 (word 170) 32 *)
  w 0xf2e01555;         (* arm_MOVK X21 (word 170) 48 *)
  w 0xd2999996;         (* arm_MOV X22 (rvalue (word 52428)) *)
  w 0xf2d99996;         (* arm_MOVK X22 (word 52428) 32 *)
  w 0xd29e1e17;         (* arm_MOV X23 (rvalue (word 61680)) *)
  w 0xf2be1e17;         (* arm_MOVK X23 (word 61680) 16 *)
  w 0xb200c3f8;         (* arm_MOV X24 (rvalue (word 72340172838076673)) *)
  w 0xd2802039;         (* arm_MOV X25 (rvalue (word 257)) *)
  w 0xf2a02039;         (* arm_MOVK X25 (word 257) 16 *)
  w 0xf2c02039;         (* arm_MOVK X25 (word 257) 32 *)
  w 0xf2e00039;         (* arm_MOVK X25 (word 1) 48 *)
  w 0x913003e3;         (* arm_ADD X3 SP (rvalue (word 3072)) *)
  w 0x92800011;         (* arm_MOVN X17 (word 0) 0 *)
  w 0xca491d2d;         (* arm_EOR X13 X9 (Shiftedreg X9 LSR 7) *)
  w 0x8a1501ad;         (* arm_AND X13 X13 X21 *)
  w 0xca0d0129;         (* arm_EOR X9 X9 X13 *)
  w 0xca0d1d29;         (* arm_EOR X9 X9 (Shiftedreg X13 LSL 7) *)
  w 0xca49392d;         (* arm_EOR X13 X9 (Shiftedreg X9 LSR 14) *)
  w 0x8a1601ad;         (* arm_AND X13 X13 X22 *)
  w 0xca0d0129;         (* arm_EOR X9 X9 X13 *)
  w 0xca0d3929;         (* arm_EOR X9 X9 (Shiftedreg X13 LSL 14) *)
  w 0xca49712d;         (* arm_EOR X13 X9 (Shiftedreg X9 LSR 28) *)
  w 0x8a1701ad;         (* arm_AND X13 X13 X23 *)
  w 0xca0d0129;         (* arm_EOR X9 X9 X13 *)
  w 0xca0d7129;         (* arm_EOR X9 X9 (Shiftedreg X13 LSL 28) *)
  w 0x8a491f0e;         (* arm_AND X14 X24 (Shiftedreg X9 LSR 7) *)
  w 0xca1801ce;         (* arm_EOR X14 X14 X24 *)
  w 0xd379e1cf;         (* arm_LSL X15 X14 7 *)
  w 0xcb0e01ef;         (* arm_SUB X15 X15 X14 *)
  w 0xca0901ef;         (* arm_EOR X15 X15 X9 *)
  w 0x9200d9ef;         (* arm_AND X15 X15 (rvalue (word 9187201950435737471)) *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xd378ddd0;         (* arm_LSL X16 X14 8 *)
  w 0xcb0e0210;         (* arm_SUB X16 X16 X14 *)
  w 0xa900446f;         (* arm_STP X15 X17 X3 (Immediate_Offset (iword (&0))) *)
  w 0xa9017c70;         (* arm_STP X16 XZR X3 (Immediate_Offset (iword (&16))) *)
  w 0xca4a1d4d;         (* arm_EOR X13 X10 (Shiftedreg X10 LSR 7) *)
  w 0x8a1501ad;         (* arm_AND X13 X13 X21 *)
  w 0xca0d014a;         (* arm_EOR X10 X10 X13 *)
  w 0xca0d1d4a;         (* arm_EOR X10 X10 (Shiftedreg X13 LSL 7) *)
  w 0xca4a394d;         (* arm_EOR X13 X10 (Shiftedreg X10 LSR 14) *)
  w 0x8a1601ad;         (* arm_AND X13 X13 X22 *)
  w 0xca0d014a;         (* arm_EOR X10 X10 X13 *)
  w 0xca0d394a;         (* arm_EOR X10 X10 (Shiftedreg X13 LSL 14) *)
  w 0xca4a714d;         (* arm_EOR X13 X10 (Shiftedreg X10 LSR 28) *)
  w 0x8a1701ad;         (* arm_AND X13 X13 X23 *)
  w 0xca0d014a;         (* arm_EOR X10 X10 X13 *)
  w 0xca0d714a;         (* arm_EOR X10 X10 (Shiftedreg X13 LSL 28) *)
  w 0x8a4a1f0e;         (* arm_AND X14 X24 (Shiftedreg X10 LSR 7) *)
  w 0xca1801ce;         (* arm_EOR X14 X14 X24 *)
  w 0xd379e1cf;         (* arm_LSL X15 X14 7 *)
  w 0xcb0e01ef;         (* arm_SUB X15 X15 X14 *)
  w 0xca0a01ef;         (* arm_EOR X15 X15 X10 *)
  w 0x9200d9ef;         (* arm_AND X15 X15 (rvalue (word 9187201950435737471)) *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xd378ddd0;         (* arm_LSL X16 X14 8 *)
  w 0xcb0e0210;         (* arm_SUB X16 X16 X14 *)
  w 0xa902446f;         (* arm_STP X15 X17 X3 (Immediate_Offset (iword (&32))) *)
  w 0xa9037c70;         (* arm_STP X16 XZR X3 (Immediate_Offset (iword (&48))) *)
  w 0xca4b1d6d;         (* arm_EOR X13 X11 (Shiftedreg X11 LSR 7) *)
  w 0x8a1501ad;         (* arm_AND X13 X13 X21 *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d1d6b;         (* arm_EOR X11 X11 (Shiftedreg X13 LSL 7) *)
  w 0xca4b396d;         (* arm_EOR X13 X11 (Shiftedreg X11 LSR 14) *)
  w 0x8a1601ad;         (* arm_AND X13 X13 X22 *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d396b;         (* arm_EOR X11 X11 (Shiftedreg X13 LSL 14) *)
  w 0xca4b716d;         (* arm_EOR X13 X11 (Shiftedreg X11 LSR 28) *)
  w 0x8a1701ad;         (* arm_AND X13 X13 X23 *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d716b;         (* arm_EOR X11 X11 (Shiftedreg X13 LSL 28) *)
  w 0x8a4b1f0e;         (* arm_AND X14 X24 (Shiftedreg X11 LSR 7) *)
  w 0xca1801ce;         (* arm_EOR X14 X14 X24 *)
  w 0xd379e1cf;         (* arm_LSL X15 X14 7 *)
  w 0xcb0e01ef;         (* arm_SUB X15 X15 X14 *)
  w 0xca0b01ef;         (* arm_EOR X15 X15 X11 *)
  w 0x9200d9ef;         (* arm_AND X15 X15 (rvalue (word 9187201950435737471)) *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xd378ddd0;         (* arm_LSL X16 X14 8 *)
  w 0xcb0e0210;         (* arm_SUB X16 X16 X14 *)
  w 0xa904446f;         (* arm_STP X15 X17 X3 (Immediate_Offset (iword (&64))) *)
  w 0xa9057c70;         (* arm_STP X16 XZR X3 (Immediate_Offset (iword (&80))) *)
  w 0xca4c1d8d;         (* arm_EOR X13 X12 (Shiftedreg X12 LSR 7) *)
  w 0x8a1501ad;         (* arm_AND X13 X13 X21 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xca0d1d8c;         (* arm_EOR X12 X12 (Shiftedreg X13 LSL 7) *)
  w 0xca4c398d;         (* arm_EOR X13 X12 (Shiftedreg X12 LSR 14) *)
  w 0x8a1601ad;         (* arm_AND X13 X13 X22 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xca0d398c;         (* arm_EOR X12 X12 (Shiftedreg X13 LSL 14) *)
  w 0xca4c718d;         (* arm_EOR X13 X12 (Shiftedreg X12 LSR 28) *)
  w 0x8a1701ad;         (* arm_AND X13 X13 X23 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xca0d718c;         (* arm_EOR X12 X12 (Shiftedreg X13 LSL 28) *)
  w 0x8a4c1f0e;         (* arm_AND X14 X24 (Shiftedreg X12 LSR 7) *)
  w 0xca1801ce;         (* arm_EOR X14 X14 X24 *)
  w 0xd379e1cf;         (* arm_LSL X15 X14 7 *)
  w 0xcb0e01ef;         (* arm_SUB X15 X15 X14 *)
  w 0xca0c01ef;         (* arm_EOR X15 X15 X12 *)
  w 0x9200d9ef;         (* arm_AND X15 X15 (rvalue (word 9187201950435737471)) *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xd378ddd0;         (* arm_LSL X16 X14 8 *)
  w 0xcb0e0210;         (* arm_SUB X16 X16 X14 *)
  w 0xa906446f;         (* arm_STP X15 X17 X3 (Immediate_Offset (iword (&96))) *)
  w 0xa9077c70;         (* arm_STP X16 XZR X3 (Immediate_Offset (iword (&112))) *)
  ADRP (mk_var("p256_montjscalarmulbase_alt_table_data",`:num`),0,632,1);
  ADD_rri64 (mk_var("p256_montjscalarmulbase_alt_table_data",`:num`),0,1,1);
  w 0x911003e2;         (* arm_ADD X2 SP (rvalue (word 1024)) *)
  w 0xd2800084;         (* arm_MOV X4 (rvalue (word 4)) *)
  w 0xad407c7c;         (* arm_LDP Q28 Q31 X3 (Immediate_Offset (iword (&0))) *)
  w 0x4f01e41b;         (* arm_MOVI Q27 (word 2314885530818453536) *)
  w 0x6e3b879d;         (* arm_SUB_VEC Q29 Q28 Q27 8 128 *)
  w 0x6e3b87be;         (* arm_SUB_VEC Q30 Q29 Q27 8 128 *)
  w 0x6e3b87db;         (* arm_SUB_VEC Q27 Q30 Q27 8 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c0;         (* arm_TBL2 Q0 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c00;         (* arm_EOR_VEC Q0 Q0 Q26 128 *)
  w 0x6e381c00;         (* arm_EOR_VEC Q0 Q0 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c1;         (* arm_TBL2 Q1 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c21;         (* arm_EOR_VEC Q1 Q1 Q26 128 *)
  w 0x6e381c21;         (* arm_EOR_VEC Q1 Q1 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c2;         (* arm_TBL2 Q2 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c42;         (* arm_EOR_VEC Q2 Q2 Q26 128 *)
  w 0x6e381c42;         (* arm_EOR_VEC Q2 Q2 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c3;         (* arm_TBL2 Q3 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c63;         (* arm_EOR_VEC Q3 Q3 Q26 128 *)
  w 0x6e381c63;         (* arm_EOR_VEC Q3 Q3 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c4;         (* arm_TBL2 Q4 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c84;         (* arm_EOR_VEC Q4 Q4 Q26 128 *)
  w 0x6e381c84;         (* arm_EOR_VEC Q4 Q4 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c5;         (* arm_TBL2 Q5 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ca5;         (* arm_EOR_VEC Q5 Q5 Q26 128 *)
  w 0x6e381ca5;         (* arm_EOR_VEC Q5 Q5 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c6;         (* arm_TBL2 Q6 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1cc6;         (* arm_EOR_VEC Q6 Q6 Q26 128 *)
  w 0x6e381cc6;         (* arm_EOR_VEC Q6 Q6 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c7;         (* arm_TBL2 Q7 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ce7;         (* arm_EOR_VEC Q7 Q7 Q26 128 *)
  w 0x6e381ce7;         (* arm_EOR_VEC Q7 Q7 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c8;         (* arm_TBL2 Q8 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d08;         (* arm_EOR_VEC Q8 Q8 Q26 128 *)
  w 0x6e381d08;         (* arm_EOR_VEC Q8 Q8 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c9;         (* arm_TBL2 Q9 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d29;         (* arm_EOR_VEC Q9 Q9 Q26 128 *)
  w 0x6e381d29;         (* arm_EOR_VEC Q9 Q9 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ca;         (* arm_TBL2 Q10 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d4a;         (* arm_EOR_VEC Q10 Q10 Q26 128 *)
  w 0x6e381d4a;         (* arm_EOR_VEC Q10 Q10 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cb;         (* arm_TBL2 Q11 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d6b;         (* arm_EOR_VEC Q11 Q11 Q26 128 *)
  w 0x6e381d6b;         (* arm_EOR_VEC Q11 Q11 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cc;         (* arm_TBL2 Q12 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d8c;         (* arm_EOR_VEC Q12 Q12 Q26 128 *)
  w 0x6e381d8c;         (* arm_EOR_VEC Q12 Q12 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cd;         (* arm_TBL2 Q13 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dad;         (* arm_EOR_VEC Q13 Q13 Q26 128 *)
  w 0x6e381dad;         (* arm_EOR_VEC Q13 Q13 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ce;         (* arm_TBL2 Q14 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dce;         (* arm_EOR_VEC Q14 Q14 Q26 128 *)
  w 0x6e381dce;         (* arm_EOR_VEC Q14 Q14 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cf;         (* arm_TBL2 Q15 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1def;         (* arm_EOR_VEC Q15 Q15 Q26 128 *)
  w 0x6e381def;         (* arm_EOR_VEC Q15 Q15 Q24 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e0a3854;         (* arm_ZIP1 Q20 Q2 Q10 8 128 *)
  w 0x4e0b3876;         (* arm_ZIP1 Q22 Q3 Q11 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0e38dc;         (* arm_ZIP1 Q28 Q6 Q14 8 128 *)
  w 0x4e0f38fe;         (* arm_ZIP1 Q30 Q7 Q15 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1c3a88;         (* arm_ZIP1 Q8 Q20 Q28 8 128 *)
  w 0x4e1c7a89;         (* arm_ZIP2 Q9 Q20 Q28 8 128 *)
  w 0x4e1e3acc;         (* arm_ZIP1 Q12 Q22 Q30 8 128 *)
  w 0x4e1e7acd;         (* arm_ZIP2 Q13 Q22 Q30 8 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e087811;         (* arm_ZIP2 Q17 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e097833;         (* arm_ZIP2 Q19 Q1 Q9 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0c7899;         (* arm_ZIP2 Q25 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0d78bb;         (* arm_ZIP2 Q27 Q5 Q13 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e193a22;         (* arm_ZIP1 Q2 Q17 Q25 8 128 *)
  w 0x4e197a23;         (* arm_ZIP2 Q3 Q17 Q25 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1b3a66;         (* arm_ZIP1 Q6 Q19 Q27 8 128 *)
  w 0x4e1b7a67;         (* arm_ZIP2 Q7 Q19 Q27 8 128 *)
  w 0x3d800040;         (* arm_STR Q0 X2 (Immediate_Offset (word 0)) *)
  w 0x3d804041;         (* arm_STR Q1 X2 (Immediate_Offset (word 256)) *)
  w 0x3d808042;         (* arm_STR Q2 X2 (Immediate_Offset (word 512)) *)
  w 0x3d80c043;         (* arm_STR Q3 X2 (Immediate_Offset (word 768)) *)
  w 0x3d810044;         (* arm_STR Q4 X2 (Immediate_Offset (word 1024)) *)
  w 0x3d814045;         (* arm_STR Q5 X2 (Immediate_Offset (word 1280)) *)
  w 0x3d818046;         (* arm_STR Q6 X2 (Immediate_Offset (word 1536)) *)
  w 0x3d81c047;         (* arm_STR Q7 X2 (Immediate_Offset (word 1792)) *)
  w 0xad407c7c;         (* arm_LDP Q28 Q31 X3 (Immediate_Offset (iword (&0))) *)
  w 0x4f01e41b;         (* arm_MOVI Q27 (word 2314885530818453536) *)
  w 0x6e3b879d;         (* arm_SUB_VEC Q29 Q28 Q27 8 128 *)
  w 0x6e3b87be;         (* arm_SUB_VEC Q30 Q29 Q27 8 128 *)
  w 0x6e3b87db;         (* arm_SUB_VEC Q27 Q30 Q27 8 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c0;         (* arm_TBL2 Q0 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c00;         (* arm_EOR_VEC Q0 Q0 Q26 128 *)
  w 0x6e381c00;         (* arm_EOR_VEC Q0 Q0 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c1;         (* arm_TBL2 Q1 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c21;         (* arm_EOR_VEC Q1 Q1 Q26 128 *)
  w 0x6e381c21;         (* arm_EOR_VEC Q1 Q1 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c2;         (* arm_TBL2 Q2 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c42;         (* arm_EOR_VEC Q2 Q2 Q26 128 *)
  w 0x6e381c42;         (* arm_EOR_VEC Q2 Q2 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c3;         (* arm_TBL2 Q3 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c63;         (* arm_EOR_VEC Q3 Q3 Q26 128 *)
  w 0x6e381c63;         (* arm_EOR_VEC Q3 Q3 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c4;         (* arm_TBL2 Q4 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c84;         (* arm_EOR_VEC Q4 Q4 Q26 128 *)
  w 0x6e381c84;         (* arm_EOR_VEC Q4 Q4 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c5;         (* arm_TBL2 Q5 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ca5;         (* arm_EOR_VEC Q5 Q5 Q26 128 *)
  w 0x6e381ca5;         (* arm_EOR_VEC Q5 Q5 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c6;         (* arm_TBL2 Q6 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1cc6;         (* arm_EOR_VEC Q6 Q6 Q26 128 *)
  w 0x6e381cc6;         (* arm_EOR_VEC Q6 Q6 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c7;         (* arm_TBL2 Q7 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ce7;         (* arm_EOR_VEC Q7 Q7 Q26 128 *)
  w 0x6e381ce7;         (* arm_EOR_VEC Q7 Q7 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c8;         (* arm_TBL2 Q8 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d08;         (* arm_EOR_VEC Q8 Q8 Q26 128 *)
  w 0x6e381d08;         (* arm_EOR_VEC Q8 Q8 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c9;         (* arm_TBL2 Q9 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d29;         (* arm_EOR_VEC Q9 Q9 Q26 128 *)
  w 0x6e381d29;         (* arm_EOR_VEC Q9 Q9 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ca;         (* arm_TBL2 Q10 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d4a;         (* arm_EOR_VEC Q10 Q10 Q26 128 *)
  w 0x6e381d4a;         (* arm_EOR_VEC Q10 Q10 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cb;         (* arm_TBL2 Q11 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d6b;         (* arm_EOR_VEC Q11 Q11 Q26 128 *)
  w 0x6e381d6b;         (* arm_EOR_VEC Q11 Q11 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cc;         (* arm_TBL2 Q12 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d8c;         (* arm_EOR_VEC Q12 Q12 Q26 128 *)
  w 0x6e381d8c;         (* arm_EOR_VEC Q12 Q12 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cd;         (* arm_TBL2 Q13 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dad;         (* arm_EOR_VEC Q13 Q13 Q26 128 *)
  w 0x6e381dad;         (* arm_EOR_VEC Q13 Q13 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ce;         (* arm_TBL2 Q14 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dce;         (* arm_EOR_VEC Q14 Q14 Q26 128 *)
  w 0x6e381dce;         (* arm_EOR_VEC Q14 Q14 Q24 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cf;         (* arm_TBL2 Q15 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1def;         (* arm_EOR_VEC Q15 Q15 Q26 128 *)
  w 0x6e381def;         (* arm_EOR_VEC Q15 Q15 Q24 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e0a3854;         (* arm_ZIP1 Q20 Q2 Q10 8 128 *)
  w 0x4e0b3876;         (* arm_ZIP1 Q22 Q3 Q11 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0e38dc;         (* arm_ZIP1 Q28 Q6 Q14 8 128 *)
  w 0x4e0f38fe;         (* arm_ZIP1 Q30 Q7 Q15 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1c3a88;         (* arm_ZIP1 Q8 Q20 Q28 8 128 *)
  w 0x4e1c7a89;         (* arm_ZIP2 Q9 Q20 Q28 8 128 *)
  w 0x4e1e3acc;         (* arm_ZIP1 Q12 Q22 Q30 8 128 *)
  w 0x4e1e7acd;         (* arm_ZIP2 Q13 Q22 Q30 8 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e087811;         (* arm_ZIP2 Q17 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e097833;         (* arm_ZIP2 Q19 Q1 Q9 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0c7899;         (* arm_ZIP2 Q25 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0d78bb;         (* arm_ZIP2 Q27 Q5 Q13 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e193a22;         (* arm_ZIP1 Q2 Q17 Q25 8 128 *)
  w 0x4e197a23;         (* arm_ZIP2 Q3 Q17 Q25 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1b3a66;         (* arm_ZIP1 Q6 Q19 Q27 8 128 *)
  w 0x4e1b7a67;         (* arm_ZIP2 Q7 Q19 Q27 8 128 *)
  w 0x3d800440;         (* arm_STR Q0 X2 (Immediate_Offset (word 16)) *)
  w 0x3d804441;         (* arm_STR Q1 X2 (Immediate_Offset (word 272)) *)
  w 0x3d808442;         (* arm_STR Q2 X2 (Immediate_Offset (word 528)) *)
  w 0x3d80c443;         (* arm_STR Q3 X2 (Immediate_Offset (word 784)) *)
  w 0x3d810444;         (* arm_STR Q4 X2 (Immediate_Offset (word 1040)) *)
  w 0x3d814445;         (* arm_STR Q5 X2 (Immediate_Offset (word 1296)) *)
  w 0x3d818446;         (* arm_STR Q6 X2 (Immediate_Offset (word 1552)) *)
  w 0x3d81c447;         (* arm_STR Q7 X2 (Immediate_Offset (word 1808)) *)
  w 0xad407c7c;         (* arm_LDP Q28 Q31 X3 (Immediate_Offset (iword (&0))) *)
  w 0x4f01e41b;         (* arm_MOVI Q27 (word 2314885530818453536) *)
  w 0x6e3b879d;         (* arm_SUB_VEC Q29 Q28 Q27 8 128 *)
  w 0x6e3b87be;         (* arm_SUB_VEC Q30 Q29 Q27 8 128 *)
  w 0x6e3b87db;         (* arm_SUB_VEC Q27 Q30 Q27 8 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c0;         (* arm_TBL2 Q0 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c00;         (* arm_EOR_VEC Q0 Q0 Q26 128 *)
  w 0x6e381c00;         (* arm_EOR_VEC Q0 Q0 Q24 128 *)
  w 0x6e3f1c00;         (* arm_EOR_VEC Q0 Q0 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c1;         (* arm_TBL2 Q1 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c21;         (* arm_EOR_VEC Q1 Q1 Q26 128 *)
  w 0x6e381c21;         (* arm_EOR_VEC Q1 Q1 Q24 128 *)
  w 0x6e3f1c21;         (* arm_EOR_VEC Q1 Q1 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c2;         (* arm_TBL2 Q2 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c42;         (* arm_EOR_VEC Q2 Q2 Q26 128 *)
  w 0x6e381c42;         (* arm_EOR_VEC Q2 Q2 Q24 128 *)
  w 0x6e3f1c42;         (* arm_EOR_VEC Q2 Q2 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c3;         (* arm_TBL2 Q3 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c63;         (* arm_EOR_VEC Q3 Q3 Q26 128 *)
  w 0x6e381c63;         (* arm_EOR_VEC Q3 Q3 Q24 128 *)
  w 0x6e3f1c63;         (* arm_EOR_VEC Q3 Q3 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c4;         (* arm_TBL2 Q4 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c84;         (* arm_EOR_VEC Q4 Q4 Q26 128 *)
  w 0x6e381c84;         (* arm_EOR_VEC Q4 Q4 Q24 128 *)
  w 0x6e3f1c84;         (* arm_EOR_VEC Q4 Q4 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c5;         (* arm_TBL2 Q5 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ca5;         (* arm_EOR_VEC Q5 Q5 Q26 128 *)
  w 0x6e381ca5;         (* arm_EOR_VEC Q5 Q5 Q24 128 *)
  w 0x6e3f1ca5;         (* arm_EOR_VEC Q5 Q5 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c6;         (* arm_TBL2 Q6 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1cc6;         (* arm_EOR_VEC Q6 Q6 Q26 128 *)
  w 0x6e381cc6;         (* arm_EOR_VEC Q6 Q6 Q24 128 *)
  w 0x6e3f1cc6;         (* arm_EOR_VEC Q6 Q6 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c7;         (* arm_TBL2 Q7 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ce7;         (* arm_EOR_VEC Q7 Q7 Q26 128 *)
  w 0x6e381ce7;         (* arm_EOR_VEC Q7 Q7 Q24 128 *)
  w 0x6e3f1ce7;         (* arm_EOR_VEC Q7 Q7 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c8;         (* arm_TBL2 Q8 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d08;         (* arm_EOR_VEC Q8 Q8 Q26 128 *)
  w 0x6e381d08;         (* arm_EOR_VEC Q8 Q8 Q24 128 *)
  w 0x6e3f1d08;         (* arm_EOR_VEC Q8 Q8 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c9;         (* arm_TBL2 Q9 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d29;         (* arm_EOR_VEC Q9 Q9 Q26 128 *)
  w 0x6e381d29;         (* arm_EOR_VEC Q9 Q9 Q24 128 *)
  w 0x6e3f1d29;         (* arm_EOR_VEC Q9 Q9 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ca;         (* arm_TBL2 Q10 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d4a;         (* arm_EOR_VEC Q10 Q10 Q26 128 *)
  w 0x6e381d4a;         (* arm_EOR_VEC Q10 Q10 Q24 128 *)
  w 0x6e3f1d4a;         (* arm_EOR_VEC Q10 Q10 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cb;         (* arm_TBL2 Q11 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d6b;         (* arm_EOR_VEC Q11 Q11 Q26 128 *)
  w 0x6e381d6b;         (* arm_EOR_VEC Q11 Q11 Q24 128 *)
  w 0x6e3f1d6b;         (* arm_EOR_VEC Q11 Q11 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cc;         (* arm_TBL2 Q12 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d8c;         (* arm_EOR_VEC Q12 Q12 Q26 128 *)
  w 0x6e381d8c;         (* arm_EOR_VEC Q12 Q12 Q24 128 *)
  w 0x6e3f1d8c;         (* arm_EOR_VEC Q12 Q12 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cd;         (* arm_TBL2 Q13 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dad;         (* arm_EOR_VEC Q13 Q13 Q26 128 *)
  w 0x6e381dad;         (* arm_EOR_VEC Q13 Q13 Q24 128 *)
  w 0x6e3f1dad;         (* arm_EOR_VEC Q13 Q13 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ce;         (* arm_TBL2 Q14 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dce;         (* arm_EOR_VEC Q14 Q14 Q26 128 *)
  w 0x6e381dce;         (* arm_EOR_VEC Q14 Q14 Q24 128 *)
  w 0x6e3f1dce;         (* arm_EOR_VEC Q14 Q14 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cf;         (* arm_TBL2 Q15 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1def;         (* arm_EOR_VEC Q15 Q15 Q26 128 *)
  w 0x6e381def;         (* arm_EOR_VEC Q15 Q15 Q24 128 *)
  w 0x6e3f1def;         (* arm_EOR_VEC Q15 Q15 Q31 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e0a3854;         (* arm_ZIP1 Q20 Q2 Q10 8 128 *)
  w 0x4e0b3876;         (* arm_ZIP1 Q22 Q3 Q11 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0e38dc;         (* arm_ZIP1 Q28 Q6 Q14 8 128 *)
  w 0x4e0f38fe;         (* arm_ZIP1 Q30 Q7 Q15 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1c3a88;         (* arm_ZIP1 Q8 Q20 Q28 8 128 *)
  w 0x4e1c7a89;         (* arm_ZIP2 Q9 Q20 Q28 8 128 *)
  w 0x4e1e3acc;         (* arm_ZIP1 Q12 Q22 Q30 8 128 *)
  w 0x4e1e7acd;         (* arm_ZIP2 Q13 Q22 Q30 8 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e087811;         (* arm_ZIP2 Q17 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e097833;         (* arm_ZIP2 Q19 Q1 Q9 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0c7899;         (* arm_ZIP2 Q25 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0d78bb;         (* arm_ZIP2 Q27 Q5 Q13 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e193a22;         (* arm_ZIP1 Q2 Q17 Q25 8 128 *)
  w 0x4e197a23;         (* arm_ZIP2 Q3 Q17 Q25 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1b3a66;         (* arm_ZIP1 Q6 Q19 Q27 8 128 *)
  w 0x4e1b7a67;         (* arm_ZIP2 Q7 Q19 Q27 8 128 *)
  w 0x3d800840;         (* arm_STR Q0 X2 (Immediate_Offset (word 32)) *)
  w 0x3d804841;         (* arm_STR Q1 X2 (Immediate_Offset (word 288)) *)
  w 0x3d808842;         (* arm_STR Q2 X2 (Immediate_Offset (word 544)) *)
  w 0x3d80c843;         (* arm_STR Q3 X2 (Immediate_Offset (word 800)) *)
  w 0x3d810844;         (* arm_STR Q4 X2 (Immediate_Offset (word 1056)) *)
  w 0x3d814845;         (* arm_STR Q5 X2 (Immediate_Offset (word 1312)) *)
  w 0x3d818846;         (* arm_STR Q6 X2 (Immediate_Offset (word 1568)) *)
  w 0x3d81c847;         (* arm_STR Q7 X2 (Immediate_Offset (word 1824)) *)
  w 0xad407c7c;         (* arm_LDP Q28 Q31 X3 (Immediate_Offset (iword (&0))) *)
  w 0x4f01e41b;         (* arm_MOVI Q27 (word 2314885530818453536) *)
  w 0x6e3b879d;         (* arm_SUB_VEC Q29 Q28 Q27 8 128 *)
  w 0x6e3b87be;         (* arm_SUB_VEC Q30 Q29 Q27 8 128 *)
  w 0x6e3b87db;         (* arm_SUB_VEC Q27 Q30 Q27 8 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c0;         (* arm_TBL2 Q0 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c00;         (* arm_EOR_VEC Q0 Q0 Q26 128 *)
  w 0x6e381c00;         (* arm_EOR_VEC Q0 Q0 Q24 128 *)
  w 0x6e3f1c00;         (* arm_EOR_VEC Q0 Q0 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c1;         (* arm_TBL2 Q1 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c21;         (* arm_EOR_VEC Q1 Q1 Q26 128 *)
  w 0x6e381c21;         (* arm_EOR_VEC Q1 Q1 Q24 128 *)
  w 0x6e3f1c21;         (* arm_EOR_VEC Q1 Q1 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c2;         (* arm_TBL2 Q2 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c42;         (* arm_EOR_VEC Q2 Q2 Q26 128 *)
  w 0x6e381c42;         (* arm_EOR_VEC Q2 Q2 Q24 128 *)
  w 0x6e3f1c42;         (* arm_EOR_VEC Q2 Q2 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c3;         (* arm_TBL2 Q3 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c63;         (* arm_EOR_VEC Q3 Q3 Q26 128 *)
  w 0x6e381c63;         (* arm_EOR_VEC Q3 Q3 Q24 128 *)
  w 0x6e3f1c63;         (* arm_EOR_VEC Q3 Q3 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c4;         (* arm_TBL2 Q4 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1c84;         (* arm_EOR_VEC Q4 Q4 Q26 128 *)
  w 0x6e381c84;         (* arm_EOR_VEC Q4 Q4 Q24 128 *)
  w 0x6e3f1c84;         (* arm_EOR_VEC Q4 Q4 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c5;         (* arm_TBL2 Q5 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ca5;         (* arm_EOR_VEC Q5 Q5 Q26 128 *)
  w 0x6e381ca5;         (* arm_EOR_VEC Q5 Q5 Q24 128 *)
  w 0x6e3f1ca5;         (* arm_EOR_VEC Q5 Q5 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c6;         (* arm_TBL2 Q6 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1cc6;         (* arm_EOR_VEC Q6 Q6 Q26 128 *)
  w 0x6e381cc6;         (* arm_EOR_VEC Q6 Q6 Q24 128 *)
  w 0x6e3f1cc6;         (* arm_EOR_VEC Q6 Q6 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c7;         (* arm_TBL2 Q7 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1ce7;         (* arm_EOR_VEC Q7 Q7 Q26 128 *)
  w 0x6e381ce7;         (* arm_EOR_VEC Q7 Q7 Q24 128 *)
  w 0x6e3f1ce7;         (* arm_EOR_VEC Q7 Q7 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c8;         (* arm_TBL2 Q8 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d08;         (* arm_EOR_VEC Q8 Q8 Q26 128 *)
  w 0x6e381d08;         (* arm_EOR_VEC Q8 Q8 Q24 128 *)
  w 0x6e3f1d08;         (* arm_EOR_VEC Q8 Q8 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22c9;         (* arm_TBL2 Q9 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d29;         (* arm_EOR_VEC Q9 Q9 Q26 128 *)
  w 0x6e381d29;         (* arm_EOR_VEC Q9 Q9 Q24 128 *)
  w 0x6e3f1d29;         (* arm_EOR_VEC Q9 Q9 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ca;         (* arm_TBL2 Q10 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d4a;         (* arm_EOR_VEC Q10 Q10 Q26 128 *)
  w 0x6e381d4a;         (* arm_EOR_VEC Q10 Q10 Q24 128 *)
  w 0x6e3f1d4a;         (* arm_EOR_VEC Q10 Q10 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cb;         (* arm_TBL2 Q11 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d6b;         (* arm_EOR_VEC Q11 Q11 Q26 128 *)
  w 0x6e381d6b;         (* arm_EOR_VEC Q11 Q11 Q24 128 *)
  w 0x6e3f1d6b;         (* arm_EOR_VEC Q11 Q11 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cc;         (* arm_TBL2 Q12 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1d8c;         (* arm_EOR_VEC Q12 Q12 Q26 128 *)
  w 0x6e381d8c;         (* arm_EOR_VEC Q12 Q12 Q24 128 *)
  w 0x6e3f1d8c;         (* arm_EOR_VEC Q12 Q12 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cd;         (* arm_TBL2 Q13 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dad;         (* arm_EOR_VEC Q13 Q13 Q26 128 *)
  w 0x6e381dad;         (* arm_EOR_VEC Q13 Q13 Q24 128 *)
  w 0x6e3f1dad;         (* arm_EOR_VEC Q13 Q13 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22ce;         (* arm_TBL2 Q14 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1dce;         (* arm_EOR_VEC Q14 Q14 Q26 128 *)
  w 0x6e381dce;         (* arm_EOR_VEC Q14 Q14 Q24 128 *)
  w 0x6e3f1dce;         (* arm_EOR_VEC Q14 Q14 Q31 128 *)
  w 0xacc14430;         (* arm_LDP Q16 Q17 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc14c32;         (* arm_LDP Q18 Q19 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15434;         (* arm_LDP Q20 Q21 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0xacc15c36;         (* arm_LDP Q22 Q23 X1 (Postimmediate_Offset (iword (&32))) *)
  w 0x4e1c2218;         (* arm_TBL2 Q24 Q16 Q17 Q28 128 *)
  w 0x4e1d2259;         (* arm_TBL2 Q25 Q18 Q19 Q29 128 *)
  w 0x4e1e229a;         (* arm_TBL2 Q26 Q20 Q21 Q30 128 *)
  w 0x4e1b22cf;         (* arm_TBL2 Q15 Q22 Q23 Q27 128 *)
  w 0x6e391f18;         (* arm_EOR_VEC Q24 Q24 Q25 128 *)
  w 0x6e3a1def;         (* arm_EOR_VEC Q15 Q15 Q26 128 *)
  w 0x6e381def;         (* arm_EOR_VEC Q15 Q15 Q24 128 *)
  w 0x6e3f1def;         (* arm_EOR_VEC Q15 Q15 Q31 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e0a3854;         (* arm_ZIP1 Q20 Q2 Q10 8 128 *)
  w 0x4e0b3876;         (* arm_ZIP1 Q22 Q3 Q11 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0e38dc;         (* arm_ZIP1 Q28 Q6 Q14 8 128 *)
  w 0x4e0f38fe;         (* arm_ZIP1 Q30 Q7 Q15 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1c3a88;         (* arm_ZIP1 Q8 Q20 Q28 8 128 *)
  w 0x4e1c7a89;         (* arm_ZIP2 Q9 Q20 Q28 8 128 *)
  w 0x4e1e3acc;         (* arm_ZIP1 Q12 Q22 Q30 8 128 *)
  w 0x4e1e7acd;         (* arm_ZIP2 Q13 Q22 Q30 8 128 *)
  w 0x4e083810;         (* arm_ZIP1 Q16 Q0 Q8 8 128 *)
  w 0x4e087811;         (* arm_ZIP2 Q17 Q0 Q8 8 128 *)
  w 0x4e093832;         (* arm_ZIP1 Q18 Q1 Q9 8 128 *)
  w 0x4e097833;         (* arm_ZIP2 Q19 Q1 Q9 8 128 *)
  w 0x4e0c3898;         (* arm_ZIP1 Q24 Q4 Q12 8 128 *)
  w 0x4e0c7899;         (* arm_ZIP2 Q25 Q4 Q12 8 128 *)
  w 0x4e0d38ba;         (* arm_ZIP1 Q26 Q5 Q13 8 128 *)
  w 0x4e0d78bb;         (* arm_ZIP2 Q27 Q5 Q13 8 128 *)
  w 0x4e183a00;         (* arm_ZIP1 Q0 Q16 Q24 8 128 *)
  w 0x4e187a01;         (* arm_ZIP2 Q1 Q16 Q24 8 128 *)
  w 0x4e193a22;         (* arm_ZIP1 Q2 Q17 Q25 8 128 *)
  w 0x4e197a23;         (* arm_ZIP2 Q3 Q17 Q25 8 128 *)
  w 0x4e1a3a44;         (* arm_ZIP1 Q4 Q18 Q26 8 128 *)
  w 0x4e1a7a45;         (* arm_ZIP2 Q5 Q18 Q26 8 128 *)
  w 0x4e1b3a66;         (* arm_ZIP1 Q6 Q19 Q27 8 128 *)
  w 0x4e1b7a67;         (* arm_ZIP2 Q7 Q19 Q27 8 128 *)
  w 0x3d800c40;         (* arm_STR Q0 X2 (Immediate_Offset (word 48)) *)
  w 0x3d804c41;         (* arm_STR Q1 X2 (Immediate_Offset (word 304)) *)
  w 0x3d808c42;         (* arm_STR Q2 X2 (Immediate_Offset (word 560)) *)
  w 0x3d80cc43;         (* arm_STR Q3 X2 (Immediate_Offset (word 816)) *)
  w 0x3d810c44;         (* arm_STR Q4 X2 (Immediate_Offset (word 1072)) *)
  w 0x3d814c45;         (* arm_STR Q5 X2 (Immediate_Offset (word 1328)) *)
  w 0x3d818c46;         (* arm_STR Q6 X2 (Immediate_Offset (word 1584)) *)
  w 0x3d81cc47;         (* arm_STR Q7 X2 (Immediate_Offset (word 1840)) *)
  w 0x91008063;         (* arm_ADD X3 X3 (rvalue (word 32)) *)
  w 0x91010042;         (* arm_ADD X2 X2 (rvalue (word 64)) *)
  w 0xf1000484;         (* arm_SUBS X4 X4 (rvalue (word 1)) *)
  w 0x54ff8d21;         (* arm_BNE (word 2093476) *)
  w 0xd2800003;         (* arm_MOV X3 (rvalue (word 0)) *)
  w 0xd2800004;         (* arm_MOV X4 (rvalue (word 0)) *)
  w 0xf2dfffe4;         (* arm_MOVK X4 (word 65535) 32 *)
  w 0xf2ffffe4;         (* arm_MOVK X4 (word 65535) 48 *)
  w 0xa90a13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xd29fffe3;         (* arm_MOV X3 (rvalue (word 65535)) *)
  w 0xf2bfffe3;         (* arm_MOVK X3 (word 65535) 16 *)
  w 0xf2dfffe3;         (* arm_MOVK X3 (word 65535) 32 *)
  w 0xf2ffffe3;         (* arm_MOVK X3 (word 65535) 48 *)
  w 0xd29fffc4;         (* arm_MOV X4 (rvalue (word 65534)) *)
  w 0xf2bfffe4;         (* arm_MOVK X4 (word 65535) 16 *)
  w 0xa90b13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0x912c03fa;         (* arm_ADD X26 SP (rvalue (word 2816)) *)
  w 0xa9441b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9400f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9452347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&80))) *)
  w 0xa9410f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&192))) *)
  w 0xa9480f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&208))) *)
  w 0xa9490f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&144))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9461b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&96))) *)
  w 0xa9420f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9472347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&112))) *)
  w 0xa9430f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94e1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&224))) *)
  w 0xa94a0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94f2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&240))) *)
  w 0xa94b0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91037ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91103ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9532be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9480fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94917e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90c27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9401b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9440f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&64))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9450f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&80))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9481b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&128))) *)
  w 0xa94c0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&192))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9492347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&144))) *)
  w 0xa94d0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&208))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9551be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9500fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95117e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9172fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9520fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91827e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9192fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&400))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&208))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9161be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9581be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9181be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9421b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9460f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9432347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa9470f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa91a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94a1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&160))) *)
  w 0xa94e0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&224))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94b2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&176))) *)
  w 0xa94f0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&240))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9581be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa95a1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95b23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94c3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa9502be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&272))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa90207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9030fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xa95c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95d33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94c3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9543bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95543ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9070fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xd28000fb;         (* arm_MOV X27 (rvalue (word 7)) *)
  w 0xd104035a;         (* arm_SUB X26 X26 (rvalue (word 256)) *)
  w 0xa9441b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&64))) *)
  w 0xa9400f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9452347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&80))) *)
  w 0xa9410f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&192))) *)
  w 0xa9480f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94d2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&208))) *)
  w 0xa9490f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&144))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94e23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&224))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94f2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91037ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91103ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9532be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9532be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9532be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9461b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&96))) *)
  w 0xa9420f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9472347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&112))) *)
  w 0xa9430f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&224))) *)
  w 0xa94a0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94f2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&240))) *)
  w 0xa94b0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9161be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9181be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9520fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&432))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&208))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9572be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9551be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9511be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9480fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94917e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&256))) *)
  w 0xa9112fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&272))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&432))) *)
  w 0x92400068;         (* arm_AND X8 X3 (rvalue (word 1)) *)
  w 0xcb0803e8;         (* arm_NEG X8 X8 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x92608109;         (* arm_AND X9 X8 (rvalue (word 18446744069414584321)) *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x93c30483;         (* arm_EXTR X3 X4 X3 1 *)
  w 0x93c404a4;         (* arm_EXTR X4 X5 X4 1 *)
  w 0x93c504c5;         (* arm_EXTR X5 X6 X5 1 *)
  w 0x93c604e6;         (* arm_EXTR X6 X7 X6 1 *)
  w 0xa91a13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9401b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9440f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&64))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9450f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&80))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9481b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&128))) *)
  w 0xa94c0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&192))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9492347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&144))) *)
  w 0xa94d0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&208))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&336))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94c0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91e27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&480))) *)
  w 0xa91f2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9560fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&352))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95717e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa9002788;         (* arm_STP X8 X9 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9012f8a;         (* arm_STP X10 X11 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9580fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95917e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa9022788;         (* arm_STP X8 X9 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9032f8a;         (* arm_STP X10 X11 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91037ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91103ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&272))) *)
  w 0xa95213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95a23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95b2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9531be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91a37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa91f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa95c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&448))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa95d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9012387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9421b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9432387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9021b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9032387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9421b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9460f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9432347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&48))) *)
  w 0xa9470f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94a1b45;         (* arm_LDP X5 X6 X26 (Immediate_Offset (iword (&160))) *)
  w 0xa94e0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&224))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94b2347;         (* arm_LDP X7 X8 X26 (Immediate_Offset (iword (&176))) *)
  w 0xa94f0f44;         (* arm_LDP X4 X3 X26 (Immediate_Offset (iword (&240))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9041b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa9052387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&80))) *)
  w 0xa95e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa91f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa95c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&448))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa95d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9012387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9421b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9432387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9021b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9032387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9441b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa94a0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9452387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&80))) *)
  w 0xa94b0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa9052387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&80))) *)
  w 0xa95e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa95c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&448))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa95d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9061b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa9072387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&112))) *)
  w 0xa9421b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9540fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9432387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9550fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&336))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9503bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa94c2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa90e07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f0fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9442b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&64))) *)
  w 0xa945338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&80))) *)
  w 0xa9503bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa9562be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&368))) *)
  w 0xa95c3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95d43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa91c07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d0fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9582be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9543bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&320))) *)
  w 0xa95543ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa95a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9463b8d;         (* arm_LDP X13 X14 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa947438f;         (* arm_LDP X15 X16 X28 (Immediate_Offset (iword (&112))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa9060780;         (* arm_STP X0 X1 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa9070f82;         (* arm_STP X2 X3 X28 (Immediate_Offset (iword (&112))) *)
  w 0xa95e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&384))) *)
  w 0xa91903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&400))) *)
  w 0xa9461b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa94e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9472387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&112))) *)
  w 0xa94f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9461b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa95c0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&448))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9472387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&112))) *)
  w 0xa95d0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9552be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&336))) *)
  w 0xa95c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95a23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95b2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91a37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&416))) *)
  w 0xa91b03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&432))) *)
  w 0xa9580fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95917e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91c27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa95f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa91e1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&480))) *)
  w 0xa91f23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9001b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9012387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa95e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&480))) *)
  w 0xa95c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&448))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&496))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&480))) *)
  w 0xa91f03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&496))) *)
  w 0xa9401383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa95c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&448))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9411b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa900378c;         (* arm_STP X12 X13 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa901038e;         (* arm_STP X14 X0 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9540fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&320))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95517e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90e27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&416))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95b17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9172fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9421383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa95c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&448))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9431b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa902378c;         (* arm_STP X12 X13 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa903038e;         (* arm_STP X14 X0 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa95813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&384))) *)
  w 0xa95c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&448))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9591be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&464))) *)
  w 0xa94e1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95e0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&480))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94f23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&240))) *)
  w 0xa95f0fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&496))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9561be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa9400f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9410f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9012387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9021b85;         (* arm_STP X5 X6 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9032387;         (* arm_STP X7 X8 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9461383;         (* arm_LDP X3 X4 X28 (Immediate_Offset (iword (&96))) *)
  w 0xa95c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&448))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa95d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&464))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9471b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&112))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9402387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&0))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9412b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9551be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa900378c;         (* arm_STP X12 X13 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa901038e;         (* arm_STP X14 X0 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa95a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&416))) *)
  w 0xa9422387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&32))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9432b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa95b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&432))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa902378c;         (* arm_STP X12 X13 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa903038e;         (* arm_STP X14 X0 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&384))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9592be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&400))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0xa95c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa9400f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9410f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xa95c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa9420f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa9430f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xf100077b;         (* arm_SUBS X27 X27 (rvalue (word 1)) *)
  w 0x54fd8bc1;         (* arm_BNE (word 2077048) *)
  w 0xf94647fd;         (* arm_LDR X29 SP (Immediate_Offset (word 3208)) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94d17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90e27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x92400068;         (* arm_AND X8 X3 (rvalue (word 1)) *)
  w 0xcb0803e8;         (* arm_NEG X8 X8 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0x92608109;         (* arm_AND X9 X8 (rvalue (word 18446744069414584321)) *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x93c30483;         (* arm_EXTR X3 X4 X3 1 *)
  w 0x93c404a4;         (* arm_EXTR X4 X5 X4 1 *)
  w 0x93c504c5;         (* arm_EXTR X5 X6 X5 1 *)
  w 0x93c604e6;         (* arm_EXTR X6 X7 X6 1 *)
  w 0xa90e13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9461be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94723e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa95023e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&256))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9512be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91037ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91103ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9520fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&288))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa95317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&304))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d0f;         (* arm_LSL X15 X8 32 *)
  w 0xeb0f0110;         (* arm_SUBS X16 X8 X15 *)
  w 0xd360fd11;         (* arm_LSR X17 X8 32 *)
  w 0xda110108;         (* arm_SBC X8 X8 X17 *)
  w 0xab0f0129;         (* arm_ADDS X9 X9 X15 *)
  w 0xba11014a;         (* arm_ADCS X10 X10 X17 *)
  w 0xba10016b;         (* arm_ADCS X11 X11 X16 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xd3607d2f;         (* arm_LSL X15 X9 32 *)
  w 0xeb0f0130;         (* arm_SUBS X16 X9 X15 *)
  w 0xd360fd31;         (* arm_LSR X17 X9 32 *)
  w 0xda110129;         (* arm_SBC X9 X9 X17 *)
  w 0xab0f014a;         (* arm_ADDS X10 X10 X15 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xd3607d4f;         (* arm_LSL X15 X10 32 *)
  w 0xeb0f0150;         (* arm_SUBS X16 X10 X15 *)
  w 0xd360fd51;         (* arm_LSR X17 X10 32 *)
  w 0xda11014a;         (* arm_SBC X10 X10 X17 *)
  w 0xab0f016b;         (* arm_ADDS X11 X11 X15 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xeb0f0170;         (* arm_SUBS X16 X11 X15 *)
  w 0xd360fd71;         (* arm_LSR X17 X11 32 *)
  w 0xda11016b;         (* arm_SBC X11 X11 X17 *)
  w 0xab0f0108;         (* arm_ADDS X8 X8 X15 *)
  w 0xba110129;         (* arm_ADCS X9 X9 X17 *)
  w 0xba10014a;         (* arm_ADCS X10 X10 X16 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2407fe3;         (* arm_MOV X3 (rvalue (word 4294967295)) *)
  w 0xb26083e5;         (* arm_MOV X5 (rvalue (word 18446744069414584321)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xfa1f014e;         (* arm_SBCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa91427e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9152fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xab0400a5;         (* arm_ADDS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0xfa0400df;         (* arm_SBCS XZR X6 X4 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xfa04011f;         (* arm_SBCS XZR X8 X4 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xda9f03e3;         (* arm_CSETM X3 Condition_NE *)
  w 0xeb0300a5;         (* arm_SUBS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xfa0400c6;         (* arm_SBCS X6 X6 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda040108;         (* arm_SBC X8 X8 X4 *)
  w 0xa9161be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&368))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa95623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&352))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9572be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&368))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa91637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&352))) *)
  w 0xa91703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&368))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9500fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9510fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9500fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9510fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9141be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9541be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9500fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&256))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9510fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&272))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9101be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&256))) *)
  w 0xa91123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&272))) *)
  w 0xa9522be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&288))) *)
  w 0xa95333eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9503bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&256))) *)
  w 0xa95143ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&272))) *)
  w 0x9b0d7d20;         (* arm_MUL X0 X9 X13 *)
  w 0x9bcd7d21;         (* arm_UMULH X1 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d22;         (* arm_UMULH X2 X9 X14 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d23;         (* arm_UMULH X3 X9 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d24;         (* arm_UMULH X4 X9 X16 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110021;         (* arm_ADDS X1 X1 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bd07d45;         (* arm_UMULH X5 X10 X16 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab110042;         (* arm_ADDS X2 X2 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bd07d66;         (* arm_UMULH X6 X11 X16 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9a1f00c6;         (* arm_ADC X6 X6 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab110063;         (* arm_ADDS X3 X3 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba110084;         (* arm_ADCS X4 X4 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9bd07d87;         (* arm_UMULH X7 X12 X16 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab110084;         (* arm_ADDS X4 X4 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba1100a5;         (* arm_ADCS X5 X5 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba1100c6;         (* arm_ADCS X6 X6 X17 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xa9562be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&352))) *)
  w 0xa95733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&368))) *)
  w 0xa94e3bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f43ef;         (* arm_LDP X15 X16 SP (Immediate_Offset (iword (&240))) *)
  w 0x9b0d7d33;         (* arm_MUL X19 X9 X13 *)
  w 0x9bcd7d34;         (* arm_UMULH X20 X9 X13 *)
  w 0x9b0e7d31;         (* arm_MUL X17 X9 X14 *)
  w 0x9bce7d35;         (* arm_UMULH X21 X9 X14 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0f7d31;         (* arm_MUL X17 X9 X15 *)
  w 0x9bcf7d36;         (* arm_UMULH X22 X9 X15 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b107d31;         (* arm_MUL X17 X9 X16 *)
  w 0x9bd07d37;         (* arm_UMULH X23 X9 X16 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0x9b0d7d51;         (* arm_MUL X17 X10 X13 *)
  w 0xab110294;         (* arm_ADDS X20 X20 X17 *)
  w 0x9b0e7d51;         (* arm_MUL X17 X10 X14 *)
  w 0xba1102b5;         (* arm_ADCS X21 X21 X17 *)
  w 0x9b0f7d51;         (* arm_MUL X17 X10 X15 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b107d51;         (* arm_MUL X17 X10 X16 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bd07d58;         (* arm_UMULH X24 X10 X16 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9bcd7d51;         (* arm_UMULH X17 X10 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9bce7d51;         (* arm_UMULH X17 X10 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9bcf7d51;         (* arm_UMULH X17 X10 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9a1f0318;         (* arm_ADC X24 X24 XZR *)
  w 0x9b0d7d71;         (* arm_MUL X17 X11 X13 *)
  w 0xab1102b5;         (* arm_ADDS X21 X21 X17 *)
  w 0x9b0e7d71;         (* arm_MUL X17 X11 X14 *)
  w 0xba1102d6;         (* arm_ADCS X22 X22 X17 *)
  w 0x9b0f7d71;         (* arm_MUL X17 X11 X15 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b107d71;         (* arm_MUL X17 X11 X16 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bd07d79;         (* arm_UMULH X25 X11 X16 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9bcd7d71;         (* arm_UMULH X17 X11 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9bce7d71;         (* arm_UMULH X17 X11 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9bcf7d71;         (* arm_UMULH X17 X11 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9a1f0339;         (* arm_ADC X25 X25 XZR *)
  w 0x9b0d7d91;         (* arm_MUL X17 X12 X13 *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9b0e7d91;         (* arm_MUL X17 X12 X14 *)
  w 0xba1102f7;         (* arm_ADCS X23 X23 X17 *)
  w 0x9b0f7d91;         (* arm_MUL X17 X12 X15 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9b107d91;         (* arm_MUL X17 X12 X16 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9bd07d9e;         (* arm_UMULH X30 X12 X16 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0x9bcd7d91;         (* arm_UMULH X17 X12 X13 *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9bce7d91;         (* arm_UMULH X17 X12 X14 *)
  w 0xba110318;         (* arm_ADCS X24 X24 X17 *)
  w 0x9bcf7d91;         (* arm_UMULH X17 X12 X15 *)
  w 0xba110339;         (* arm_ADCS X25 X25 X17 *)
  w 0x9a1f03de;         (* arm_ADC X30 X30 XZR *)
  w 0xab130000;         (* arm_ADDS X0 X0 X19 *)
  w 0xba140021;         (* arm_ADCS X1 X1 X20 *)
  w 0xba150042;         (* arm_ADCS X2 X2 X21 *)
  w 0xba160063;         (* arm_ADCS X3 X3 X22 *)
  w 0xba170084;         (* arm_ADCS X4 X4 X23 *)
  w 0xba1800a5;         (* arm_ADCS X5 X5 X24 *)
  w 0xba1900c6;         (* arm_ADCS X6 X6 X25 *)
  w 0xba1e00e7;         (* arm_ADCS X7 X7 X30 *)
  w 0x9a1f03e8;         (* arm_ADC X8 XZR XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f0021;         (* arm_ADDS X1 X1 X15 *)
  w 0xba110042;         (* arm_ADCS X2 X2 X17 *)
  w 0xba100063;         (* arm_ADCS X3 X3 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xd3607c2f;         (* arm_LSL X15 X1 32 *)
  w 0xeb0f0030;         (* arm_SUBS X16 X1 X15 *)
  w 0xd360fc31;         (* arm_LSR X17 X1 32 *)
  w 0xda110021;         (* arm_SBC X1 X1 X17 *)
  w 0xab0f0042;         (* arm_ADDS X2 X2 X15 *)
  w 0xba110063;         (* arm_ADCS X3 X3 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607c4f;         (* arm_LSL X15 X2 32 *)
  w 0xeb0f0050;         (* arm_SUBS X16 X2 X15 *)
  w 0xd360fc51;         (* arm_LSR X17 X2 32 *)
  w 0xda110042;         (* arm_SBC X2 X2 X17 *)
  w 0xab0f0063;         (* arm_ADDS X3 X3 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba100021;         (* arm_ADCS X1 X1 X16 *)
  w 0x9a1f0042;         (* arm_ADC X2 X2 XZR *)
  w 0xd3607c6f;         (* arm_LSL X15 X3 32 *)
  w 0xeb0f0070;         (* arm_SUBS X16 X3 X15 *)
  w 0xd360fc71;         (* arm_LSR X17 X3 32 *)
  w 0xda110063;         (* arm_SBC X3 X3 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba110021;         (* arm_ADCS X1 X1 X17 *)
  w 0xba100042;         (* arm_ADCS X2 X2 X16 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba050021;         (* arm_ADCS X1 X1 X5 *)
  w 0xba060042;         (* arm_ADCS X2 X2 X6 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a893108;         (* arm_CSEL X8 X8 X9 Condition_CC *)
  w 0xb1000404;         (* arm_ADDS X4 X0 (rvalue (word 1)) *)
  w 0xfa0b0025;         (* arm_SBCS X5 X1 X11 *)
  w 0xfa1f0046;         (* arm_SBCS X6 X2 XZR *)
  w 0xfa0a0067;         (* arm_SBCS X7 X3 X10 *)
  w 0xfa1f0109;         (* arm_SBCS X9 X8 XZR *)
  w 0x9a843000;         (* arm_CSEL X0 X0 X4 Condition_CC *)
  w 0x9a853021;         (* arm_CSEL X1 X1 X5 Condition_CC *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0xa90e07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f0fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94813e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94c23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&192))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa94d2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&208))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9491be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xd3607d8f;         (* arm_LSL X15 X12 32 *)
  w 0xeb0f0190;         (* arm_SUBS X16 X12 X15 *)
  w 0xd360fd91;         (* arm_LSR X17 X12 32 *)
  w 0xda11018c;         (* arm_SBC X12 X12 X17 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba100000;         (* arm_ADCS X0 X0 X16 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607daf;         (* arm_LSL X15 X13 32 *)
  w 0xeb0f01b0;         (* arm_SUBS X16 X13 X15 *)
  w 0xd360fdb1;         (* arm_LSR X17 X13 32 *)
  w 0xda1101ad;         (* arm_SBC X13 X13 X17 *)
  w 0xab0f01ce;         (* arm_ADDS X14 X14 X15 *)
  w 0xba110000;         (* arm_ADCS X0 X0 X17 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xd3607dcf;         (* arm_LSL X15 X14 32 *)
  w 0xeb0f01d0;         (* arm_SUBS X16 X14 X15 *)
  w 0xd360fdd1;         (* arm_LSR X17 X14 32 *)
  w 0xda1101ce;         (* arm_SBC X14 X14 X17 *)
  w 0xab0f0000;         (* arm_ADDS X0 X0 X15 *)
  w 0xba11018c;         (* arm_ADCS X12 X12 X17 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xd3607c0f;         (* arm_LSL X15 X0 32 *)
  w 0xeb0f0010;         (* arm_SUBS X16 X0 X15 *)
  w 0xd360fc11;         (* arm_LSR X17 X0 32 *)
  w 0xda110000;         (* arm_SBC X0 X0 X17 *)
  w 0xab0f018c;         (* arm_ADDS X12 X12 X15 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x9a1f0000;         (* arm_ADC X0 X0 XZR *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xfa1f01c4;         (* arm_SBCS X4 X14 XZR *)
  w 0xfa0a0005;         (* arm_SBCS X5 X0 X10 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90c37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&208))) *)
  w 0xa95413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9551be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&336))) *)
  w 0xa90013a3;         (* arm_STP X3 X4 X29 (Immediate_Offset (iword (&0))) *)
  w 0xa9011ba5;         (* arm_STP X5 X6 X29 (Immediate_Offset (iword (&16))) *)
  w 0xa94c13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90413a3;         (* arm_STP X3 X4 X29 (Immediate_Offset (iword (&64))) *)
  w 0xa9051ba5;         (* arm_STP X5 X6 X29 (Immediate_Offset (iword (&80))) *)
  w 0xf94643f4;         (* arm_LDR X20 SP (Immediate_Offset (word 3200)) *)
  w 0xa94e13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94f1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&240))) *)
  w 0xaa040067;         (* arm_ORR X7 X3 X4 *)
  w 0xaa0600a8;         (* arm_ORR X8 X5 X6 *)
  w 0xaa0800e9;         (* arm_ORR X9 X7 X8 *)
  w 0xf100013f;         (* arm_CMP X9 (rvalue (word 0)) *)
  w 0x9a9403f4;         (* arm_CSEL X20 XZR X20 Condition_EQ *)
  w 0x92800007;         (* arm_MOVN X7 (word 0) 0 *)
  w 0xb2407fe8;         (* arm_MOV X8 (rvalue (word 4294967295)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0xeb0300e7;         (* arm_SUBS X7 X7 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xfa0503e9;         (* arm_NGCS X9 X5 *)
  w 0xda06014a;         (* arm_SBC X10 X10 X6 *)
  w 0xf100029f;         (* arm_CMP X20 (rvalue (word 0)) *)
  w 0x9a8310e7;         (* arm_CSEL X7 X7 X3 Condition_NE *)
  w 0x9a841108;         (* arm_CSEL X8 X8 X4 Condition_NE *)
  w 0x9a851129;         (* arm_CSEL X9 X9 X5 Condition_NE *)
  w 0x9a86114a;         (* arm_CSEL X10 X10 X6 Condition_NE *)
  w 0xa90223a7;         (* arm_STP X7 X8 X29 (Immediate_Offset (iword (&32))) *)
  w 0xa9032ba9;         (* arm_STP X9 X10 X29 (Immediate_Offset (iword (&48))) *)
  w 0x913243ff;         (* arm_ADD SP SP (rvalue (word 3216)) *)
  w 0x6cc13fee;         (* arm_LDP D14 D15 SP (Postimmediate_Offset (iword (&16))) *)
  w 0x6cc137ec;         (* arm_LDP D12 D13 SP (Postimmediate_Offset (iword (&16))) *)
  w 0x6cc12fea;         (* arm_LDP D10 D11 SP (Postimmediate_Offset (iword (&16))) *)
  w 0x6cc127e8;         (* arm_LDP D8 D9 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p256_montjscalarmulbase_alt_table_data =
  last p256_montjscalarmulbase_alt_const_data_list;;

let P256_MONTJSCALARMULBASE_ALT_EXEC =
  time ARM_MK_EXEC_RULE p256_montjscalarmulbase_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* The table as a single 32768-byte memory read, and the two correctness     *)
(* statements: the core from pc+0x2c (after the register saves and the stack *)
(* adjustment) to pc+0x8934 with SP = stackpointer and a 3216-byte frame,    *)
(* and the subroutine with its 3376-byte stack frame below stackpointer.     *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p256_montjscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,32768)) s =
   num_of_bytelist p256_montjscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num`
       p256_montjscalarmulbase_alt_table_data)]);;

let p256_comb4_correct_tm =
 `!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x278)) /\
        ALL (nonoverlapping (stackpointer,3216))
            [(word pc,0x8964); (word tables,32768); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x8964)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word(pc + 0x2c) /\
                  bytes_loaded s (word tables)
                    p256_montjscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = word (pc + 0x8934) /\
                  represents_p256 (group_pow p256_group G_256 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,3216)])`;;

let p256_comb4_subroutine_correct_tm =
 `!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x278)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 3376),3376))
            [(word pc,0x8964); (word tables,32768); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x8964)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p256_montjscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p256 (group_pow p256_group G_256 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
            [memory :> bytes(res,96);
             memory :> bytes(word_sub stackpointer (word 3376),3376)])`;;

(* ========================================================================= *)
(* The contracts of the code segments of p256_montjscalarmulbase_alt         *)
(* (pc+0x2c .. pc+0x8934), as statement terms:                               *)
(*                                                                           *)
(*   p256_comb4_entry_tm   ENTRY   pc+0x2c   .. pc+0x111c, composed of       *)
(*   p256_comb4_entry1_tm  ENTRY1  pc+0x2c   .. pc+0x278 (scalar, records)   *)
(*   p256_comb4_entry2_tm  ENTRY2  pc+0x278  .. pc+0x111c (scan, H2, x26)    *)
(*   p256_comb4_begin_tm   BEGIN   pc+0x111c .. pc+0x2c00                    *)
(*   p256_comb4_column_tm  COLUMN  pc+0x2c04 .. pc+0x7a8c (the loop body)    *)
(*   p256_comb4_last_tm    LAST    pc+0x7a90 .. pc+0x88bc                    *)
(*   p256_comb4_final_tm   FINAL   pc+0x88bc .. pc+0x8934                    *)
(*                                                                           *)
(* proved as P256_COMB4_ENTRY1, _ENTRY2 (giving P256_COMB4_ENTRY), _BEGIN,   *)
(* _COLUMN, _LAST and _FINAL; the records of ENTRY1/ENTRY2 are               *)
(* p256_comb4_idxrec and p256_comb4_maskrec. The                             *)
(* composition checks that the conclusion of each theorem is exactly its     *)
(* term. Between them: mov x27, #7 at pc+0x2c00 and the bne of the loop at   *)
(* pc+0x7a8c. Field elements are nums v < p_256 in 32-byte slots,            *)
(* read (memory :> bytes(A,8 * 4)) s = v. ENTRY starts from the top-level    *)
(* precondition and gives the looked-up entries of all 8 columns, the flip   *)
(* word of the recoding, the saved result pointer and the constant H2. The   *)
(* others take their inputs as universally quantified nums and give their    *)
(* outputs as existentially quantified nums with the equation of the column  *)
(* computation (p256_comb_begin, _column, _last) producing them, so they     *)
(* depend neither on the scalar nor on the iteration. The slots of the       *)
(* field computations are sp+0 .. sp+640 (sp+160 holding H2, never written   *)
(* after ENTRY); the entries are at sp+1024 + 256 j + 64 s (x part, the y    *)
(* part 32 bytes later) for column j and table s; the flip word at sp+3200,  *)
(* the result pointer at sp+3208. No theorems or constants are defined here. *)
(* ========================================================================= *)

let p256_comb4_entry_tm = `!res scalar n tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x278)) /\
    ALL (nonoverlapping (stackpointer,3216))
        [(word pc,0x8964); (word tables,32768); (res,96); (scalar,32)] /\
    nonoverlapping (res,96) (word pc,0x8964)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x2c) /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_alt_table_data /\
              read SP s = stackpointer /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read PC s = word (pc + 0x111c) /\
              read X26 s = word_add stackpointer (word 2816) /\
              read X28 s = word_add stackpointer (word 512) /\
              read (memory :> bytes(word_add stackpointer (word 160),8 * 4)) s =
              p256_comb_h2 /\
              read (memory :> bytes64 (word_add stackpointer (word 3200))) s =
              word(bitval(p256_comb_flip n)) /\
              read (memory :> bytes64 (word_add stackpointer (word 3208))) s =
              res /\
              (!j t. j < 8 /\ t < 4
                     ==> read (memory :> bytes(word_add stackpointer
                                (word(1024 + 256 * j + 64 * t)),8 * 4)) s =
                         p256_comb_ent_x n j t /\
                         read (memory :> bytes(word_add stackpointer
                                (word(1056 + 256 * j + 64 * t)),8 * 4)) s =
                         p256_comb_ent_v n j t))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X26; X27; X28; X29; X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE [memory :> bytes(stackpointer,3216)])`;;

let p256_comb4_entry1_tm = `!res scalar n tables pc stackpointer.
    aligned 16 stackpointer /\
    ALL (nonoverlapping (stackpointer,3216))
        [(word pc,0x8964); (res,96); (scalar,32)]
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x2c) /\
              read SP s = stackpointer /\
              C_ARGUMENTS [res; scalar] s /\
              bignum_from_memory (scalar,4) s = n)
         (\s. read PC s = word (pc + 0x278) /\
              read X3 s = word_add stackpointer (word 3072) /\
              read X28 s = word_add stackpointer (word 512) /\
              read (memory :> bytes64 (word_add stackpointer (word 3200))) s =
              word(bitval(p256_comb_flip n)) /\
              read (memory :> bytes64 (word_add stackpointer (word 3208))) s =
              res /\
              (!t. t < 4
                   ==> read (memory :> bytes128 (word_add stackpointer
                              (word (3072 + 32 * t)))) s =
                       word(p256_comb4_idxrec n t) /\
                       read (memory :> bytes128 (word_add stackpointer
                              (word (3088 + 32 * t)))) s =
                       word(p256_comb4_maskrec n t)))
     (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15;
                 X16; X17; X19; X20; X21; X22; X23; X24; X25; X28] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 3072),144)])`;;

let p256_comb4_entry2_tm = `!n tables pc stackpointer.
    aligned 16 stackpointer /\
    adrp_within_bounds (word tables) (word(pc + 0x278)) /\
    ALL (nonoverlapping (stackpointer,3216))
        [(word pc,0x8964); (word tables,32768)]
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word(pc + 0x278) /\
              bytes_loaded s (word tables)
                p256_montjscalarmulbase_alt_table_data /\
              read SP s = stackpointer /\
              read X3 s = word_add stackpointer (word 3072) /\
              (!t. t < 4
                   ==> read (memory :> bytes128 (word_add stackpointer
                              (word (3072 + 32 * t)))) s =
                       word(p256_comb4_idxrec n t) /\
                       read (memory :> bytes128 (word_add stackpointer
                              (word (3088 + 32 * t)))) s =
                       word(p256_comb4_maskrec n t)))
         (\s. read PC s = word (pc + 0x111c) /\
              read X26 s = word_add stackpointer (word 2816) /\
              read (memory :> bytes(word_add stackpointer (word 160),8 * 4)) s =
              p256_comb_h2 /\
              (!j t. j < 8 /\ t < 4
                     ==> read (memory :> bytes(word_add stackpointer
                                (word(1024 + 256 * j + 64 * t)),8 * 4)) s =
                         p256_comb_ent_x n j t /\
                         read (memory :> bytes(word_add stackpointer
                                (word(1056 + 256 * j + 64 * t)),8 * 4)) s =
                         p256_comb_ent_v n j t))
     (MAYCHANGE [PC; X1; X2; X3; X4; X26] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13;
                 Q14; Q15; Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25;
                 Q26; Q27; Q28; Q29; Q30; Q31] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word 160),32);
                 memory :> bytes(word_add stackpointer (word 1024),2048)])`;;

let p256_comb4_begin_tm = `!pc tables stackpointer tp
     i_x0 i_v0 i_x1 i_v1 i_x2 i_v2 i_x3 i_v3.
    aligned 16 stackpointer /\
    nonoverlapping (word pc,0x8964) (stackpointer,3216) /\
    nonoverlapping (tp,256) (stackpointer,640) /\
    i_x0 < p_256 /\
    i_v0 < p_256 /\
    i_x1 < p_256 /\
    i_v1 < p_256 /\
    i_x2 < p_256 /\
    i_v2 < p_256 /\
    i_x3 < p_256 /\
    i_v3 < p_256
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word (pc + 0x111c) /\
              read SP s = stackpointer /\
              read X26 s = tp /\
              read X28 s = word_add stackpointer (word 512) /\
              read (memory :> bytes(word_add stackpointer (word 160),8 * 4)) s =
              p256_comb_h2 /\
              read (memory :> bytes(tp,8 * 4)) s = i_x0 /\
              read (memory :> bytes(word_add tp (word 32),8 * 4)) s = i_v0 /\
              read (memory :> bytes(word_add tp (word 64),8 * 4)) s = i_x1 /\
              read (memory :> bytes(word_add tp (word 96),8 * 4)) s = i_v1 /\
              read (memory :> bytes(word_add tp (word 128),8 * 4)) s = i_x2 /\
              read (memory :> bytes(word_add tp (word 160),8 * 4)) s = i_v2 /\
              read (memory :> bytes(word_add tp (word 192),8 * 4)) s = i_x3 /\
              read (memory :> bytes(word_add tp (word 224),8 * 4)) s = i_v3)
         (\s. read PC s = word (pc + 0x2c00) /\
              (?o_xU o_yU o_xV o_yV o_W.
                 p256_comb_begin
                   (&i_x0) (&i_v0) (&i_x1) (&i_v1)
                   (&i_x2) (&i_v2) (&i_x3) (&i_v3) =
                 (&o_xU,&o_yU,&o_xV,&o_yV,&o_W) /\
                 o_xU < p_256 /\
                 o_yU < p_256 /\
                 o_xV < p_256 /\
                 o_yV < p_256 /\
                 o_W < p_256 /\
                 read (memory :> bytes(stackpointer,8 * 4)) s = o_xU /\
                 read (memory :> bytes(word_add stackpointer (word 32),8 * 4))
                   s = o_yU /\
                 read (memory :> bytes(word_add stackpointer (word 64),8 * 4))
                   s = o_xV /\
                 read (memory :> bytes(word_add stackpointer (word 96),8 * 4))
                   s = o_yV /\
                 read (memory :> bytes(word_add stackpointer (word 128),8 * 4))
                   s = o_W))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(stackpointer,160);
                 memory :> bytes(word_add stackpointer (word 192),448)])`;;

let p256_comb4_column_tm = `!pc tables stackpointer tp x27v
     i_xU i_yU i_xV i_yV i_W
     i_x0 i_v0 i_x1 i_v1 i_x2 i_v2 i_x3 i_v3.
    aligned 16 stackpointer /\
    nonoverlapping (word pc,0x8964) (stackpointer,3216) /\
    nonoverlapping (tp,256) (stackpointer,640) /\
    i_xU < p_256 /\
    i_yU < p_256 /\
    i_xV < p_256 /\
    i_yV < p_256 /\
    i_W < p_256 /\
    i_x0 < p_256 /\
    i_v0 < p_256 /\
    i_x1 < p_256 /\
    i_v1 < p_256 /\
    i_x2 < p_256 /\
    i_v2 < p_256 /\
    i_x3 < p_256 /\
    i_v3 < p_256
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word (pc + 0x2c04) /\
              read SP s = stackpointer /\
              read X26 s = word_add tp (word 256) /\
              read X27 s = x27v /\
              read X28 s = word_add stackpointer (word 512) /\
              read (memory :> bytes(word_add stackpointer (word 160),8 * 4)) s =
              p256_comb_h2 /\
              read (memory :> bytes(stackpointer,8 * 4)) s = i_xU /\
              read (memory :> bytes(word_add stackpointer (word 32),8 * 4)) s =
              i_yU /\
              read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s =
              i_xV /\
              read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s =
              i_yV /\
              read (memory :> bytes(word_add stackpointer (word 128),8 * 4)) s =
              i_W /\
              read (memory :> bytes(tp,8 * 4)) s = i_x0 /\
              read (memory :> bytes(word_add tp (word 32),8 * 4)) s = i_v0 /\
              read (memory :> bytes(word_add tp (word 64),8 * 4)) s = i_x1 /\
              read (memory :> bytes(word_add tp (word 96),8 * 4)) s = i_v1 /\
              read (memory :> bytes(word_add tp (word 128),8 * 4)) s = i_x2 /\
              read (memory :> bytes(word_add tp (word 160),8 * 4)) s = i_v2 /\
              read (memory :> bytes(word_add tp (word 192),8 * 4)) s = i_x3 /\
              read (memory :> bytes(word_add tp (word 224),8 * 4)) s = i_v3)
         (\s. read PC s = word (pc + 0x7a8c) /\
              read X26 s = tp /\
              read X27 s = word_sub x27v (word 1) /\
              (read ZF s <=> x27v = word 1) /\
              (?o_xU o_yU o_xV o_yV o_W.
                 p256_comb_column
                   (&i_xU) (&i_yU) (&i_xV) (&i_yV) (&i_W)
                   (&i_x0) (&i_v0) (&i_x1) (&i_v1)
                   (&i_x2) (&i_v2) (&i_x3) (&i_v3) =
                 (&o_xU,&o_yU,&o_xV,&o_yV,&o_W) /\
                 o_xU < p_256 /\
                 o_yU < p_256 /\
                 o_xV < p_256 /\
                 o_yV < p_256 /\
                 o_W < p_256 /\
                 read (memory :> bytes(stackpointer,8 * 4)) s = o_xU /\
                 read (memory :> bytes(word_add stackpointer (word 32),8 * 4))
                   s = o_yU /\
                 read (memory :> bytes(word_add stackpointer (word 64),8 * 4))
                   s = o_xV /\
                 read (memory :> bytes(word_add stackpointer (word 96),8 * 4))
                   s = o_yV /\
                 read (memory :> bytes(word_add stackpointer (word 128),8 * 4))
                   s = o_W))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X26; X27; X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(stackpointer,160);
                 memory :> bytes(word_add stackpointer (word 192),448)])`;;

let p256_comb4_last_tm = `!pc tables stackpointer res
     i_xU i_yU i_xV i_yV i_W.
    aligned 16 stackpointer /\
    nonoverlapping (word pc,0x8964) (stackpointer,3216) /\
    i_xU < p_256 /\
    i_yU < p_256 /\
    i_xV < p_256 /\
    i_yV < p_256 /\
    i_W < p_256
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word (pc + 0x7a90) /\
              read SP s = stackpointer /\
              read (memory :> bytes64 (word_add stackpointer (word 3208))) s =
              res /\
              read (memory :> bytes(stackpointer,8 * 4)) s = i_xU /\
              read (memory :> bytes(word_add stackpointer (word 32),8 * 4)) s =
              i_yU /\
              read (memory :> bytes(word_add stackpointer (word 64),8 * 4)) s =
              i_xV /\
              read (memory :> bytes(word_add stackpointer (word 96),8 * 4)) s =
              i_yV /\
              read (memory :> bytes(word_add stackpointer (word 128),8 * 4)) s =
              i_W)
         (\s. read PC s = word (pc + 0x88bc) /\
              read X29 s = res /\
              (?l_XX l_YY l_ZZ.
                 p256_comb_last (&i_xU) (&i_yU) (&i_xV) (&i_yV) (&i_W) =
                 (&l_XX,&l_YY,&l_ZZ) /\
                 l_XX < p_256 /\
                 l_YY < p_256 /\
                 l_ZZ < p_256 /\
                 read (memory :> bytes(word_add stackpointer (word 320),8 * 4))
                   s = l_XX /\
                 read (memory :> bytes(word_add stackpointer (word 224),8 * 4))
                   s = l_YY /\
                 read (memory :> bytes(word_add stackpointer (word 192),8 * 4))
                   s = l_ZZ))
     (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                 X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                 X29; X30] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(stackpointer,160);
                 memory :> bytes(word_add stackpointer (word 192),448)])`;;

let p256_comb4_final_tm = `!res tables pc stackpointer x y z fl.
    aligned 16 stackpointer /\
    nonoverlapping (res,96) (word pc,0x8964) /\
    nonoverlapping (res,96) (stackpointer,3216)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = word (pc + 0x88bc) /\
              read SP s = stackpointer /\
              read X29 s = res /\
              read (memory :> bytes(word_add stackpointer (word 320),8 * 4)) s =
              x /\
              read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s =
              y /\
              read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s =
              z /\
              read (memory :> bytes64 (word_add stackpointer (word 3200))) s =
              fl)
         (\s. read PC s = word (pc + 0x8934) /\
              read (memory :> bytes(res,8 * 4)) s = x /\
              read (memory :> bytes(word_add res (word 64),8 * 4)) s = z /\
              (y < p_256
               ==> read (memory :> bytes(word_add res (word 32),8 * 4)) s =
                   (if ~(fl = word 0) /\ ~(y = 0) then p_256 - y else y)))
     (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X20] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(res,96)])`;;

(* ========================================================================= *)
(* The macro templates of the field operations of                            *)
(* p256_montjscalarmulbase_alt (generated; do not edit                       *)
(* by hand): for each macro, the statement that one instance at pcin (with   *)
(* its operands at [pi, #ni], pi one of SP, X26, X28) computes the exact     *)
(* operation p256_comb_<kind>, in the form taken by ARM_MACRO_SIM_ABBREV_TAC *)
(* (the destination first, then the sources in the macro's order). The       *)
(* inputs are reduced (< p_256); then so is the output. Defines nothing      *)
(* but the terms p256_comb4_<kind>_tmpl, kind one of add, sub, mul, sqr,     *)
(* half, dot.                                                                *)
(* ========================================================================= *)

(* add_p256(Pd,P1,P2) *)

let p256_comb4_add_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = b
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b)
         (\s. read PC s = pcout /\
              (a < p_256 /\ b < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_add (&a) (&b)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* sub_p256(Pd,P1,P2) *)

let p256_comb4_sub_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = b
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b)
         (\s. read PC s = pcout /\
              (a < p_256 /\ b < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_sub (&a) (&b)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* montmul_p256(Pd,P1,P2) *)

let p256_comb4_mul_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = b
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b)
         (\s. read PC s = pcout /\
              (a < p_256 /\ b < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_mul (&a) (&b)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* montsqr_p256(Pd,P1) *)

let p256_comb4_sqr_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\s. read PC s = pcout /\
              (a < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_sqr (&a)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* half_p256(Pd,P1) *)

let p256_comb4_half_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\s. read PC s = pcout /\
              (a < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_half (&a)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* montdot_p256(Pd,P1,P2,P3,P4) *)

let p256_comb4_dot_tmpl =
 `!(t:armstate) pcin pcout pd nd p1 n1 p2 n2 p3 n3 p4 n4.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = b
    ==>
    !c. read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) t = c
    ==>
    !d. read(memory :> bytes(word_add (read p4 t) (word n4),8 * 4)) t = d
    ==>
    aligned 16 (read SP t) /\
    nonoverlapping (word pc,0x8964)
      (word_add (read pd t) (word nd),8 * 4)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc)
                (p256_montjscalarmulbase_alt_mc pc tables) /\
              read PC s = pcin /\
              read SP s = read SP t /\
              read X26 s = read X26 t /\
              read X28 s = read X28 t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s =
              c /\
              read(memory :> bytes(word_add (read p4 t) (word n4),8 * 4)) s =
              d)
         (\s. read PC s = pcout /\
              (a < p_256 /\ b < p_256 /\ c < p_256 /\ d < p_256
               ==> read(memory :> bytes(word_add (read pd t) (word nd),8 * 4))
                     s < p_256 /\
                   &(read(memory :> bytes(word_add (read pd t) (word nd),8 * 4)
                      ) s) =
                   p256_comb_dot (&a) (&b) (&c) (&d)))
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                    X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                    X30] ,,
          MAYCHANGE [memory :> bytes(word_add (read pd t) (word nd),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

(* ========================================================================= *)
(* The code p256_montjscalarmulbase_alt_mc with the table address as the     *)
(* variable tables, and its EXEC theorem, obtained from                      *)
(* P256_MONTJSCALARMULBASE_ALT_EXEC by instantiating the table address       *)
(* variable (no second decoding of the code).                                *)
(* ========================================================================= *)

let p256_montjscalarmulbase_alt_mc' =
  SPECL [`pc:num`; `tables:num`] p256_montjscalarmulbase_alt_mc;;

let P256_MONTJSCALARMULBASE_ALT_EXEC' =
  let tv = rand(lhand(concl p256_montjscalarmulbase_alt_mc'))
  and mc0 = SPEC_ALL p256_montjscalarmulbase_alt_mc in
  let tv0 = rand(lhand(concl mc0)) in
  let f = INST [tv,tv0] in
  let th,arr = P256_MONTJSCALARMULBASE_ALT_EXEC in
  f th, Array.map (function None -> None | Some t -> Some(f t)) arr;;

let P256_COMB4_CORE_EXEC = P256_MONTJSCALARMULBASE_ALT_EXEC';;

let P256_COMB4_ADD_CORE_TAC = P256_COMB4_ADD_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;
let P256_COMB4_SUB_CORE_TAC = P256_COMB4_SUB_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;
let P256_COMB4_MUL_CORE_TAC = P256_COMB4_MUL_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;
let P256_COMB4_SQR_CORE_TAC = P256_COMB4_SQR_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;
let P256_COMB4_HALF_CORE_TAC =
  P256_COMB4_HALF_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;
let P256_COMB4_DOT_CORE_TAC = P256_COMB4_DOT_CORE_GEN_TAC P256_COMB4_CORE_EXEC;;

(* ========================================================================= *)
(* Tactics for the field-computation regions of p256_montjscalarmulbase_alt  *)
(* (BEGIN, COLUMN, LAST): each region is a straight sequence of macro        *)
(* instances, simulated one by one with ARM_MACRO_SIM_ABBREV_TAC and the     *)
(* templates p256_comb4_<kind>_tmpl; at the end the equation of the column   *)
(* computation (p256_comb_begin, _column or _last) is matched against the    *)
(* facts of the instances by COMB_LET_MATCH.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One macro instance: kind, [destination value name; source slot names],    *)
(* with the local variables lvs of the region.                               *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_tmpl kind =
  match kind with
    "add" -> p256_comb4_add_tmpl
  | "sub" -> p256_comb4_sub_tmpl
  | "mul" -> p256_comb4_mul_tmpl
  | "sqr" -> p256_comb4_sqr_tmpl
  | "half" -> p256_comb4_half_tmpl
  | "dot" -> p256_comb4_dot_tmpl
  | _ -> failwith ("p256_comb4_tmpl: " ^ kind);;

let p256_comb4_len kind =
  match kind with
    "add" -> 25 | "sub" -> 19 | "mul" -> 117 | "sqr" -> 95
  | "half" -> 17 | "dot" -> 203
  | _ -> failwith ("p256_comb4_len: " ^ kind);;

let p256_comb4_core kind =
  match kind with
    "add" -> P256_COMB4_ADD_CORE_TAC
  | "sub" -> P256_COMB4_SUB_CORE_TAC
  | "mul" -> P256_COMB4_MUL_CORE_TAC
  | "sqr" -> P256_COMB4_SQR_CORE_TAC
  | "half" -> P256_COMB4_HALF_CORE_TAC
  | "dot" -> P256_COMB4_DOT_CORE_TAC
  | _ -> failwith ("p256_comb4_core: " ^ kind);;

(* The field operations of the node facts *)

let p256_comb4_ops =
  ["p256_comb_add"; "p256_comb_sub"; "p256_comb_mul"; "p256_comb_sqr";
   "p256_comb_half"; "p256_comb_dot"];;

let p256_comb4_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p256_comb4_ops;;

(* A node fact as the template gives it, &v = p256_comb_<op> ..., is turned  *)
(* round, p256_comb_<op> ... = &v, so that later rewriting with the          *)
(* assumptions never expands &v (the facts stay flat for COMB_LET_MATCH).    *)

let P256_COMB4_FLIP_TAC =
  let is_new th =
    let c = concl th in
    is_eq c &&
    (let l, r = dest_eq c in
     is_comb l && rator l = `int_of_num` && is_var(rand l) &&
     p256_comb4_is_opapp r) in
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check is_new);;

(* After each macro the assumption theorems are replaced by fresh            *)
(* assumptions (the justification proves them from the old ones): the        *)
(* simulation keeps adding the state-update equations to the hypotheses of   *)
(* the theorems it derives, which makes every later inference slower.        *)

let P256_COMB4_REASSUME_TAC : tactic =
  fun (asl,w) ->
    let asl' = map (fun (l,th) -> l, ASSUME(concl th)) asl in
    null_meta,[asl',w],
    (fun i ths -> match ths with
       [th] -> itlist (fun (_,a) t -> PROVE_HYP (INSTANTIATE_ALL i a) t) asl th
     | _ -> failwith "P256_COMB4_REASSUME_TAC");;

let P256_COMB4_MACRO_TAC lvs (kind,ilist) =
  ARM_MACRO_SIM_ABBREV_TAC P256_MONTJSCALARMULBASE_ALT_EXEC'
    p256_montjscalarmulbase_alt_mc' (p256_comb4_len kind) lvs
    (p256_comb4_tmpl kind) (p256_comb4_core kind) 0 ilist THEN
  P256_COMB4_FLIP_TAC THEN P256_COMB4_REASSUME_TAC;;

(* With timing, for development *)

let p256_comb4_verbose = ref false;;

let P256_COMB4_MACROS_TAC lvs ops =
  MAP_EVERY (fun ((kind,ilist) as op) (asl,w) ->
      if !p256_comb4_verbose then
        let t0 = Sys.time() in
        let r = P256_COMB4_MACRO_TAC lvs op (asl,w) in
        (Format.print_flush();
         Printf.printf "%s %s: %.2f s, %d assumptions\n"
           kind (hd ilist) (Sys.time() -. t0) (length asl);
         flush stdout; r)
      else P256_COMB4_MACRO_TAC lvs op (asl,w))
    ops;;

(* ------------------------------------------------------------------------- *)
(* The end of a region: the goal (after ENSURES_FINAL_STATE_TAC and the      *)
(* other conjuncts) ?o_1 ... o_m. f args = (&o_1,...,&o_m) /\ o_i < p_256    *)
(* /\ read (memory :> bytes(sp + k_i,8 * 4)) s = o_i; the witnesses are      *)
(* the reads of the output slots in the final state s.                       *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_slot_read =
  let pat0 = `read (memory :> bytes(stackpointer,8 * 4)) s:num`
  and patk =
    `read (memory :> bytes(word_add stackpointer (word k),8 * 4)) s:num`
  and kv = `k:num` and sv = `s:armstate` in
  fun st k ->
    if k = 0 then vsubst [st,sv] pat0
    else vsubst [st,sv; mk_small_numeral k,kv] patk;;

(* COMB_LET_MATCH proves the equation from the facts *)

let P256_COMB4_LET_TAC def args =
  W(fun (asl,w) ->
    let th = COMB_LET_MATCH def args (map snd asl) in
    ACCEPT_TAC th);;

let P256_COMB4_EXISTS_TAC st offs def args =
  MAP_EVERY (EXISTS_TAC o p256_comb4_slot_read st) offs THEN
  ASM_REWRITE_TAC[] THEN
  P256_COMB4_LET_TAC def args;;

(* ------------------------------------------------------------------------- *)
(* A whole region: from the goal p256_comb4_<region>_tm, set up the initial  *)
(* state s0 (with the bound p256_comb_h2 < p_256 of the H2 operand), run     *)
(* pre_tac (the instructions before the macros), the macros, post_tac (the   *)
(* instructions after them), and prove the postcondition: its conjuncts      *)
(* other than the existential by ASM_REWRITE_TAC with extra_ths, the         *)
(* existential by P256_COMB4_EXISTS_TAC. outs are the output values with     *)
(* their slot offsets (p256_comb4_<region>_outs), args the arguments of      *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_H2_LT = prove
 (`p256_comb_h2 < p_256`,
  REWRITE_TAC[p256_comb_h2; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB4_INIT_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ASSUME_TAC P256_COMB4_H2_LT;;

let P256_COMB4_FINISH_TAC extra_ths outs def args =
  W(fun (_,w) ->
    let st = rand w in
    ENSURES_FINAL_STATE_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC extra_ths THEN NO_TAC) THEN
    P256_COMB4_EXISTS_TAC st (map snd outs) def args);;

let P256_COMB4_REGION_TAC pre_tac lvs ops post_tac extra_ths outs def args =
  P256_COMB4_INIT_TAC THEN pre_tac THEN
  P256_COMB4_MACROS_TAC lvs ops THEN post_tac THEN
  P256_COMB4_FINISH_TAC extra_ths outs def args;;

(* ========================================================================= *)
(* The ENTRY1 segment pc+0x2c .. pc+0x278 of p256_montjscalarmulbase_alt:    *)
(* the saved result pointer, x28 = sp + 512, x3 = sp + 3072, the flip word   *)
(* of the recoding, and the index and mask records of the four tables for    *)
(* the table scan (p256_comb4_entry1_tm). Loaded after the shared            *)
(* definitions, the code definition and its EXEC theorem.                    *)
(* ========================================================================= *)

let P256_COMB4_ENTRY1 = prove
 (p256_comb4_entry1_tm,
  P256_COMB4_ENTRY1_TAC P256_MONTJSCALARMULBASE_ALT_EXEC);;

(* ========================================================================= *)
(* Definitions for the table scan of the entry code: the bytes selected by   *)
(* TBL from a byte plane of the table, the 16-byte table chunks, and the     *)
(* scanned 16-byte quarter of an entry.                                      *)
(* ========================================================================= *)

(* Byte selection from a 1024-bit plane by the 16 index lanes (TBL with a
   128-byte table; out-of-range lanes give 0). *)

let p256_scan_tblsel = new_definition
 `p256_scan_tblsel (p:1024 word) (ix:int128) : int128 =
    usimd16 (\x:byte. word_subword p (8 * val x,8):byte) ix`;;

(* The 1024-bit plane r of a table quarter given by its 128 chunks. *)

let p256_scan_plane = new_definition
 `p256_scan_plane (q:num->int128) r : 1024 word =
    word_join
     (word_join (word_join (q(8 * r + 7)) (q(8 * r + 6)):256 word)
                (word_join (q(8 * r + 5)) (q(8 * r + 4)):256 word):512 word)
     (word_join (word_join (q(8 * r + 3)) (q(8 * r + 2)):256 word)
                (word_join (q(8 * r + 1)) (q(8 * r)):256 word):512 word)`;;

(* 16 bytes into a 128-bit word, byte r = f r *)

let p256_scan_bytes16 = new_definition
 `p256_scan_bytes16 (f:num->byte) : int128 =
    word_join
     (word_join
       (word_join (word_join (f 15) (f 14):16 word)
                  (word_join (f 13) (f 12):16 word):32 word)
       (word_join (word_join (f 11) (f 10):16 word)
                  (word_join (f 9) (f 8):16 word):32 word):64 word)
     (word_join
       (word_join (word_join (f 7) (f 6):16 word)
                  (word_join (f 5) (f 4):16 word):32 word)
       (word_join (word_join (f 3) (f 2):16 word)
                  (word_join (f 1) (f 0):16 word):32 word):64 word)`;;

(* The scan result for column (lane) j of a quarter: byte r is lane j of
   the selected plane r, XOR the mask lane. *)

let p256_scan_v = new_definition
 `p256_scan_v (q:num->int128) (ix:int128) (m:int128) j =
    p256_scan_bytes16
     (\r. word_subword (word_xor (p256_scan_tblsel (p256_scan_plane q r) ix) m)
                       (8 * j,8))`;;

(* The 16-byte chunk m (m < 128) of quarter p (p < 16) of the table: quarter
   p = 4 * t + q holds the planes 16 * q .. 16 * q + 15 of table t. *)

let p256_scan_tq = new_definition
 `p256_scan_tq p m : int128 =
    word(num_of_bytelist
          (SUB_LIST(2048 * p + 16 * m,16)
                   p256_montjscalarmulbase_alt_table_data))`;;

(* ========================================================================= *)
(* The layout of the table data p256_montjscalarmulbase_alt_table_data:      *)
(* P256_COMB_TABLE_LAYOUT gives byte b (b < 64) of entry e (e < 128) of      *)
(* table t (t < 4), bytes 0 .. 31 being the x part and bytes 32 .. 63 the y  *)
(* part, in terms of p256_comb_tab: table t consists of 64 byte planes of    *)
(* 128 bytes, plane b holding byte b of all the entries of the table.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The byte planes of a list of numbers: plane b (b < 32) is the list of the *)
(* bytes b of the elements, in order; the planes are concatenated.           *)
(* ------------------------------------------------------------------------- *)

let p256_scan_lconcat = define
 `p256_scan_lconcat ([]:(A list)list) = [] /\
  p256_scan_lconcat (CONS (h:A list) t) = APPEND h (p256_scan_lconcat t)`;;

let p256_scan_bplanes = new_definition
 `p256_scan_bplanes (l:num list) =
    p256_scan_lconcat
     (MAP (\b. MAP (\c. word((c DIV 2 EXP (8 * b)) MOD 256):byte) l)
          (list_of_seq (\b. b) 32))`;;

(* ------------------------------------------------------------------------- *)
(* Linear-time list conversions on explicit lists.                           *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 = GEN_REWRITE_CONV I [pth0]
  and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let P256_SCAN_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 = GEN_REWRITE_CONV I [pth0]
  and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let P256_SCAN_CONCAT_CONV : conv =
  let pth0 = CONJUNCT1 p256_scan_lconcat
  and pth1 = CONJUNCT2 p256_scan_lconcat in
  let conv0 = GEN_REWRITE_CONV I [pth0]
  and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC P256_SCAN_APPEND_CONV)) tm in
  conv;;

(* p256_scan_bplanes (MAP f (SUB_LIST(k,128) p256_comb_tab)), f = FST/SND,
   k a numeral: to an explicit list of 4096 bytes word n *)

let P256_SCAN_BPLANES_CONV : conv =
  let lconv =
    RAND_CONV (REWRITE_CONV[p256_comb_tab] THENC SUB_LIST_CONV) THENC
    P256_SCAN_MAP_CONV (REWRITE_CONV[FST; SND]) in
  RAND_CONV lconv THENC
  REWRITE_CONV[p256_scan_bplanes] THENC
  RAND_CONV (RAND_CONV LIST_OF_SEQ_CONV) THENC
  RAND_CONV (P256_SCAN_MAP_CONV (BETA_CONV THENC
     P256_SCAN_MAP_CONV (BETA_CONV THENC NUM_REDUCE_CONV))) THENC
  P256_SCAN_CONCAT_CONV;;

(* ------------------------------------------------------------------------- *)
(* Generic list lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
        ==> LENGTH (p256_scan_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[p256_scan_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN
  ARITH_TAC);;

let P256_SCAN_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (p256_scan_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; p256_scan_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let P256_SCAN_EL_SUB_LIST = prove
 (`!(l:A list) k n e. e < n /\ k + n <= LENGTH l
                      ==> EL e (SUB_LIST(k,n) l) = EL (k + e) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT] THEN INDUCT_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `e:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
    REWRITE_TAC[ADD_CLAUSES; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P256_SCAN_LENGTH_BPLANES = prove
 (`!l. LENGTH (p256_scan_bplanes l) = 32 * LENGTH l`,
  GEN_TAC THEN REWRITE_TAC[p256_scan_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w))]
                          P256_SCAN_LENGTH_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; GSYM ALL_MEM; MEM_MAP] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ARITH_TAC]);;

let P256_SCAN_EL_BPLANES = prove
 (`!l b e. b < 32 /\ e < LENGTH l
           ==> EL (LENGTH l * b + e) (p256_scan_bplanes l) =
               word((EL e l DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_scan_bplanes] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`LENGTH(l:num list)`; rand(rand(lhand w));
                                `b:num`; `e:num`] P256_SCAN_EL_LCONCAT)) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let P256_SCAN_LENGTH_TAB = prove
 (`LENGTH p256_comb_tab = 512`,
  REWRITE_TAC[p256_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P256_SCAN_LIST_ELS_CONV (conv:conv) : conv =
  let rec lconv tm =
    if is_cons tm then COMB2_CONV (RAND_CONV conv) lconv tm else REFL tm in
  lconv;;

(* ------------------------------------------------------------------------- *)
(* The table data as the byte planes of the 8 coordinate lists (t, h) =      *)
(* (0,FST), (0,SND), (1,FST), ..., (3,SND), group 2 * t + h.                 *)
(* ------------------------------------------------------------------------- *)

let p256_scan_table_groups_tm =
  let mk (t,f) =
    vsubst [mk_small_numeral(128 * t),`k:num`; f,`f:num#num->num`]
     `p256_scan_bplanes (MAP f (SUB_LIST(k,128) p256_comb_tab))` in
  mk_list(map mk (allpairs (fun t f -> (t,f)) (0--3)
                    [`FST:num#num->num`; `SND:num#num->num`]),
          `:byte list`);;

(* The split of the data into the 8 groups (proved inside the next lemma,    *)
(* so that the explicit 32768-byte list is not kept or printed).             *)

let P256_SCAN_LENGTH_TABLE_GROUPS = prove
 (mk_comb(`ALL (\x:byte list. LENGTH x = 4096)`, p256_scan_table_groups_tm),
  REWRITE_TAC[ALL; P256_SCAN_LENGTH_BPLANES; LENGTH_MAP; LENGTH_SUB_LIST;
              P256_SCAN_LENGTH_TAB] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_SCAN_EL_TABLE_GROUP =
  let split = prove
   (mk_eq(`p256_montjscalarmulbase_alt_table_data`,
          mk_comb(`p256_scan_lconcat:(byte list)list->byte list`,
                  p256_scan_table_groups_tm)),
    CONV_TAC(RAND_CONV(RAND_CONV(P256_SCAN_LIST_ELS_CONV
                                   P256_SCAN_BPLANES_CONV) THENC
                       P256_SCAN_CONCAT_CONV)) THEN
    REWRITE_TAC[p256_montjscalarmulbase_alt_table_data]) in
  prove
   (vsubst [p256_scan_table_groups_tm,`gl:(byte list)list`]
     `!g x. g < 8 /\ x < 4096
            ==> EL (4096 * g + x) p256_montjscalarmulbase_alt_table_data =
                EL x (EL g gl)`,
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[split] THEN
    MATCH_MP_TAC P256_SCAN_EL_LCONCAT THEN
    REWRITE_TAC[P256_SCAN_LENGTH_TABLE_GROUPS] THEN
    CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN ASM_REWRITE_TAC[]);;

let P256_SCAN_EL_BPLANES_TAB = prove
 (`!f k b e.
        k + 128 <= 512 /\ b < 32 /\ e < 128
        ==> EL (128 * b + e)
               (p256_scan_bplanes (MAP f (SUB_LIST(k,128) p256_comb_tab))) =
            word((f (EL (k + e) p256_comb_tab) DIV 2 EXP (8 * b)) MOD 256)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`MAP (f:num#num->num) (SUB_LIST(k,128) p256_comb_tab)`;
                 `b:num`; `e:num`] P256_SCAN_EL_BPLANES) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_SUB_LIST; P256_SCAN_LENGTH_TAB] THEN
  SUBGOAL_THEN `MIN 128 (512 - k) = 128` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EL_MAP o lhand o snd) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; P256_SCAN_LENGTH_TAB] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC P256_SCAN_EL_SUB_LIST THEN
  REWRITE_TAC[P256_SCAN_LENGTH_TAB] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The layout lemma: byte b (b < 64) of entry e of table t, i.e. byte b of   *)
(* the x part (b < 32) or byte b - 32 of the y part (b >= 32) of             *)
(* EL (128 * t + e) p256_comb_tab, is at offset 8192 * t + 128 * b + e.      *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_TABLE_LAYOUT = time prove
 (`!t b e.
        t < 4 /\ b < 64 /\ e < 128
        ==> EL (8192 * t + 128 * b + e)
               p256_montjscalarmulbase_alt_table_data =
            word(((if b < 32 then FST(EL (128 * t + e) p256_comb_tab)
                   else SND(EL (128 * t + e) p256_comb_tab))
                  DIV 2 EXP (8 * (b MOD 32))) MOD 256)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `8192 * t + 128 * b + e =
    4096 * (2 * t + b DIV 32) + (128 * (b MOD 32) + e)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`b:num`; `32`] DIVISION) THEN ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P256_SCAN_EL_TABLE_GROUP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `b DIV 32 < 2` MP_TAC THENL
       [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
      MP_TAC(SPECL [`b:num`; `32`] DIVISION) THEN ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(b < 32 /\ b DIV 32 = 0 \/ ~(b < 32) /\ b DIV 32 = 1) /\
                (t = 0 \/ t = 1 \/ t = 2 \/ t = 3)`
  MP_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    ASM_CASES_TAC `b < 32` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIV_UNIQ THENL
     [EXISTS_TAC `b:num`; EXISTS_TAC `b - 32`] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  MATCH_MP_TAC P256_SCAN_EL_BPLANES_TAB THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`b:num`; `32`] DIVISION) THEN ASM_ARITH_TAC);;

(* ========================================================================= *)
(* Word lemmas for the table scan: byte subwords, the four-TBL selection of  *)
(* a byte of a 128-byte plane, and the bytes of the 16-byte joins.           *)
(* ========================================================================= *)

(* Out-of-range subwords are zero, and a conversion applying it. *)

let P256_SCAN_SUBWORD_OUT = prove
 (`!(x:N word) pos len.
      dimindex(:N) <= pos ==> (word_subword x (pos,len):M word) = word 0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_0] THEN
  ASM_MESON_TAC[BIT_TRIVIAL; ARITH_RULE `d <= p ==> d <= p + i:num`]);;

let P256_SCAN_SUBWORD_OUT_CONV tm =
  let th = PART_MATCH (lhand o rand) P256_SCAN_SUBWORD_OUT tm in
  MP th (EQT_ELIM ((DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV)
                     (lhand(concl th))));;

let P256_SCAN_SUBWORD_CONV =
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC P256_SCAN_SUBWORD_OUT_CONV);;

(* The byte-level TBL lemma: a byte of a 1024-bit plane (8 q registers)
   selected by index i is the XOR of the four 2-register TBL lookups with
   indices i, i - 32, i - 64, i - 96 (any byte i; out of range -> 0). *)

let P256_SCAN_TBL4_BYTE = time prove
 (`!(i:byte) (q0:int128) (q1:int128) (q2:int128) (q3:int128)
             (q4:int128) (q5:int128) (q6:int128) (q7:int128).
     word_subword
      (word_join (word_join (word_join q7 q6:256 word)
                            (word_join q5 q4:256 word):512 word)
                 (word_join (word_join q3 q2:256 word)
                            (word_join q1 q0:256 word):512 word)
       :1024 word) (8 * val i,8):byte =
     word_xor
      (word_xor (word_subword (word_join q1 q0:256 word) (8 * val i,8))
                (word_subword (word_join q3 q2:256 word)
                   (8 * val(word_sub i (word 32)),8)))
      (word_xor (word_subword (word_join q5 q4:256 word)
                   (8 * val(word_sub (word_sub i (word 32)) (word 32)),8))
                (word_subword (word_join q7 q6:256 word)
                   (8 * val(word_sub (word_sub (word_sub i (word 32))
                                               (word 32)) (word 32)),8)))`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  SUBST1_TAC(SYM(ISPEC `i:byte` WORD_VAL)) THEN
  MP_TAC(ISPEC `i:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SPEC_TAC(`val(i:byte)`,`k:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC P256_SCAN_SUBWORD_CONV THEN
  REWRITE_TAC[WORD_XOR_0]);;

let P256_SCAN_BYTES16_BYTE = time prove
 (`!f j. j < 16 ==> word_subword (p256_scan_bytes16 f) (8 * j,8):byte = f j`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[p256_scan_bytes16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC P256_SCAN_SUBWORD_CONV THEN REWRITE_TAC[]);;

let P256_SCAN_USIMD16_BYTE = time prove
 (`!(f:byte->byte) ix j. j < 16
       ==> word_subword (usimd16 f ix) (8 * j,8):byte =
           f (word_subword ix (8 * j,8))`,
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[usimd16; usimd8; usimd4; usimd2] THEN
  CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC P256_SCAN_SUBWORD_CONV THEN REWRITE_TAC[]);;

let P256_SCAN_PLANE_SUBWORD = time prove
 (`!q r e. e < 128
       ==> word_subword (p256_scan_plane q r) (8 * e,8):byte =
           word_subword (q(8 * r + e DIV 16):int128) (8 * (e MOD 16),8)`,
  GEN_TAC THEN GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[p256_scan_plane] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC P256_SCAN_SUBWORD_CONV THEN REWRITE_TAC[ADD_CLAUSES]);;

(* ========================================================================= *)
(* The mathematics of the table scan. Main results:                          *)
(*                                                                           *)
(*   P256_SCAN_TABLE_READ_TQ                                                 *)
(*     bytes loaded -> the 16-byte chunks p256_scan_tq p m                   *)
(*   P256_SCAN_ENTRY_X_VAL, P256_SCAN_ENTRY_V_VAL                            *)
(*     two scanned quarters -> the looked-up entry p256_comb_ent_x /         *)
(*     p256_comb_ent_v                                                       *)
(*   P256_SCAN_READ_BYTES32_128                                              *)
(*     a 32-byte read from two 16-byte reads                                 *)
(* ========================================================================= *)

let P256_SCAN_NUM_OF_BYTELIST_BYTE = prove
 (`!l i. i < LENGTH l
         ==> (num_of_bytelist l DIV 2 EXP (8 * i)) MOD 256 = val(EL i l:byte)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[num_of_bytelist; EL; HD; TL; LT_SUC] THEN
  DISCH_TAC THEN MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `num_of_bytelist t` THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 + 8 * i`; EXP_ADD; GSYM DIV_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(h:byte)` THEN
    ASM_ARITH_TAC]);;

let P256_SCAN_SUBWORD_BYTELIST = prove
 (`!l i. i < LENGTH l /\ LENGTH l = 16
         ==> word_subword (word(num_of_bytelist l):int128) (8 * i,8):byte =
             EL i l`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_8;
              DIMINDEX_128] THEN
  ASM_SIMP_TAC[GSYM P256_SCAN_NUM_OF_BYTELIST_BYTE] THEN
  MP_TAC(ISPEC `l:byte list` NUM_OF_BYTELIST_BOUND) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MIN 8 8 = 8` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let P256_SCAN_LENGTH_TABLE_DATA = time prove
 (`LENGTH p256_montjscalarmulbase_alt_table_data = 32768`,
  REWRITE_TAC[p256_montjscalarmulbase_alt_table_data] THEN
  CONV_TAC(LAND_CONV LENGTH_CONV) THEN REFL_TAC);;

let P256_SCAN_TQ_PLANE_BYTE = prove
 (`!p r e. p < 16 /\ r < 16 /\ e < 128
     ==> word_subword (p256_scan_plane (p256_scan_tq p) r) (8 * e,8):byte =
         EL (2048 * p + 128 * r + e) p256_montjscalarmulbase_alt_table_data`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_SCAN_PLANE_SUBWORD] THEN
  REWRITE_TAC[p256_scan_tq] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P256_SCAN_SUBWORD_BYTELIST o
    lhand o snd) THEN
  REWRITE_TAC[LENGTH_SUB_LIST; P256_SCAN_LENGTH_TABLE_DATA] THEN
  MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `e DIV 16 < 8` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MIN 16 (32768 - (2048 * p + 16 * (8 * r + e DIV 16))) = 16`
  SUBST1_TAC THENL [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) P256_SCAN_EL_SUB_LIST o lhand o snd) THEN
  REWRITE_TAC[P256_SCAN_LENGTH_TABLE_DATA] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P256_SCAN_V_BYTE = prove
 (`!q ix m j r.
        j < 16 /\ r < 16
        ==> word_subword (p256_scan_v q ix m j) (8 * r,8):byte =
            word_xor
             (word_subword (p256_scan_plane q r)
                           (8 * val(word_subword ix (8 * j,8):byte),8))
             (word_subword m (8 * j,8))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_scan_v] THEN
  ASM_SIMP_TAC[P256_SCAN_BYTES16_BYTE; WORD_SUBWORD_XOR] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[p256_scan_tblsel] THEN
  ASM_SIMP_TAC[P256_SCAN_USIMD16_BYTE]);;

let P256_SCAN_VAL_BYTES16 = time prove
 (`!f. val(p256_scan_bytes16 f) =
       nsum(0..15) (\r. 2 EXP (8 * r) * val(f r))`,
  GEN_TAC THEN REWRITE_TAC[p256_scan_bytes16] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
           DIMINDEX_64; DIMINDEX_128; ARITH] THEN
  CONV_TAC(RAND_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let P256_SCAN_COMB_IDX_LT = prove
 (`!n j t. p256_comb_idx n j t < 128`,
  REWRITE_TAC[p256_comb_idx] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

(* The records as 16-byte joins of their lanes *)

let P256_SCAN_MOD_LT_EQ = prove
 (`!x y n. x = y /\ x < n ==> x MOD n = y`, MESON_TAC[MOD_LT]);;

let P256_SCAN_IDXREC = prove
 (`!n t. word(p256_comb4_idxrec n t):int128 =
         p256_scan_bytes16
          (\j. if j < 8 then word(p256_comb_idx n j t) else word 255)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; P256_SCAN_VAL_BYTES16] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128; DIMINDEX_8; p256_comb4_idxrec] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `n:num` P256_SCAN_COMB_IDX_LT) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun j -> ASSUME_TAC(SPECL [j; `t:num`] th))
                         [`0`; `1`; `2`; `3`; `4`; `5`; `6`; `7`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `x < 128 ==> x < 256`; MOD_LT] THEN
  MATCH_MP_TAC P256_SCAN_MOD_LT_EQ THEN CONJ_TAC THEN ASM_ARITH_TAC);;

let P256_SCAN_MASKREC = prove
 (`!n t. word(p256_comb4_maskrec n t):int128 =
         p256_scan_bytes16
          (\j. if j < 8 /\ p256_comb_neg n j t then word 255 else word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; P256_SCAN_VAL_BYTES16] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128; DIMINDEX_8; p256_comb4_maskrec] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
         CONV_TAC NUM_REDUCE_CONV));;

let P256_SCAN_IDXREC_BYTE = prove
 (`!n t j. j < 8
           ==> val(word_subword (word(p256_comb4_idxrec n t):int128)
                                (8 * j,8):byte) =
               p256_comb_idx n j t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_SCAN_IDXREC] THEN
  ASM_SIMP_TAC[P256_SCAN_BYTES16_BYTE; ARITH_RULE `j < 8 ==> j < 16`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `t:num`] P256_SCAN_COMB_IDX_LT) THEN
  ARITH_TAC);;

let P256_SCAN_MASKREC_BYTE = prove
 (`!n t j. j < 8
           ==> word_subword (word(p256_comb4_maskrec n t):int128)
                            (8 * j,8):byte =
               if p256_comb_neg n j t then word 255 else word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_SCAN_MASKREC] THEN
  ASM_SIMP_TAC[P256_SCAN_BYTES16_BYTE; ARITH_RULE `j < 8 ==> j < 16`]);;

let P256_SCAN_BYTES16_SELF = time prove
 (`!w:int128. p256_scan_bytes16 (\r. word_subword w (8 * r,8)) = w`,
  GEN_TAC THEN REWRITE_TAC[p256_scan_bytes16] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(LAND_CONV P256_SCAN_SUBWORD_CONV) THEN CONV_TAC BITBLAST_RULE);;

let P256_SCAN_VAL_INT128_BYTES = prove
 (`!w:int128. val w =
              nsum(0..15)
                (\r. 2 EXP (8 * r) * val(word_subword w (8 * r,8):byte))`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM P256_SCAN_BYTES16_SELF] THEN
  REWRITE_TAC[P256_SCAN_VAL_BYTES16]);;

let P256_SCAN_DIGITS_GEN = prove
 (`!n c. nsum(0..n) (\r. 2 EXP (8 * r) * (c DIV 2 EXP (8 * r)) MOD 256) =
         c MOD 2 EXP (8 * (n + 1))`,
  INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1; MULT_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (SUC n + 1) = 8 * (n + 1) + 8`; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD; ARITH_RULE `SUC n = n + 1`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P256_SCAN_TAB_BOUND = time prove
 (`!k. k < 512 ==> FST(EL k p256_comb_tab) < 2 EXP 256 /\
                   SND(EL k p256_comb_tab) < 2 EXP 256`,
  SUBGOAL_THEN
   `ALL (\x:num#num. FST x < 2 EXP 256 /\ SND x < 2 EXP 256) p256_comb_tab`
  MP_TAC THENL
   [REWRITE_TAC[p256_comb_tab; ALL] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[GSYM ALL_EL; P256_SCAN_LENGTH_TAB] THEN MESON_TAC[]]);;

let P256_SCAN_XOR_255 = prove
 (`!x:byte. word_xor x (word 255) = word_not x`,
  CONV_TAC BITBLAST_RULE);;

let P256_SCAN_DIGITS_128 = prove
 (`!c q. nsum(0..15) (\r. 2 EXP (8 * r) *
                          (c DIV 2 EXP (8 * (16 * q + r))) MOD 256) =
         (c DIV 2 EXP (128 * q)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (16 * q + r) = 128 * q + 8 * r`; EXP_ADD;
              GSYM DIV_DIV] THEN
  REWRITE_TAC[P256_SCAN_DIGITS_GEN] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_SCAN_DIGITS_128_NOT = prove
 (`!c q. nsum(0..15) (\r. 2 EXP (8 * r) *
                          (255 - (c DIV 2 EXP (8 * (16 * q + r))) MOD 256)) =
         2 EXP 128 - 1 - (c DIV 2 EXP (128 * q)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM P256_SCAN_DIGITS_128] THEN
  MATCH_MP_TAC(ARITH_RULE `a + b = c ==> a = c - b`) THEN
  REWRITE_TAC[GSYM NSUM_ADD_NUMSEG; GSYM LEFT_ADD_DISTRIB] THEN
  SIMP_TAC[ARITH_RULE `x < 256 ==> 255 - x + x = 255`; MOD_LT_EQ; ARITH_EQ] THEN
  CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_SCAN_BMOD = prove
 (`!q r. q < 4 /\ r < 16
         ==> ((16 * q + r < 32) <=> q < 2) /\
             (16 * q + r) MOD 32 = 16 * (q MOD 2) + r`,
  REPEAT STRIP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q DIV 2` THEN
  SUBGOAL_THEN `q = 0 \/ q = 1 \/ q = 2 \/ q = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The scanned quarter q of table t (quarter 4 * t + q of the data) for
   column j: chunk q MOD 2 of the x part (q < 2) or of the y part (q >= 2)
   of the entry p256_comb_idx n j t, complemented iff q >= 2 and the lookup
   is negated *)

let P256_SCAN_QUARTER_VAL = prove
 (`!n t q j.
     t < 4 /\ q < 4 /\ j < 8
     ==> val(p256_scan_v (p256_scan_tq (4 * t + q))
                         (word(p256_comb4_idxrec n t))
                         (if q < 2 then word 0
                          else word(p256_comb4_maskrec n t))
                         j) =
         (if 2 <= q /\ p256_comb_neg n j t
          then 2 EXP 128 - 1 -
               ((if q < 2
                 then FST(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)
                 else SND(EL (128 * t + p256_comb_idx n j t) p256_comb_tab))
                DIV 2 EXP (128 * (q MOD 2))) MOD 2 EXP 128
          else ((if q < 2
                 then FST(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)
                 else SND(EL (128 * t + p256_comb_idx n j t) p256_comb_tab))
                DIV 2 EXP (128 * (q MOD 2))) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `c = if q < 2 then FST(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)
        else SND(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)` THEN
  GEN_REWRITE_TAC LAND_CONV [P256_SCAN_VAL_INT128_BYTES] THEN
  SUBGOAL_THEN
   `!r. r < 16
        ==> val(word_subword
                 (p256_scan_v (p256_scan_tq (4 * t + q))
                   (word(p256_comb4_idxrec n t))
                   (if q < 2 then word 0 else word(p256_comb4_maskrec n t))
                   j) (8 * r,8):byte) =
            if 2 <= q /\ p256_comb_neg n j t
            then 255 - (c DIV 2 EXP (8 * (16 * (q MOD 2) + r))) MOD 256
            else (c DIV 2 EXP (8 * (16 * (q MOD 2) + r))) MOD 256`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[P256_SCAN_V_BYTE; ARITH_RULE `j < 8 ==> j < 16`;
                 P256_SCAN_IDXREC_BYTE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) P256_SCAN_TQ_PLANE_BYTE o
      lhand o rand o lhand o snd) THEN
    REWRITE_TAC[P256_SCAN_COMB_IDX_LT] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`t:num`; `16 * q + r`; `p256_comb_idx n j t`]
                 P256_COMB_TABLE_LAYOUT) THEN
    ASM_REWRITE_TAC[P256_SCAN_COMB_IDX_LT] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `2048 * (4 * t + q) + 128 * r + p256_comb_idx n j t =
      8192 * t + 128 * (16 * q + r) + p256_comb_idx n j t`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[P256_SCAN_BMOD] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q < 2` THEN
    ASM_SIMP_TAC[P256_SCAN_MASKREC_BYTE; WORD_SUBWORD_0;
                 ARITH_RULE `q < 2 ==> ~(2 <= q)`;
                 ARITH_RULE `~(q < 2) ==> 2 <= q`] THEN
    TRY COND_CASES_TAC THEN
    REWRITE_TAC[WORD_XOR_0; P256_SCAN_XOR_255; VAL_WORD_NOT; VAL_WORD;
                DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum(0..15) (\r. 2 EXP (8 * r) *
       (if 2 <= q /\ p256_comb_neg n j t
        then 255 - (c DIV 2 EXP (8 * (16 * (q MOD 2) + r))) MOD 256
        else (c DIV 2 EXP (8 * (16 * (q MOD 2) + r))) MOD 256))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    COND_CASES_TAC THEN
    REWRITE_TAC[P256_SCAN_DIGITS_128; P256_SCAN_DIGITS_128_NOT]]);;

(* a 32-byte read from two 16-byte reads *)

let P256_SCAN_READ_BYTES32_128 = prove
 (`!a s. read (memory :> bytes(a,8 * 4)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  MP_TAC(ISPECL [`a:int64`; `16`; `16`; `read memory s`]
    READ_BYTES_COMBINE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let P256_SCAN_CHUNKS_256 = prove
 (`!v. v < 2 EXP 256
       ==> (v DIV 2 EXP (128 * 0)) MOD 2 EXP 128 +
           2 EXP 128 * (v DIV 2 EXP (128 * 1)) MOD 2 EXP 128 = v`,
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  MP_TAC(SPECL [`v:num`; `2 EXP 128`] DIVISION) THEN
  SUBGOAL_THEN `v DIV 2 EXP 128 < 2 EXP 128` MP_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ] THEN UNDISCH_TAC `v < 2 EXP 256` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT] THEN ARITH_TAC);;

let P256_SCAN_ENT_BOUND = prove
 (`!n j t. t < 4
           ==> FST(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)
                 < 2 EXP 256 /\
               SND(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)
                 < 2 EXP 256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC P256_SCAN_TAB_BOUND THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `t:num`] P256_SCAN_COMB_IDX_LT) THEN
  ASM_ARITH_TAC);;

let P256_SCAN_ENTRY_X_VAL = prove
 (`!n j t. t < 4 /\ j < 8
     ==> val(p256_scan_v (p256_scan_tq (4 * t)) (word(p256_comb4_idxrec n t))
                         (word 0) j) +
         2 EXP 128 *
         val(p256_scan_v (p256_scan_tq (4 * t + 1))
           (word(p256_comb4_idxrec n t))
                         (word 0) j) =
         p256_comb_ent_x n j t`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [`n:num`; `t:num`; q; `j:num`]
                                   P256_SCAN_QUARTER_VAL)) [`0`; `1`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REWRITE_TAC[ADD_CLAUSES] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[p256_comb_ent_x] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC(CONV_RULE NUM_REDUCE_CONV P256_SCAN_CHUNKS_256) THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `t:num`] P256_SCAN_ENT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let P256_SCAN_ENTRY_V_VAL = prove
 (`!n j t. t < 4 /\ j < 8
     ==> val(p256_scan_v (p256_scan_tq (4 * t + 2))
       (word(p256_comb4_idxrec n t))
                         (word(p256_comb4_maskrec n t)) j) +
         2 EXP 128 *
         val(p256_scan_v (p256_scan_tq (4 * t + 3))
           (word(p256_comb4_idxrec n t))
                         (word(p256_comb4_maskrec n t)) j) =
         p256_comb_ent_v n j t`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun q -> MP_TAC(SPECL [`n:num`; `t:num`; q; `j:num`]
                                   P256_SCAN_QUARTER_VAL)) [`2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[p256_comb_ent_v; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `v = SND(EL (128 * t + p256_comb_idx n j t) p256_comb_tab)` THEN
  SUBGOAL_THEN `v < 2 EXP 256` MP_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[P256_SCAN_ENT_BOUND]; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP P256_SCAN_CHUNKS_256) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`v:num`; `340282366920938463463374607431768211456`]
    MOD_LT_EQ) THEN
  MP_TAC(SPECL [`v DIV 340282366920938463463374607431768211456`;
                `340282366920938463463374607431768211456`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P256_SCAN_READ_BYTES128_WORD = prove
 (`!a s. read (memory :> bytes128 a) s = word(read (memory :> bytes(a,16)) s)`,
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read]);;

let P256_SCAN_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p256_montjscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,32768)) s =
   num_of_bytelist p256_montjscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
              P256_SCAN_LENGTH_TABLE_DATA]);;

let P256_SCAN_TABLE_READ_TQ = prove
 (`!s t. read (memory :> bytes(t,32768)) s =
         num_of_bytelist p256_montjscalarmulbase_alt_table_data
         ==> !p m. p < 16 /\ m < 128
                   ==> read (memory :> bytes128
                              (word_add t (word (2048 * p + 16 * m)))) s =
                       p256_scan_tq p m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM P256_SCAN_BYTES_LOADED_DATA] THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`2048 * p + 16 * m`; `16`] o
                MATCH_MP BYTES_LOADED_SUB_LIST) THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES; LENGTH_SUB_LIST;
              P256_SCAN_LENGTH_TABLE_DATA] THEN
  SUBGOAL_THEN `MIN 16 (32768 - (2048 * p + 16 * m)) = 16` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[P256_SCAN_READ_BYTES128_WORD; p256_scan_tq]);;

(* ========================================================================= *)
(* The quarters of the table scan as generic ensures lemmas: one lemma per   *)
(* code position q = 0 .. 3 of the scan loop body (q < 2: x part, no mask;   *)
(* q >= 2: y part, XOR the mask), generic in the table chunks, the record    *)
(* and the pointers, used for each table by ARM_BIGSTEP_TAC; every           *)
(* instruction is stepped by P256_SCAN_STEP_TAC.                             *)
(*                                                                           *)
(* Ordinals k (1-based) of the instructions of a quarter (L = 11 for the     *)
(* x quarters, 12 for the y quarters):                                       *)
(*   1 ldp q28, q31, [x3]; 2 movi v27; 3..5 v29, v30, v27 = index - 32, 64,  *)
(*   96; plane r = 0..15 at 6 + L r .. 5 + L (r + 1) (4 ldp from [x1], #32,  *)
(*   4 tbl, 3 or 4 eor, the result in q_r); 16 L + 6 .. 16 L + 37 the zip    *)
(*   transposition (column j in q_j); 16 L + 38 .. 16 L + 45 str q_j,        *)
(*   [x2, #16 q + 256 j].                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Hidden abbreviations: p256_scan_hide p <=> p keeps equations away from    *)
(* the simulator's rewriting.                                                *)
(* ------------------------------------------------------------------------- *)

let p256_scan_hide =
  try new_definition `p256_scan_hide (p:bool) <=> p`
  with Failure _ ->
    find (fun th -> can (term_match [] `p256_scan_hide (p:bool) <=> p`)
                        (concl(SPEC_ALL th)))
         (definitions());;

let p256_scan_unhide th = EQ_MP (SPEC (rand(concl th)) p256_scan_hide) th;;

let p256_scan_is_read_eq tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),_) -> true
  | _ -> false;;

let p256_scan_read_comp tm = rand(rator(lhs tm));;

let p256_scan_is_hidden tm =
  match tm with Comb(Const("p256_scan_hide",_),_) -> true | _ -> false;;

let P256_SCAN_HIDE_ABBREV_TAC v : tactic =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && rhs c = v && not(p256_scan_is_read_eq c)
    then EQ_MP (SYM (SPEC c p256_scan_hide)) th else th);;

let p256_scan_find_read c asl =
  snd(find (fun (_,th) -> let tm = concl th in
              p256_scan_is_read_eq tm && p256_scan_read_comp tm = c) asl);;

(* abbreviate the value of component c as the variable name, hidden *)

let P256_SCAN_ABBREV_HIDE_TAC c name : tactic = fun (asl,w as gl) ->
  let e = rhs(concl(p256_scan_find_read c asl)) in
  let v = mk_var(name,type_of e) in
  (ABBREV_TAC (mk_eq(v,e)) THEN P256_SCAN_HIDE_ABBREV_TAC v) gl;;

(* the hidden equation e = v for the variable v, as a theorem whose only
   hypothesis is the hidden assumption itself *)

let p256_scan_hidden_eq asl v =
  let th = snd(find (fun (_,th) -> let tm = concl th in
                       p256_scan_is_hidden tm && rhs(rand tm) = v) asl) in
  p256_scan_unhide(ASSUME(concl th));;

let P256_SCAN_FILTER_ASM_TAC p : tactic = fun (asl,w) ->
  ALL_TAC (filter (fun (_,th) -> p (concl th)) asl,w);;

(* compaction of the accumulated MAYCHANGE to the goal's frame *)

let P256_SCAN_COMPACT_MAYCHANGE_TAC : tactic = fun (asl,w as gl) ->
  let mth = snd(find (maychange_term o concl o snd) asl) in
  let s0 = rand(rator(concl mth)) and sn = rand(concl mth) in
  let post = rand(rator w) in
  let _, bod = dest_abs post in
  let fr = find maychange_term (conjuncts bod) in
  let newg = mk_comb(mk_comb(rator(rator fr), s0), sn) in
  (SUBGOAL_THEN newg ASSUME_TAC THENL
    [MONOTONE_MAYCHANGE_TAC;
     FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl mth))]) gl;;

(* ------------------------------------------------------------------------- *)
(* Normalization of the Q register facts (byte subword forms).               *)
(* ------------------------------------------------------------------------- *)

let p256_scan_is_qreg c =
  match c with
    Const(n,_) -> String.length n >= 2 && n.[0] = 'Q' &&
                  (try ignore(int_of_string(String.sub n 1
                                                      (String.length n - 1)));
                       true with Failure _ -> false)
  | _ -> false;;

let P256_SCAN_NORM_Q_TAC : tactic =
  RULE_ASSUM_TAC(fun th -> let tm = concl th in
    if p256_scan_is_read_eq tm && p256_scan_is_qreg (p256_scan_read_comp tm) &&
       not (is_var (rhs tm))
    then CONV_RULE (RAND_CONV P256_SCAN_SUBWORD_CONV) th else th);;

(* ------------------------------------------------------------------------- *)
(* The index vectors: after ordinal 5, Q29, Q30, Q27 = idx - 32, - 64, - 96  *)
(* lanewise; abbreviate them (hidden) and keep their lane facts.             *)
(* ------------------------------------------------------------------------- *)

let p256_scan_lanes = ref ([]:thm list);;

let p256_scan_ix_lane_facts asl ixname =
  let ix = mk_var(ixname,`:int128`) in
  let eth = SYM(p256_scan_hidden_eq asl ix) in
  map (fun j ->
    let th = AP_THM (AP_TERM `word_subword:int128->num#num->byte` eth)
                    (mk_pair(mk_small_numeral(8*j),`8`)) in
    CONV_RULE (RAND_CONV P256_SCAN_SUBWORD_CONV) th) (0--15);;

let P256_SCAN_IX_TAC : tactic =
  P256_SCAN_NORM_Q_TAC THEN
  P256_SCAN_ABBREV_HIDE_TAC `Q29` "ix1" THEN
  P256_SCAN_ABBREV_HIDE_TAC `Q30` "ix2" THEN
  P256_SCAN_ABBREV_HIDE_TAC `Q27` "ix3" THEN
  (fun (asl,w as gl) ->
     p256_scan_lanes :=
       flat (map (p256_scan_ix_lane_facts asl) ["ix1";"ix2";"ix3"]);
     ALL_TAC gl);;

(* ------------------------------------------------------------------------- *)
(* The plane results: Q_r = word_xor (p256_scan_tblsel (plane) idx) mask,    *)
(* from a lemma proved once per shape by BITBLAST (cached), instantiated by  *)
(* the 8 table atoms of the plane.                                           *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_RHS_EXPAND_CONV =
  REWRITE_CONV[p256_scan_tblsel; p256_scan_plane] THENC
  NUM_REDUCE_CONV THENC
  REWRITE_CONV[usimd16; usimd8; usimd4; usimd2] THENC
  DEPTH_CONV BETA_CONV THENC DEPTH_CONV DIMINDEX_CONV THENC
    NUM_REDUCE_CONV THENC
  P256_SCAN_SUBWORD_CONV THENC
  REWRITE_CONV[P256_SCAN_TBL4_BYTE];;

let p256_scan_qvars =
  map (fun k -> mk_var("p256_scan_q" ^ string_of_int k,`:int128`)) (0--7);;

let p256_scan_join8 qs =
  match qs with
    [q0;q1;q2;q3;q4;q5;q6;q7] ->
      let jn ty1 ty2 a b =
        mk_comb(mk_comb(mk_const("word_join",
                                 [ty1,`:M`; ty1,`:N`; ty2,`:P`]),a),b) in
      let j256 = jn `:128` `:256` and j512 = jn `:256` `:512`
      and j1024 = jn `:512` `:1024` in
      j1024 (j512 (j256 q7 q6) (j256 q5 q4)) (j512 (j256 q3 q2) (j256 q1 q0))
  | _ -> failwith "p256_scan_join8";;

let p256_scan_plane_cache = ref ([]:(term * thm) list);;

(* |- egen = word_xor (p256_scan_tblsel (join8 q0..q7) idxw) maskw *)

let p256_scan_plane_lemma egen idxw maskw =
  try snd(find (fun (pat,_) -> aconv pat egen) !p256_scan_plane_cache) with
  Failure _ ->
    let rtm = mk_comb(mk_comb(`word_xor:int128->int128->int128`,
                mk_comb(mk_comb(`p256_scan_tblsel`,
                                p256_scan_join8 p256_scan_qvars),
                        idxw)),maskw) in
    let rth = P256_SCAN_RHS_EXPAND_CONV rtm in
    let bth = BITBLAST_RULE (mk_eq(egen,rhs(concl rth))) in
    let th = TRANS bth (SYM rth) in
    (p256_scan_plane_cache := (egen,th) :: !p256_scan_plane_cache; th);;

let p256_scan_tq_atoms tqv r =
  map (fun k -> mk_comb(tqv, mk_small_numeral(8*r+k))) (0--7);;

let P256_SCAN_PLANE_TAC tqv idxw maskw r : tactic = fun (asl,w as gl) ->
  let c = mk_const("Q"^string_of_int r,[]) in
  let fth = p256_scan_find_read c asl in
  let e = rhs(concl fth) in
  let cth = (P256_SCAN_SUBWORD_CONV THENC REWRITE_CONV (!p256_scan_lanes)) e in
  let atoms = p256_scan_tq_atoms tqv r in
  let egen = subst (zip p256_scan_qvars atoms) (rhs(concl cth)) in
  let gth = p256_scan_plane_lemma egen idxw maskw in
  let ith = INST (zip atoms p256_scan_qvars) gth in
  let target = mk_comb(mk_comb(`word_xor:int128->int128->int128`,
                 mk_comb(mk_comb(`p256_scan_tblsel`,
                   mk_comb(mk_comb(`p256_scan_plane`,tqv),mk_small_numeral r)),
                   idxw)),maskw) in
  let tth = (REWRITE_CONV[p256_scan_plane] THENC NUM_REDUCE_CONV) target in
  let nth = TRANS fth (TRANS cth (TRANS ith (SYM tth))) in
  (P256_SCAN_FILTER_ASM_TAC (fun tm -> not(tm = concl fth)) THEN
   ASSUME_TAC nth THEN
   P256_SCAN_ABBREV_HIDE_TAC c ("pl"^string_of_int r)) gl;;

(* ------------------------------------------------------------------------- *)
(* Table facts: introduce the 128 chunk facts of the quarter from the        *)
(* generic precondition; drop those of plane r after its loads.              *)
(* ------------------------------------------------------------------------- *)

let p256_scan_spec_tq_facts th =
  map (fun m ->
    let th1 = SPEC (mk_small_numeral m) th in
    let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
    let th3 = CONV_RULE (ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
    if m = 0 then REWRITE_RULE[WORD_ADD_0] th3 else th3) (0--127);;

let P256_SCAN_TQ_INTRO_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c &&
       (let _,b = dest_forall c in is_imp b && p256_scan_is_read_eq(rand b))
    then MAP_EVERY ASSUME_TAC (p256_scan_spec_tq_facts th)
    else failwith "P256_SCAN_TQ_INTRO_TAC");;

let P256_SCAN_TQ_DROP_TAC tqv r : tactic =
  let atoms = p256_scan_tq_atoms tqv r in
  P256_SCAN_FILTER_ASM_TAC
    (fun tm -> not(p256_scan_is_read_eq tm && mem (rhs tm) atoms));;

(* ------------------------------------------------------------------------- *)
(* The hook after ordinal k of a quarter with plane length pl (11 or 12).    *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_HOOK_TAC tqv idxw maskw pl k : tactic =
  if k = 5 then P256_SCAN_IX_TAC
  else if k >= 5 + pl && k <= 5 + 16 * pl && (k - 5) mod pl = 0 then
    let r = (k - 5) / pl - 1 in
    P256_SCAN_TQ_DROP_TAC tqv r THEN P256_SCAN_PLANE_TAC tqv idxw maskw r
  else if k > 5 + 16 * pl && k <= 37 + 16 * pl then P256_SCAN_NORM_Q_TAC
  else ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The output facts: p256_scan_v tq idxw maskw j as the join tree of the     *)
(* bytes word_subword pl_r (8 j,8) (from the hidden plane equations).        *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_V_CONV asl =
  let pls = map (fun r -> mk_var("pl"^string_of_int r,`:int128`)) (0--15) in
  let eqs = map (p256_scan_hidden_eq asl) pls in
  REWRITE_CONV[p256_scan_v; p256_scan_bytes16] THENC
  DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
  PURE_REWRITE_CONV eqs;;

(* prove  read M s = p256_scan_v tq idxw maskw j  from the store fact *)

let P256_SCAN_OUTPUT_TAC : tactic = fun (asl,w as gl) ->
  let l, r = dest_eq w in
  let sth = p256_scan_find_read (rand(rator l)) asl in
  let th1 = P256_SCAN_V_CONV asl r in
  let a = rhs(concl sth) and b = rhs(concl th1) in
  let eth =
    if a = b then REFL a else
    let a' = P256_SCAN_SUBWORD_CONV a and b' = P256_SCAN_SUBWORD_CONV b in
    if rhs(concl a') = rhs(concl b') then TRANS a' (SYM b')
    else BITBLAST_RULE (mk_eq(a,b)) in
  ACCEPT_TAC (TRANS sth (TRANS eth (SYM th1))) gl;;

(* ------------------------------------------------------------------------- *)
(* The quarter lemma statement: q = 0 .. 3, mc_tm the code (free variables   *)
(* pc and tables), codelen a numeral term.                                   *)
(* ------------------------------------------------------------------------- *)

let p256_scan_qregs_tm =
  `[Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15;
    Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24; Q25; Q26; Q27; Q28; Q29;
    Q30; Q31]`;;

let p256_scan_cell q j =
  let k = 16 * q + 256 * j in
  if k = 0 then `en:int64` else
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`en:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral k));;

let p256_scan_out_cells_tm q =
  mk_list(map (fun j -> mk_comb(`(:>) memory:(int64->byte,int128)component->
                                     (armstate,int128)component`,
                                mk_comb(`bytes128`,p256_scan_cell q j))) (0--7),
          `:(armstate,int128)component`);;

(* the pc offset of quarter q and its length in instructions *)

let p256_scan_quarter_len q = if q < 2 then 221 else 237;;

let p256_scan_quarter_ofs q =
  0x288 + 4 * itlist (+) (map p256_scan_quarter_len (0--(q-1))) 0;;

let p256_scan_quarter_goal mc_tm codelen q =
  let tm = `nonoverlapping (word pc,CODELEN) (en,1856)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) MC /\
               read PC s = word (pc + OFF) /\
               read X1 s = tb /\ read X2 s = en /\ read X3 s = rc /\
               read (memory :> bytes128 rc) s = idxw /\
               read (memory :> bytes128 (word_add rc (word 16))) s = maskw /\
               (!m. m < 128
                    ==> read (memory :> bytes128 (word_add tb (word (16 * m))))
                          s = tq m))
          (\s. read PC s = word (pc + OFFEND) /\
               read X1 s = word_add tb (word 2048) /\
               (!j. j < 8
                    ==> read (memory :> bytes128
                               (word_add en (word (QOFF + 256 * j)))) s =
                        p256_scan_v tq idxw MASK j))
          (MAYCHANGE [PC; X1] ,,
           MAYCHANGE (QREGS:((armstate,int128)component)list) ,,
           MAYCHANGE (OUTCELLS:((armstate,int128)component)list) ,,
           MAYCHANGE [events])` in
  let off = p256_scan_quarter_ofs q in
  let mask = if q < 2 then `word 0:int128` else `maskw:int128` in
  let tm = vsubst [codelen,`CODELEN:num`; mc_tm,`MC:byte list`;
                   mk_small_numeral off,`OFF:num`;
                   mk_small_numeral
                     (off + 4 * p256_scan_quarter_len q),`OFFEND:num`;
                   mk_small_numeral (16 * q),`QOFF:num`;
                   mask,`MASK:int128`;
                   p256_scan_qregs_tm,
                   `QREGS:((armstate,int128)component)list`;
                   p256_scan_out_cells_tm q,
                   `OUTCELLS:((armstate,int128)component)list`] tm in
  list_mk_forall([`pc:num`; `tables:num`; `tb:int64`; `en:int64`; `rc:int64`;
                  `idxw:int128`; `maskw:int128`; `tq:num->int128`], tm);;

(* run ordinals a..b with the hooks *)

let P256_SCAN_STEPS_TAC execth tqv idxw maskw pl a b : tactic =
  let rec go k =
    if k > b then ALL_TAC else
    P256_SCAN_STEP_TAC execth k THEN
    P256_SCAN_HOOK_TAC tqv idxw maskw pl k THEN
    go (k + 1) in
  go a;;

let P256_SCAN_QUARTER_TAC execth q : tactic =
  let tqv = `tq:num->int128` and idxw = `idxw:int128` in
  let maskw = if q < 2 then `word 0:int128` else `maskw:int128` in
  let pl = if q < 2 then 11 else 12 in
  REPEAT GEN_TAC THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  P256_SCAN_COMPACT_MAYCHANGE_TAC THEN
  P256_SCAN_TQ_INTRO_TAC THEN
  P256_SCAN_STEPS_TAC execth tqv idxw maskw pl 1 (p256_scan_quarter_len q) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  CONV_TAC(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV THENC
           REWRITE_CONV[WORD_ADD_0]) THEN
  REPEAT CONJ_TAC THEN P256_SCAN_OUTPUT_TAC;;

let p256_scan_prove_quarter execth mc_tm codelen q =
  p256_scan_lanes := [];
  prove(p256_scan_quarter_goal mc_tm codelen q,
    P256_SCAN_QUARTER_TAC execth q);;

(* ========================================================================= *)
(* Tactics for the ENTRY2 segment (pc+0x278 .. pc+0x111c): the table         *)
(* pointer, the scan loop unrolled (4 tables of 4 quarters, each quarter one *)
(* big step by its lemma), the constant H2 and x26; then the entries from    *)
(* the 16-byte cells by P256_SCAN_ENTRY_X_VAL / P256_SCAN_ENTRY_V_VAL.       *)
(* ========================================================================= *)

let P256_SCAN_ADDR_NORM_CONV = TOP_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV;;

(* the value of register r in state s *)

let p256_scan_regval asl s r =
  rhs(concl(snd(find (fun (_,th) -> let c = concl th in
     is_eq c && (match lhs c with
                   Comb(Comb(Const("read",_),r'),s') -> r' = r && s' = s
                 | _ -> false)) asl)));;

let p256_scan_has_const name t =
  can (find_term (fun u -> match u with
         Const(n,_) -> n = name | _ -> false)) t;;

let p256_scan_is_tq_forall t =
  is_forall t && p256_scan_has_const "p256_scan_tq" t &&
  not (p256_scan_has_const "p256_scan_v" t);;

(* the 128 chunks of quarter p of the table at the current state, from the   *)
(* fact read (memory :> bytes(word tables,32768)) s = ...                    *)

let P256_SCAN_TQ_FACT_TAC p : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let tth = snd(find (fun (_,th) -> let c = concl th in
     is_eq c && (match lhs c with
        Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
             Comb(Const("bytes",_),pr))),s') -> s' = s && rand pr = `32768`
      | _ -> false)) asl) in
  let th1 = SPEC (mk_small_numeral p) (MATCH_MP P256_SCAN_TABLE_READ_TQ tth) in
  let th2 = CONV_RULE NUM_REDUCE_CONV th1 in
  let th3 = REWRITE_RULE[ADD_CLAUSES] th2 in
  ASSUME_TAC th3 gl;;

(* expand the forall j. j < 8 ==> cell facts of the last quarter *)

let P256_SCAN_CELLS_EXPAND_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && p256_scan_has_const "p256_scan_v" c
    then MAP_EVERY (fun j ->
           let th1 = SPEC (mk_small_numeral j) th in
           let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
           ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV th2)) (0--7)
    else failwith "P256_SCAN_CELLS_EXPAND_TAC");;

(* one quarter: table t (0..3), quarter q (0..3), new state name sname *)

let P256_SCAN_QSTEP_TAC execth qths t q sname : tactic = fun (asl,w as gl) ->
  let s = rand w in
  let tb = p256_scan_regval asl s `X1`
  and en = p256_scan_regval asl s `X2`
  and rc = p256_scan_regval asl s `X3` in
  let p = 4 * t + q in
  let tn = mk_small_numeral t in
  let idxw = mk_comb(`word:num->int128`,
                     list_mk_comb(`p256_comb4_idxrec`, [`n:num`; tn]))
  and maskw = mk_comb(`word:num->int128`,
                      list_mk_comb(`p256_comb4_maskrec`, [`n:num`; tn]))
  and tq = mk_comb(`p256_scan_tq`, mk_small_numeral p) in
  let th = SPECL [`pc:num`; `tables:num`; tb; en; rc; idxw; maskw; tq]
                 (el q qths) in
  let th' = CONV_RULE P256_SCAN_ADDR_NORM_CONV th in
  (P256_SCAN_TQ_FACT_TAC p THEN
   MP_TAC th' THEN ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
   ARM_BIGSTEP_TAC execth sname THEN
   P256_SCAN_FILTER_ASM_TAC (fun tm -> not(p256_scan_is_tq_forall tm)) THEN
   P256_SCAN_CELLS_EXPAND_TAC) gl;;

(* the whole scan: 4 tables, the pointer updates and the loop branch *)

let P256_SCAN_LOOP_TAC execth qths : tactic =
  let rec go t =
    if t > 3 then ALL_TAC else
    let base = 4 + 8 * t in
    MAP_EVERY (fun q ->
      P256_SCAN_QSTEP_TAC execth qths t q ("s" ^ string_of_int (base + 1 + q)))
     (0--3) THEN
    P256_SCAN_COMPACT_MAYCHANGE_TAC THEN
    ARM_STEPS_TAC execth ((base + 5)--(base + 8)) THEN
    go (t + 1) in
  go 0;;

(* the records of the four tables from the precondition *)

let P256_SCAN_RECORDS_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then
      MAP_EVERY (fun t ->
        let th1 = SPEC (mk_small_numeral t) th in
        let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
        STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV th2)) (0--3)
    else failwith "P256_SCAN_RECORDS_TAC");;

(* the constant H2 at sp + 160 from the two stores *)

let P256_SCAN_H2_TAC : tactic =
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64; p256_comb_h2] THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* one entry: the goal  val cell0 + 2 EXP 128 * val cell1 = p256_comb_ent_x  *)
(* n j t (or p256_comb_ent_v n j t) with explicit numerals j, t              *)

let P256_SCAN_ENT_TAC : tactic = fun (asl,w) ->
  let r = rand w in
  let f, args = strip_comb r in
  let th = if fst(dest_const f) = "p256_comb_ent_x"
           then P256_SCAN_ENTRY_X_VAL else P256_SCAN_ENTRY_V_VAL in
  let th1 = SPECL args th in
  let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
  let th3 = CONV_RULE NUM_REDUCE_CONV th2 in
  (CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[th3]) (asl,w);;

(* the 32 entries of the postcondition from the 128 cell facts *)

let P256_SCAN_ENTRIES_TAC : tactic =
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[P256_SCAN_READ_BYTES32_128] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC P256_SCAN_ADDR_NORM_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  P256_SCAN_ENT_TAC;;

(* the whole segment, qths the four quarter lemmas *)

let P256_COMB4_ENTRY2_TAC execth qths : tactic =
  REWRITE_TAC[ALL; P256_SCAN_BYTES_LOADED_DATA; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  P256_SCAN_RECORDS_TAC THEN
  ARM_STEPS_TAC execth (1--4) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  P256_SCAN_LOOP_TAC execth qths THEN
  ARM_STEPS_TAC execth (37--49) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    P256_SCAN_H2_TAC;
    P256_SCAN_ENTRIES_TAC];;

(* ========================================================================= *)
(* The ENTRY2 segment pc+0x278 .. pc+0x111c of p256_montjscalarmulbase_alt   *)
(* (p256_comb4_entry2_tm): the table scan, which leaves at sp + 1024 the     *)
(* looked-up entries p256_comb_ent_x n j t, p256_comb_ent_v n j t of the 8   *)
(* columns j and 4 tables t, then the constant H2 = p256_comb_h2 at sp + 160 *)
(* and x26 = sp + 2816.                                                      *)
(*                                                                           *)
(* Also proved here: P256_COMB_TABLE_LAYOUT, the layout of the               *)
(* table data in terms of p256_comb_tab, and the four quarter lemmas         *)
(* P256_SCAN_QUARTER_0 .. P256_SCAN_QUARTER_3 of the scan loop body.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quarters q = 0 .. 3 of the scan loop body (pc+0x288, pc+0x5fc,        *)
(* pc+0x970, pc+0xd24), generic in the table chunks, the record and the      *)
(* pointers (statement: p256_scan_quarter_goal).                             *)
(* ------------------------------------------------------------------------- *)

let P256_SCAN_QUARTER_0 =
  p256_scan_prove_quarter P256_MONTJSCALARMULBASE_ALT_EXEC
    `p256_montjscalarmulbase_alt_mc pc tables` `0x8964` 0;;

let P256_SCAN_QUARTER_1 =
  p256_scan_prove_quarter P256_MONTJSCALARMULBASE_ALT_EXEC
    `p256_montjscalarmulbase_alt_mc pc tables` `0x8964` 1;;

let P256_SCAN_QUARTER_2 =
  p256_scan_prove_quarter P256_MONTJSCALARMULBASE_ALT_EXEC
    `p256_montjscalarmulbase_alt_mc pc tables` `0x8964` 2;;

let P256_SCAN_QUARTER_3 =
  p256_scan_prove_quarter P256_MONTJSCALARMULBASE_ALT_EXEC
    `p256_montjscalarmulbase_alt_mc pc tables` `0x8964` 3;;

(* ------------------------------------------------------------------------- *)
(* The segment.                                                              *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_ENTRY2 = prove
 (p256_comb4_entry2_tm,
  P256_COMB4_ENTRY2_TAC P256_MONTJSCALARMULBASE_ALT_EXEC
   [P256_SCAN_QUARTER_0; P256_SCAN_QUARTER_1;
    P256_SCAN_QUARTER_2; P256_SCAN_QUARTER_3]);;

(* ========================================================================= *)
(* The field-computation regions of p256_montjscalarmulbase_alt:             *)
(*                                                                           *)
(*   P256_COMB4_BEGIN column 7 pc+0x111c .. pc+0x2c00 (27 macros)            *)
(*   P256_COMB4_COLUMN the loop body pc+0x2c04 .. pc+0x7a8c (72 macros)      *)
(*   P256_COMB4_LAST final addition pc+0x7a90 .. pc+0x88bc (14 macros)       *)
(*                                                                           *)
(* with conclusions p256_comb4_begin_tm, _column_tm, _last_tm. Each region   *)
(* is a straight sequence of macro instances (p256_comb4_<region>_ops),      *)
(* simulated with the templates p256_comb4_<kind>_tmpl and the core tactics  *)
(* P256_COMB4_<KIND>_CORE_TAC; the column computation (p256_comb_begin,      *)
(* _column or _last) is then matched against the facts of the instances.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Column 7: the entries at X26 = tp -> the state at sp+0 .. sp+128.         *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_BEGIN = time prove
 (p256_comb4_begin_tm,
  P256_COMB4_REGION_TAC ALL_TAC
   p256_comb4_begin_lvs p256_comb4_begin_ops ALL_TAC []
   p256_comb4_begin_outs p256_comb_begin
   [`&i_x0:int`; `&i_v0:int`; `&i_x1:int`; `&i_v1:int`;
    `&i_x2:int`; `&i_v2:int`; `&i_x3:int`; `&i_v3:int`]);;

(* ------------------------------------------------------------------------- *)
(* The loop body: sub x26, x26, #256, the column (state and entries at       *)
(* X26 = tp -> state), subs x27, x27, #1.                                    *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_COLUMN = time prove
 (p256_comb4_column_tm,
  P256_COMB4_REGION_TAC
   (ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC' [1])
   p256_comb4_column_lvs p256_comb4_column_ops
   (ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC'
      [length p256_comb4_column_ops + 2])
   [VAL_EQ_0; WORD_SUB_EQ_0]
   p256_comb4_column_outs p256_comb_column
   [`&i_xU:int`; `&i_yU:int`; `&i_xV:int`; `&i_yV:int`; `&i_W:int`;
    `&i_x0:int`; `&i_v0:int`; `&i_x1:int`; `&i_v1:int`;
    `&i_x2:int`; `&i_v2:int`; `&i_x3:int`; `&i_v3:int`]);;

(* ------------------------------------------------------------------------- *)
(* The final addition: ldr x29, [sp, #3208] (the result pointer), then the   *)
(* state -> (XX,YY,ZZ) at sp+320, sp+224, sp+192.                            *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_LAST = time prove
 (p256_comb4_last_tm,
  P256_COMB4_REGION_TAC
   (ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC' [1])
   p256_comb4_last_lvs p256_comb4_last_ops ALL_TAC []
   p256_comb4_last_outs p256_comb_last
   [`&i_xU:int`; `&i_yU:int`; `&i_xV:int`; `&i_yV:int`; `&i_W:int`]);;

(* The conclusions are exactly the interface terms *)

let () =
  List.iter (fun (name,th,tm) ->
      if concl th <> tm || hyp th <> [] then
        failwith
          ("P256_COMB4_REGIONS: " ^ name ^ " differs from its interface"))
    ["P256_COMB4_BEGIN",P256_COMB4_BEGIN,p256_comb4_begin_tm;
     "P256_COMB4_COLUMN",P256_COMB4_COLUMN,p256_comb4_column_tm;
     "P256_COMB4_LAST",P256_COMB4_LAST,p256_comb4_last_tm];;

(* ------------------------------------------------------------------------- *)
(* The final segment pc+0x88bc .. pc+0x8934: X (at sp+320) and Z (at sp+192) *)
(* copied to res and res+64, and Y (at sp+224) to res+32, negated mod p_256  *)
(* if the flip word at sp+3200 is nonzero and Y is nonzero, with the same    *)
(* code and proof as bignum_optneg_p256.                                     *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_FINAL = time prove
 (p256_comb4_final_tm,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
    `x:num`; `y:num`; `z:num`; `fl:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_"
   `read (memory :> bytes (word_add stackpointer (word 320),8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "z_"
   `read (memory :> bytes (word_add stackpointer (word 192),8 * 4)) s0` THEN
  BIGNUM_DIGITIZE_TAC "y_"
   `read (memory :> bytes (word_add stackpointer (word 224),8 * 4)) s0` THEN
  ARM_ACCSTEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC [20;21;22;23] (1--24) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `fl:int64 = word 0 \/ y = 0` o
    MATCH_MP (MESON[] `read ZF s = z ==> !a. z = a ==> read ZF s = a`)) THEN
  ANTS_TAC THENL
   [ASM_CASES_TAC `fl:int64 = word 0` THEN
    ASM_REWRITE_TAC[COND_ID; WORD_SUB_0; VAL_WORD_0] THEN
    REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0] THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[ADD_EQ_0; MULT_EQ_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CONJ_ACI; VAL_EQ_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC (25--30) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[];
    CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s30" THEN
  ASM_CASES_TAC `fl:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `y < p_256` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  EXPAND_TAC "y" THEN REWRITE_TAC[p_256; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

(* ========================================================================= *)
(* The top-level composition                                                 *)
(*                                                                           *)
(*   P256_COMB4_ENTRY_COMPOSITION:                                           *)
(*     p256_comb4_entry1_tm ==> p256_comb4_entry2_tm ==> p256_comb4_entry_tm *)
(*   P256_COMB4_COMPOSITION:                                                 *)
(*     p256_comb4_entry_tm ==> p256_comb4_begin_tm ==>                       *)
(*     p256_comb4_column_tm ==> p256_comb4_last_tm ==> p256_comb4_correct_tm *)
(*                                                                           *)
(* i.e. the segment contracts imply the top-level correctness statement.     *)
(* Besides the contracts they use only P256_COMB4_FINAL (the final segment), *)
(* the mathematics of the comb (P256_COMB_ENT_BOUNDS, P256_COMB_RESULT_LAST) *)
(* and the lemmas below; no segment proof.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Reading a sub-range of a bytes read; the 32 entries as one 2048-byte      *)
(* state fact (the ghost "ents").                                            *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_READ_SLICE = prove
 (`!a:int64 N m k s E.
     read (memory :> bytes(a,N)) s = E /\ m + k <= N
     ==> read (memory :> bytes(word_add a (word m),k)) s =
         (E DIV 2 EXP (8 * m)) MOD 2 EXP (8 * k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (N - m) k = k` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; REFL_TAC]);;

let p256_comb4_ents_ok_str =
  "!j t. j < 8 /\\ t < 4
         ==> ents DIV 2 EXP (8 * (256 * j + 64 * t)) MOD 2 EXP 256 =
             p256_comb_ent_x n j t /\\
             ents DIV 2 EXP (8 * (256 * j + 64 * t + 32)) MOD 2 EXP 256 =
             p256_comb_ent_v n j t";;

let P256_COMB4_ENTS = prove
 (parse_term ("!s stackpointer n ents.
     read (memory :> bytes(word_add stackpointer (word 1024),2048)) s = ents /\\
     (!j t. j < 8 /\\ t < 4
            ==> read (memory :> bytes(word_add stackpointer
                       (word(1024 + 256 * j + 64 * t)),8 * 4)) s =
                p256_comb_ent_x n j t /\\
                read (memory :> bytes(word_add stackpointer
                       (word(1056 + 256 * j + 64 * t)),8 * 4)) s =
                p256_comb_ent_v n j t)
     ==> (" ^ p256_comb4_ents_ok_str ^ ")"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `t:num`]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`word_add stackpointer (word 1024):int64`; `2048`;
                `256 * j + 64 * t`; `8 * 4`; `s:armstate`; `ents:num`]
               P256_COMB4_READ_SLICE) THEN
  MP_TAC(SPECL [`word_add stackpointer (word 1024):int64`; `2048`;
                `256 * j + 64 * t + 32`; `8 * 4`; `s:armstate`; `ents:num`]
               P256_COMB4_READ_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(256 * j + 64 * t + 32) + 8 * 4 <= 2048 /\
                (256 * j + 64 * t) + 8 * 4 <= 2048`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `8 * (8 * 4) = 256`;
              ARITH_RULE `1024 + 256 * j + 64 * t + 32 =
                1056 + 256 * j + 64 * t`;
              ARITH_RULE `1024 + (256 * j + 64 * t + 32) =
                1056 + 256 * j + 64 * t`;
              ARITH_RULE `1024 + (256 * j + 64 * t) =
                1024 + 256 * j + 64 * t`] THEN
  MESON_TAC[]);;

let P256_COMB4_SLICE32 = prove
 (`!s stackpointer ents m E.
     read (memory :> bytes(word_add stackpointer (word 1024),2048)) s = ents /\
     ents DIV 2 EXP (8 * m) MOD 2 EXP 256 = E /\ m + 32 <= 2048
     ==> read (memory :> bytes(word_add stackpointer (word (1024 + m)),8 * 4))
              s = E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`word_add stackpointer (word 1024):int64`; `2048`; `m:num`;
                `8 * 4`; `s:armstate`; `ents:num`] P256_COMB4_READ_SLICE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * (8 * 4) = 256`] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]);;

(* the 8 entries of column j at sp + 1024 + 256 j, in the contracts' address
   forms (tp = word_add stackpointer (word (1024 + 256 * j))) *)
let p256_comb4_column_parts =
  [("x",0,0); ("v",0,32); ("x",1,64); ("v",1,96);
   ("x",2,128); ("v",2,160); ("x",3,192); ("v",3,224)];;

let p256_comb4_column_addr off =
  if off = 0 then "word_add stackpointer (word (1024 + 256 * j))"
  else Printf.sprintf
    "word_add (word_add stackpointer (word (1024 + 256 * j))) (word %d)" off;;

let P256_COMB4_COLUMN_ENTRIES = prove
 (parse_term ("!s stackpointer n ents j.
     read (memory :> bytes(word_add stackpointer (word 1024),2048)) s = ents /\\
     (" ^ p256_comb4_ents_ok_str ^ ") /\\
     j < 8
     ==> " ^ String.concat " /\\\n         "
       (map (fun (x, t, off) ->
          Printf.sprintf
           "read (memory :> bytes(%s,8 * 4)) s = p256_comb_ent_%s n j %d"
           (p256_comb4_column_addr off) x t)
        p256_comb4_column_parts)),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   (map (fun (x, t, off) ->
      let m = if x = "x" then Printf.sprintf "256 * j + 64 * %d" t
              else Printf.sprintf "256 * j + 64 * %d + 32" t in
      let eq = parse_term (Printf.sprintf
        "%s = word_add stackpointer (word (1024 + (%s))):int64"
        (p256_comb4_column_addr off) m) in
      SUBGOAL_THEN eq SUBST1_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC P256_COMB4_SLICE32 THEN EXISTS_TAC `ents:num` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`j:num`; mk_small_numeral t] o
          check (is_forall o concl)) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        ASM_ARITH_TAC])
    p256_comb4_column_parts));;

(* ------------------------------------------------------------------------- *)
(* Loop arithmetic: X26, X27 and ZF, the entry pointer's nonoverlapping, the *)
(* flip word.                                                                *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_X26 = prove
 (`!stackpointer:int64 i.
     i < 7
     ==> word_add (word_add stackpointer (word (1024 + 256 * (6 - i))))
                  (word 256) =
         word_add stackpointer (word (1024 + 256 * (7 - i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P256_COMB4_X27 = prove
 (`!i. i < 7
       ==> word_sub (word (7 - i)) (word 1):int64 = word (7 - (i + 1)) /\
           (word (7 - i):int64 = word 1 <=> i + 1 = 7)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_COMB4_TP_NONOVERLAP = prove
 (`!stackpointer:int64 i.
     i < 7
     ==> nonoverlapping
          (word_add stackpointer (word (1024 + 256 * (6 - i))),256)
          (stackpointer,640)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC);;

let P256_COMB4_FLIP_WORD = prove
 (`!b. ~(word(bitval b):int64 = word 0) <=> b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* p256_comb_st one column on, with the state as a num tuple *)
let P256_COMB4_ST_SUC = prove
 (`!n i xU yU xV yV W.
     p256_comb_st n i = (&xU,&yU,&xV,&yV,&W)
     ==> p256_comb_st n (i + 1) =
         p256_comb_column (&xU) (&yU) (&xV) (&yV) (&W)
          (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
          (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
          (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
          (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; p256_comb_st] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P256_COMB4_ST_0 = prove
 (`!n. p256_comb_st n 0 =
       p256_comb_begin
        (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
        (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
        (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
        (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3))`,
  REWRITE_TAC[p256_comb_st]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant (k = 7, pc1 = pc + 0x2c04, pc2 = pc + 0x7a8c).         *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_addr off =
  if off = 0 then "stackpointer"
  else Printf.sprintf "word_add stackpointer (word %d)" off;;

let p256_comb4_mem32 off v =
  Printf.sprintf "read (memory :> bytes(%s,8 * 4)) s = %s"
    (p256_comb4_addr off) v;;

let p256_comb4_state_slots =
  [("xU",0); ("yU",32); ("xV",64); ("yV",96); ("W",128)];;

let p256_comb4_cvars = map (fun (x,_) -> "c_" ^ x) p256_comb4_state_slots;;

let p256_comb4_inv_tm = parse_term (
  "\\i s.
   (read SP s = stackpointer /\\
    read X26 s = word_add stackpointer (word (1024 + 256 * (7 - i))) /\\
    read X27 s = word (7 - i) /\\
    read X28 s = word_add stackpointer (word 512) /\\
    " ^ p256_comb4_mem32 160 "p256_comb_h2" ^ " /\\
    read (memory :> bytes64 (word_add stackpointer (word 3200))) s =
    word(bitval(p256_comb_flip n)) /\\
    read (memory :> bytes64 (word_add stackpointer (word 3208))) s = res /\\
    (?ents. read (memory :> bytes(word_add stackpointer (word 1024),2048)) s =
            ents /\\
            (" ^ p256_comb4_ents_ok_str ^ ")) /\\
    (?" ^ String.concat " " p256_comb4_cvars ^ ".
       p256_comb_st n i =
       (" ^ String.concat "," (map (fun v -> "&" ^ v) p256_comb4_cvars) ^ ") /\\
       " ^ String.concat " /\\ "
             (map (fun v -> v ^ " < p_256") p256_comb4_cvars) ^ " /\\
       " ^ String.concat " /\\\n       "
             (map2 (fun (_,off) v -> p256_comb4_mem32 off v)
                   p256_comb4_state_slots p256_comb4_cvars) ^ ")) /\\
   (read ZF s <=> i = 7)");;

(* ------------------------------------------------------------------------- *)
(* Tools for the composition.                                                *)
(* ------------------------------------------------------------------------- *)

let p256_comb4_lhs_is c th =
  try fst(strip_comb(lhs(concl th))) = c with Failure _ -> false;;

let p256_comb4_find_lhs c asl =
  snd(find (fun (_,th) -> p256_comb4_lhs_is c th) asl);;

let p256_comb4_numvars pre =
  map (fun (x,_) -> mk_var(pre ^ x,`:num`)) p256_comb4_state_slots;;

(* the 8 entries of column j in the contracts' argument order *)
let p256_comb4_ent_args j =
  List.concat (map (fun t ->
    [mk_comb(mk_comb(mk_comb(`p256_comb_ent_x`,`n:num`),j),mk_small_numeral t);
     mk_comb(mk_comb(mk_comb(`p256_comb_ent_v`,`n:num`),j),mk_small_numeral t)])
   (0--3));;

let p256_comb4_is_zf th =
  try lhs(concl th) = `read ZF s0` with Failure _ -> false;;

(* evaluate arithmetic inside word(...) only (not the 8 * 4 lengths) *)
let P256_COMB4_WORD_NUM_CONV =
  ONCE_DEPTH_CONV (fun t -> match t with
      Comb(Const("word",_),a) when not(is_numeral a) ->
        RAND_CONV NUM_REDUCE_CONV t
    | _ -> failwith "P256_COMB4_WORD_NUM_CONV");;

(* after MP_TAC of a segment theorem: discharge its hypotheses *)
let P256_COMB4_HYPS_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL; SOME_FLAGS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (SIMP_TAC[P256_COMB_ENT_BOUNDS; ARITH] THEN NO_TAC) ORELSE
     NONOVERLAPPING_TAC);
    ALL_TAC];;

let P256_COMB4_STRIP_EX_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_exists o concl)));;

(* close an invariant instance at the final state: everything but the two
   existentials by the assumptions, then the ghost ents and the state
   values (witnesses vs) *)
let P256_COMB4_INV_CLOSE_TAC vs =
  REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [EXISTS_TAC `ents:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY EXISTS_TAC vs THEN ASM_REWRITE_TAC[]];;

(* the entries of column j (a numeral or 6 - i) as assumptions *)
let P256_COMB4_COLUMN_TAC st j =
  MP_TAC(SPECL [st; `stackpointer:int64`; `n:num`; `ents:num`; j]
           P256_COMB4_COLUMN_ENTRIES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    CONV_TAC(LAND_CONV P256_COMB4_WORD_NUM_CONV) THEN STRIP_TAC];;

(* ------------------------------------------------------------------------- *)
(* ENTRY from ENTRY1 and ENTRY2.                                             *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_ENTRY_COMPOSE_TAC entry1_th entry2_th =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  MP_TAC(SPECL [`res:int64`; `scalar:int64`; `n:num`; `tables:num`;
                `pc:num`; `stackpointer:int64`] entry1_th) THEN
  P256_COMB4_HYPS_TAC THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s1" THEN
  MP_TAC(SPECL [`n:num`; `tables:num`; `pc:num`; `stackpointer:int64`]
         (REWRITE_RULE[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA]
            entry2_th)) THEN
  P256_COMB4_HYPS_TAC THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s2" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let p256_comb4_entry_composition_tm =
  mk_imp(p256_comb4_entry1_tm,
         mk_imp(p256_comb4_entry2_tm,p256_comb4_entry_tm));;

let P256_COMB4_ENTRY_COMPOSITION = time prove
 (p256_comb4_entry_composition_tm,
  DISCH_THEN(fun e1 -> DISCH_THEN(fun e2 ->
    P256_COMB4_ENTRY_COMPOSE_TAC e1 e2)));;

(* ------------------------------------------------------------------------- *)
(* The main composition.                                                     *)
(* ------------------------------------------------------------------------- *)

let P256_COMB4_COMPOSE_TAC entry_th begin_th column_th last_th =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `7` `pc + 0x2c04` `pc + 0x7a8c` p256_comb4_inv_tm THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop: ENTRY, ghost ents, BEGIN, mov x27 ***)

    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
    MP_TAC(SPECL [`res:int64`; `scalar:int64`; `n:num`; `tables:num`;
                  `pc:num`; `stackpointer:int64`] entry_th) THEN
    REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s1" THEN
    ABBREV_TAC
     `ents =
      read (memory :> bytes(word_add stackpointer (word 1024),2048)) s1` THEN
    W(fun (asl,w) ->
      let fa = snd(find (fun (_,th) -> is_forall(concl th) &&
                                       free_in `s1:armstate` (concl th)) asl)
      and et = snd(find (fun (_,th) -> concl th =
         `read (memory :> bytes(word_add stackpointer (word 1024),2048)) s1 =
          ents`) asl) in
      ASSUME_TAC(MATCH_MP P256_COMB4_ENTS (CONJ et fa))) THEN
    P256_COMB4_COLUMN_TAC `s1:armstate` `7` THEN
    MP_TAC(SPECL ([`pc:num`; `tables:num`; `stackpointer:int64`;
                   `word_add stackpointer (word 2816):int64`] @
                  p256_comb4_ent_args `7`) begin_th) THEN
    P256_COMB4_HYPS_TAC THEN
    ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s2" THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC [3] THEN
    ENSURES_FINAL_STATE_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[GSYM P256_COMB4_ST_0] o
                check (p256_comb4_lhs_is `p256_comb_begin`)) THEN
    CONV_TAC P256_COMB4_WORD_NUM_CONV THEN
    P256_COMB4_INV_CLOSE_TAC (p256_comb4_numvars "o_");

    (*** The loop body: column 6 - i from the ghost, COLUMN ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN P256_COMB4_STRIP_EX_TAC THEN
    P256_COMB4_COLUMN_TAC `s0:armstate` `6 - i` THEN
    MP_TAC(UNDISCH(SPECL [`stackpointer:int64`; `i:num`]
                           P256_COMB4_TP_NONOVERLAP)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC THEN
    MP_TAC(SPECL ([`pc:num`; `tables:num`; `stackpointer:int64`;
                   `word_add stackpointer (word (1024 + 256 * (6 - i))):int64`;
                   `word (7 - i):int64`] @
                  p256_comb4_numvars "c_" @ p256_comb4_ent_args `6 - i`)
                 column_th) THEN
    P256_COMB4_HYPS_TAC THEN
    REWRITE_TAC[UNDISCH(SPECL [`stackpointer:int64`; `i:num`]
      P256_COMB4_X26)] THEN
    ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s1" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[UNDISCH(SPEC `i:num` P256_COMB4_X27)]) THEN
    W(fun (asl,w) ->
       let st = p256_comb4_find_lhs `p256_comb_st` asl
       and col = p256_comb4_find_lhs `p256_comb_column` asl in
       ASSUME_TAC(TRANS (MATCH_MP P256_COMB4_ST_SUC st) col)) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[ARITH_RULE `1024 + 256 * (7 - (i + 1)) =
      1024 + 256 * (6 - i)`] THEN
    P256_COMB4_INV_CLOSE_TAC (p256_comb4_numvars "o_");

    (*** The back edge: the bne taken (ZF clear) ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN P256_COMB4_STRIP_EX_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check p256_comb4_is_zf) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN
    P256_COMB4_INV_CLOSE_TAC (p256_comb4_numvars "c_");

    (*** The exit: the bne not taken, LAST, FINAL, the math ***)

    ENSURES_INIT_TAC "s0" THEN P256_COMB4_STRIP_EX_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check p256_comb4_is_zf) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_ALT_EXEC [1] THEN
    MP_TAC(SPECL ([`pc:num`; `tables:num`; `stackpointer:int64`; `res:int64`] @
                  p256_comb4_numvars "c_") last_th) THEN
    P256_COMB4_HYPS_TAC THEN
    ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s2" THEN
    MP_TAC(SPECL [`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
                  `l_XX:num`; `l_YY:num`; `l_ZZ:num`;
                  `word(bitval(p256_comb_flip n)):int64`]
                 P256_COMB4_FINAL) THEN
    P256_COMB4_HYPS_TAC THEN
    ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_ALT_EXEC "s3" THEN
    ENSURES_FINAL_STATE_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `l_YY < p_256`)) THEN
    ASM_REWRITE_TAC[P256_COMB4_FLIP_WORD] THEN DISCH_TAC THEN
    REWRITE_TAC[bignum_triple_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
    CONV_TAC P256_COMB4_WORD_NUM_CONV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P256_COMB_RESULT_LAST THEN
    MAP_EVERY EXISTS_TAC (p256_comb4_numvars "c_") THEN
    ASM_REWRITE_TAC[]];;

let p256_comb4_composition_tm =
  itlist (fun a b -> mk_imp(a,b))
   [p256_comb4_entry_tm; p256_comb4_begin_tm; p256_comb4_column_tm;
    p256_comb4_last_tm]
   p256_comb4_correct_tm;;

let P256_COMB4_COMPOSITION = time prove
 (p256_comb4_composition_tm,
  DISCH_THEN(fun e -> DISCH_THEN(fun b ->
  DISCH_THEN(fun c -> DISCH_THEN(fun l ->
    P256_COMB4_COMPOSE_TAC e b c l)))));;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem, from the composition and the segment theorems.   *)
(* ------------------------------------------------------------------------- *)

let () =
  List.iter (fun (nm, th, tm) ->
      if not (hyp th = [] && aconv (concl th) tm) then
        failwith ("P256_MONTJSCALARMULBASE_ALT_CORRECT: " ^ nm ^
                  " is not exactly its segment contract"))
   [("P256_COMB4_ENTRY1", P256_COMB4_ENTRY1, p256_comb4_entry1_tm);
    ("P256_COMB4_ENTRY2", P256_COMB4_ENTRY2, p256_comb4_entry2_tm);
    ("P256_COMB4_BEGIN", P256_COMB4_BEGIN, p256_comb4_begin_tm);
    ("P256_COMB4_COLUMN", P256_COMB4_COLUMN, p256_comb4_column_tm);
    ("P256_COMB4_LAST", P256_COMB4_LAST, p256_comb4_last_tm)];;

let P256_COMB4_ENTRY =
  MP (MP P256_COMB4_ENTRY_COMPOSITION P256_COMB4_ENTRY1) P256_COMB4_ENTRY2;;

let P256_MONTJSCALARMULBASE_ALT_CORRECT =
  let th = rev_itlist (fun seg acc -> MP acc seg)
             [P256_COMB4_ENTRY; P256_COMB4_BEGIN; P256_COMB4_COLUMN;
              P256_COMB4_LAST]
             P256_COMB4_COMPOSITION in
  if hyp th = [] && concl th = p256_comb4_correct_tm then th
  else failwith "P256_MONTJSCALARMULBASE_ALT_CORRECT: unexpected form";;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT = time prove
 (p256_comb4_subroutine_correct_tm,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(11,11)
   P256_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst P256_MONTJSCALARMULBASE_ALT_EXEC]
      P256_MONTJSCALARMULBASE_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
     D8; D9; D10; D11; D12; D13; D14; D15]` 3376);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety.                                          *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`32768`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmulbase_alt" subroutine_signatures)
    P256_MONTJSCALARMULBASE_ALT_CORRECT
    P256_MONTJSCALARMULBASE_ALT_EXEC;;

let full_subr_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`32768`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmulbase_alt" subroutine_signatures)
    P256_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT
    P256_MONTJSCALARMULBASE_ALT_EXEC;;

(* ========================================================================= *)
(* The segment tactics of the safety proof of p256_montjscalarmulbase_alt:   *)
(* stepping a range of instructions, the abbreviations of the event lists in *)
(* the goal during stepping, the closes of the segments, and COMB4_SAFE_TAC, *)
(* the whole proof of P256_MONTJSCALARMULBASE_ALT_SAFE after                 *)
(* ASSERT_CONCL_TAC.                                                         *)
(* ========================================================================= *)

(* Stash assumptions satisfying p off the assumption list (they would be     *)
(* used as rewrites by every step). The theorems are kept in                 *)
(* comb4_safe_stash and used directly (as ASSUME theorems) at the end of the *)
(* segment.                                                                  *)

let comb4_safe_stash = ref ([]:thm list);;

let COMB4_SAFE_STASH_TAC p : tactic = fun (asl,w) ->
  let yes,no = partition (fun (_,th) -> p (concl th)) asl in
  comb4_safe_stash := map snd yes @ !comb4_safe_stash;
  ALL_TAC (no,w);;

let comb4_safe_is_e2_def c =
  is_eq c && is_var (lhs c) && fst(dest_var(lhs c)) = "e2";;

let comb4_safe_is_memacc c =
  is_comb c &&
  (let f,_ = strip_comb c in
   is_const f && fst(dest_const f) = "memaccess_inbounds");;

let COMB4_SAFE_STASH_E2_TAC =
  COMB4_SAFE_STASH_TAC (fun c ->
                        comb4_safe_is_e2_def c || comb4_safe_is_memacc c);;

(* memaccess_inbounds goal by COMB4_SAFE_MEMACC_RULE;                        *)
(* arith proves non-closed side conditions; hyps are the usable theorems for *)
(* non-literal sublists.                                                     *)

let COMB4_SAFE_MEMACC_TAC arith hyps : tactic = fun (asl,w as gl) ->
  let l = rand(rator(rator w)) and rr = rand(rator w) and wr = rand w in
  let inst = comb4_safe_memacc_instances rr wr in
  ACCEPT_TAC (COMB4_SAFE_MEMACC_RULE inst rr wr arith hyps l) gl;;

(* Arithmetic side conditions under a hypothesis like i < 7.                 *)

let comb4_safe_arith_under hth tm =
  MP (ARITH_RULE (mk_imp(concl hth,tm))) hth;;

(* Steps lo..hi of a segment (state names s<lo>..s<hi>), with pruning of     *)
(* memory facts and periodic abbreviation of the event list.                 *)

let comb4_safe_use_abs = ref true;;

let COMB4_SAFE_STEPS_RANGE_TAC execth lo hi =
  let step = if !comb4_safe_use_abs then COMB4_SAFE_STEP2_TAC else
    COMB4_SAFE_STEP_TAC in
  let rec go k =
    if k > hi then ALL_TAC else
    step execth ("s" ^ string_of_int k) THEN COMB4_SAFE_PRUNE_MEM_TAC THEN
    (if k mod !comb4_safe_abbrev_every = 0 then COMB4_SAFE_ABBREV_EVENTS_TAC
     else ALL_TAC) THEN
    go (k + 1) in
  go lo;;

(* ------------------------------------------------------------------------- *)
(* The proof structure.                                                      *)
(* ------------------------------------------------------------------------- *)

let comb4_safe_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
   APPEND (f_ev_post scalar res tables pc stackpointer)
    (APPEND (ENUMERATEL 7 (\i. f_ev_loop scalar res tables pc stackpointer i))
            (f_ev_pre scalar res tables pc stackpointer)) :(uarch_event)list`;;

(* The loop invariant: besides the bases sp, x26 (the entries of the column, *)
(* sp + 2816 - 256 i at the loop head) and x28 = sp + 512 and the counter    *)
(* x27, the result pointer saved at sp + 3208 (x0 is a temporary of the      *)
(* field operations; the pointer is reloaded from there after the loop).     *)

let comb4_safe_loop_inv =
 `\i s. read SP s = stackpointer /\
        read (memory :> bytes64 (word_add stackpointer (word 3208))) s = res /\
        read X26 s = word_add stackpointer (word (2816 - 256 * i)) /\
        read X27 s = word (7 - i) /\
        read X28 s = word_add stackpointer (word 512)`;;

let comb4_safe_regions = [`stackpointer:int64`,`3216`; `res:int64`,`96`];;

comb4_safe_base_vars := [`stackpointer:int64`; `res:int64`; `scalar:int64`;
                         `tables:num`; `pc:num`];;

let COMB4_SAFE_DISCARD_TABLE_TAC =
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "p256_montjscalarmulbase_alt_table_data"))
       (concl th));;

let comb4_safe_no_arith tm =
  failwith ("comb4_safe_no_arith: " ^ string_of_term tm);;

(* Abbreviate the parts of the goal that contain an f_ev metavariable (the   *)
(* event list of the postcondition) by fresh variables comb4_safe_fev<n>,    *)
(* by CHOOSE as for the trace; they are expanded again just before the       *)
(* close. This is for speed: while the goal contains a metavariable,         *)
(* every theorem in the justification of a step contains it too,             *)
(* and the justification instantiates them all with its final value,         *)
(* the big event list of the segment (INST also traverses the substituted    *)
(* term at each binder to check for capture); that made the steps more than  *)
(* ten times slower. The abbreviated goal does not contain the metavariable, *)
(* so the instantiation leaves the step theorems alone.                      *)

let comb4_safe_meta_defs = ref ([]:thm list);;
let comb4_safe_meta_count = ref 0;;

(* Whether the name n begins with the string p (the length is taken from p,  *)
(* so the test does not depend on how long the prefix is).                   *)

let comb4_safe_has_prefix p n =
  let k = String.length p in
  String.length n >= k && String.sub n 0 k = p;;

let rec comb4_safe_find_meta fw tm acc =
  let ok =
    (match tm with Var(_,_) | Const(_,_) -> false | _ -> true) &&
    (let ty = type_of tm in ty = `:(uarch_event)list` ||
                            ty = `:num->(uarch_event)list`) &&
    (let fv = frees tm in
     subset fv fw &&
     exists (fun v -> comb4_safe_has_prefix "f_ev" (fst(dest_var v))) fv) in
  if ok then tm::acc else
  match tm with
    Comb(s,t) -> comb4_safe_find_meta fw s (comb4_safe_find_meta fw t acc)
  | Abs(_,t) -> comb4_safe_find_meta fw t acc
  | _ -> acc;;

let COMB4_SAFE_ABBREV_META_TAC : tactic = fun (asl,w as gl) ->
  let fw = frees w in
  let ts = setify (comb4_safe_find_meta fw w []) in
  let abbrev t =
    let n = !comb4_safe_meta_count in
    comb4_safe_meta_count := n + 1;
    let v = mk_var("comb4_safe_fev" ^ string_of_int n, type_of t) in
    let exth = EXISTS (mk_exists(v,mk_eq(t,v)),t) (REFL t) in
    X_CHOOSE_THEN v (fun eqth ->
                     comb4_safe_meta_defs := eqth :: !comb4_safe_meta_defs;
                                 SUBST1_TAC eqth) exth in
  (comb4_safe_meta_defs := []; MAP_EVERY abbrev ts) gl;;

let COMB4_SAFE_EXPAND_META_TAC : tactic = fun gl ->
  MAP_EVERY (fun th -> SUBST1_TAC(SYM th)) (!comb4_safe_meta_defs) gl;;

(* After the last step of a segment whose precondition has no trace (pre).   *)

let COMB4_SAFE_CLOSE_PRE_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  COMB4_SAFE_EXPAND_TRACE_TAC THEN COMB4_SAFE_EXPAND_META_TAC THEN
  SAFE_META_EXISTS_TAC allowed_vars_e THEN
  CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
  CONJ_TAC THENL [FULL_UNIFY_F_EVENTS_TAC; ALL_TAC] THEN
  COMB4_SAFE_MEMACC_TAC comb4_safe_no_arith [];;

(* The pre segment pc+0x2c .. pc+0x2c04 (5566 steps) as a list of tactics    *)
(* for consecutive step ranges: the scalar and the index records (steps 1 to *)
(* 147), the adrp/add of the table address (folded after step 149), the      *)
(* setup of the scan, the scan loop unrolled (4 x 920 steps: x1 runs through *)
(* the table, x2 through the entries, x3 through the index records), and the *)
(* constant 2 * H and column 7 up to the mov x27, #7 at pc+0x2c00.           *)

let COMB4_SAFE_PRE_START_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_INIT_TAC "s0" THEN COMB4_SAFE_DISCARD_TABLE_TAC THEN
  COMB4_SAFE_FRAME_SETUP_TAC comb4_safe_regions THEN
  COMB4_SAFE_TRACE_RESET_TAC;;

(* The facts for the registers that are dead after the index records (x0,    *)
(* whose value is saved at sp + 3208, and the constants of the scalar        *)
(* reduction and of the transposition) are dropped before the scan: every    *)
(* step carries each register fact over its writes.                          *)

let COMB4_SAFE_DROP_REGS_TAC names =
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> let c = concl th in
      is_eq c &&
      (match lhs c with
         Comb(Comb(Const("read",_),Const(n,_)),_) -> mem n names
       | _ -> false));;

let comb4_safe_pre_chunks execth =
  [COMB4_SAFE_STEPS_RANGE_TAC execth 1 149 THEN
   FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
   COMB4_SAFE_DROP_REGS_TAC
    ["X0"; "X17"; "X19"; "X21"; "X22"; "X23"; "X24"; "X25"];
   COMB4_SAFE_STEPS_RANGE_TAC execth 150 151] @
  map (fun it -> let lo = 151 + 920 * (it - 1) + 1 in
                 COMB4_SAFE_STEPS_RANGE_TAC execth lo (lo + 919)) (1--4) @
  [COMB4_SAFE_STEPS_RANGE_TAC execth 3832 5566];;

let COMB4_SAFE_PRE_TAC execth =
  COMB4_SAFE_PRE_START_TAC THEN COMB4_SAFE_ABBREV_META_TAC THEN
  EVERY (comb4_safe_pre_chunks execth) THEN
  COMB4_SAFE_CLOSE_PRE_TAC;;

(* Loop-body normalizations: x26 after the sub at the loop head, and the     *)
(* counter / PC conjuncts of the postcondition.                              *)

let COMB4_SAFE_WORD_SUB_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let COMB4_SAFE_X26_NORM_TAC =
  SUBGOAL_THEN
   `word_sub (word_add stackpointer (word (2816 - 256 * i))) (word 256):int64 =
    word_add stackpointer (word (2816 - 256 * (i + 1)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_add z (word a)) (word b):int64 =
      word_add z (word_sub (word a) (word b))`] THEN
    AP_TERM_TAC THEN COMB4_SAFE_WORD_SUB_TAC;
    ALL_TAC];;

let COMB4_SAFE_STASH_RESET_TAC : tactic =
  fun gl -> comb4_safe_stash := []; ALL_TAC gl;;

let comb4_safe_stashed p = find (p o concl) !comb4_safe_stash;;

(* The PC conjunct after the loop body (the bne on the ZF of subs x27):      *)
(*   (if ~(val (word_sub (word (7 - i)) (word 1)) = 0) then word A           *)
(*    else word B) = word (if i + 1 < 7 then A else B)                       *)

let COMB4_SAFE_LOOP_PC_TAC =
  SUBGOAL_THEN
   `~(val (word_sub (word (7 - i)) (word 1):int64) = 0) <=> i + 1 < 7`
   SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1; VAL_WORD; DIMINDEX_64] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `7 - i < 2 EXP 64`] THEN
    UNDISCH_TAC `i < 7` THEN ARITH_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[]];;

(* Generalize the big closed event lists in the goal (the instantiated       *)
(* f_ev_pre / f_ev_loop of earlier segments) to fresh variables              *)
(* comb4_safe_big<n> by SPEC_TAC: every step renames a bound state variable  *)
(* in the goal (X_GEN_TAC), which would traverse them,                       *)
(* and the justifications would carry them in assumptions.                   *)
(* Done before ENSURES_INIT_TAC, so that the precondition (hence the stashed *)
(* e2 definition) and the postcondition use the same variable.               *)

let comb4_safe_big_count = ref 0;;

let comb4_safe_size_gt n tm =
  let c = ref 0 in
  let rec go tm =
    incr c; if !c > n then raise Exit else
    match tm with
      Comb(s,t) -> go s; go t
    | Abs(_,t) -> go t
    | _ -> () in
  try go tm; false with Exit -> true;;

let comb4_safe_evl_ty = `:(uarch_event)list`
and comb4_safe_evf_ty = `:num->(uarch_event)list`;;

let comb4_safe_is_fev v = comb4_safe_has_prefix "f_ev" (fst(dest_var v));;

(* Top-down: the maximal subterms of event-list (or num -> event-list)       *)
(* type that are big, mention no bound variables of the goal and no f_ev     *)
(* metavariable.                                                             *)

let rec comb4_safe_find_big fw tm acc =
  let ok =
    (match tm with Var(_,_) | Const(_,_) -> false | _ -> true) &&
    (let ty = type_of tm in
     ty = comb4_safe_evl_ty || ty = comb4_safe_evf_ty) &&
    comb4_safe_size_gt 2000 tm &&
    (let fv = frees tm in subset fv fw && not (exists comb4_safe_is_fev fv)) in
  if ok then tm::acc else
  match tm with
    Comb(s,t) -> comb4_safe_find_big fw s (comb4_safe_find_big fw t acc)
  | Abs(_,t) -> comb4_safe_find_big fw t acc
  | _ -> acc;;

let COMB4_SAFE_GEN_BIG_TAC : tactic = fun (asl,w as gl) ->
  let fw = frees w in
  let maxl = setify (comb4_safe_find_big fw w []) in
  let gen t =
    let n = !comb4_safe_big_count in
    comb4_safe_big_count := n + 1;
    let v = mk_var("comb4_safe_big" ^ string_of_int n, type_of t) in
    SPEC_TAC(t,v) THEN X_GEN_TAC v in
  MAP_EVERY gen maxl gl;;

(* After the last step of a segment whose precondition has a trace e2        *)
(* (stashed with its memaccess fact): instantiate the new trace, then the    *)
(* f_ev metavariable (with e2 expanded), then memaccess using the stashed    *)
(* fact for e2. arith proves symbolic side conditions.                       *)

let COMB4_SAFE_CLOSE_EVENTS_TAC arith : tactic = fun gl ->
  let e2def = comb4_safe_stashed comb4_safe_is_e2_def
  and macc = comb4_safe_stashed comb4_safe_is_memacc in
  (COMB4_SAFE_EXPAND_TRACE_TAC THEN COMB4_SAFE_EXPAND_META_TAC THEN
   SAFE_META_EXISTS_TAC allowed_vars_e THEN
   CONJ_TAC THENL [EXISTS_E2_TAC allowed_vars_e; ALL_TAC] THEN
   CONJ_TAC THENL [SUBST1_TAC e2def THEN FULL_UNIFY_F_EVENTS_TAC; ALL_TAC] THEN
   COMB4_SAFE_MEMACC_TAC arith [macc]) gl;;

(* The main loop body (symbolic i < 7): 5027 steps from pc+0x2c04 back to    *)
(* the bne at pc+0x7a8c; x26 is normalized after its sub at step 1.          *)

let COMB4_SAFE_BODY_TAC execth =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN COMB4_SAFE_GEN_BIG_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  COMB4_SAFE_STASH_RESET_TAC THEN COMB4_SAFE_STASH_E2_TAC THEN
  COMB4_SAFE_ABBREV_META_TAC THEN
  COMB4_SAFE_FRAME_SETUP_TAC comb4_safe_regions THEN
  COMB4_SAFE_TRACE_RESET_TAC THEN
  COMB4_SAFE_STEPS_RANGE_TAC execth 1 1 THEN COMB4_SAFE_X26_NORM_TAC THEN
  COMB4_SAFE_STEPS_RANGE_TAC execth 2 5027 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [COMB4_SAFE_LOOP_PC_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [COMB4_SAFE_WORD_SUB_TAC; ALL_TAC] THEN
  COMB4_SAFE_CLOSE_EVENTS_TAC (comb4_safe_arith_under (ASSUME `i < 7`));;

(* After the loop: the final addition and the output with the optional       *)
(* negation, 937 steps from pc+0x7a90 to pc+0x8934.                          *)

let COMB4_SAFE_POST_TAC execth =
  COMB4_SAFE_GEN_BIG_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  COMB4_SAFE_STASH_RESET_TAC THEN COMB4_SAFE_STASH_E2_TAC THEN
  COMB4_SAFE_ABBREV_META_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  COMB4_SAFE_FRAME_SETUP_TAC comb4_safe_regions THEN
  COMB4_SAFE_TRACE_RESET_TAC THEN
  COMB4_SAFE_STEPS_RANGE_TAC execth 1 937 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  COMB4_SAFE_CLOSE_EVENTS_TAC comb4_safe_no_arith;;

(* The whole SAFE proof after ASSERT_CONCL_TAC full_spec. Run it inside one  *)
(* prove (as below), not in the subgoal package: each segment close          *)
(* instantiates a metavariable for its trace e2 (SAFE_META_EXISTS_TAC), and  *)
(* META_EXISTS_TAC names it by mk_primed_var against that subgoal only, so   *)
(* the closes of different segments use the same name e2'. Inside prove each *)
(* close is justified as soon as its subgoal is solved, so this is harmless; *)
(* with e / ee the instantiations of all closes are composed, only the first *)
(* one of a name is kept, and top_thm fails (in EQ_MP).                      *)

let COMB4_SAFE_TAC execth =
  CONCRETIZE_F_EVENTS_TAC comb4_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0x2c04` `pc + 0x7a90`
    comb4_safe_loop_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; COMB4_SAFE_PRE_TAC execth; COMB4_SAFE_BODY_TAC execth;
    COMB4_SAFE_POST_TAC execth];;

(* ========================================================================= *)
(* Constant-time and memory safety of p256_montjscalarmulbase_alt (four-     *)
(* table signed comb, ARM): P256_MONTJSCALARMULBASE_ALT_SAFE (statement      *)
(* full_spec) and P256_MONTJSCALARMULBASE_ALT_SUBROUTINE_SAFE (statement     *)
(* full_subr_spec). Both statements are made by mk_safety_spec from the      *)
(* statements of the CORRECT theorems; the proofs below do not use the       *)
(* CORRECT theorems themselves.                                              *)
(*                                                                           *)
(* Proof structure: the event trace is                                       *)
(*   f_ev_post ++ ENUMERATEL 7 f_ev_loop ++ f_ev_pre                         *)
(* along the control flow: the straight-line code from pc+0x2c to the main   *)
(* loop at pc+0x2c04 with the 4 iterations of the table scan unrolled, the   *)
(* main loop (7 iterations, x26 = sp + 2816 - 256 i, x27 = 7 - i, the result *)
(* pointer saved at sp + 3208), and the final addition with the output to    *)
(* pc+0x8934. Every segment is stepped with the cheap steps                  *)
(* COMB4_SAFE_STEP_TAC / COMB4_SAFE_STEP2_TAC (values of data registers are  *)
(* dropped, only address facts are kept), the event trace is abbreviated     *)
(* periodically, the event lists of the postcondition that contain f_ev      *)
(* metavariables are abbreviated during stepping (otherwise every step       *)
(* justification instantiates them with the final big lists), the closed     *)
(* event lists of earlier segments are generalized, and memaccess_inbounds   *)
(* is proved by the linear-time rule COMB4_SAFE_MEMACC_RULE.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The core safety theorem (the statement is full_spec).                     *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x278)) /\
           ALL (nonoverlapping (stackpointer,3216))
               [(word pc,0x8964); (word tables,32768); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x8964)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p256_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word(pc + 0x2c) /\
                    bytes_loaded s (word tables)
                      p256_montjscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0x8934) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,32; res,96; stackpointer,3216;
                           word tables,32768]
                          [res,96; stackpointer,3216]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [Q8; Q9; Q10; Q11; Q12; Q13; Q14; Q15] ,,
                MAYCHANGE [memory :> bytes(res,96);
                           memory :> bytes(stackpointer,3216)])`,
  ASSERT_CONCL_TAC full_spec THEN
  COMB4_SAFE_TAC P256_MONTJSCALARMULBASE_ALT_EXEC);;

(* ------------------------------------------------------------------------- *)
(* The subroutine form (the statement is full_subr_spec).                    *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x278)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 3376),3376))
               [(word pc,0x8964); (word tables,32768); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x8964)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p256_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p256_montjscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 3376))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,32; res,96;
                           word_sub stackpointer (word 3376),3376;
                           word tables,32768]
                          [res,96; word_sub stackpointer (word 3376),3376]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [memory :> bytes(res,96);
                           memory :> bytes(word_sub stackpointer (word 3376),
                                           3376)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC ~pre_post_nsteps:(11,11)
    P256_MONTJSCALARMULBASE_ALT_EXEC
    (REWRITE_RULE[P256_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                  fst P256_MONTJSCALARMULBASE_ALT_EXEC]
     P256_MONTJSCALARMULBASE_ALT_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
      D8; D9; D10; D11; D12; D13; D14; D15]` 3376 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
