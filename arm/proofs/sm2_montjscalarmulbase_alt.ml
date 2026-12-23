(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the SM2 generator by a folded signed             *)
(* multi-comb ("Hamburg comb") with a 41024-byte table of affine multiples,  *)
(* using Jacobian doublings and mixed additions in Montgomery coordinates.   *)
(* The mathematics of the comb is in common/sm2_signed_comb.ml.              *)
(*                                                                           *)
(* The code reduces the scalar mod n_sm2, folds it, and writes the 37        *)
(* (bf, mask) pairs (bf = index + 1) of the comb digits to the stack, the    *)
(* last one a dummy. Then for rounds i = 3 downto 0 the accumulator is       *)
(* doubled (if i < 3) and the comb digits d(8,i), d(7,i), ..., d(0,i) are    *)
(* added by mixed additions, d(8,3) being the initial accumulator. Each      *)
(* table lookup is a constant-time scan of a whole table row: the first two  *)
(* by separate loops, the others interleaved with the preceding mixed        *)
(* addition (the local subroutines sm2_montjmixadd_scan64, scanning a        *)
(* 64-entry row, and sm2_montjmixadd_scan128, scanning the 128-entry top     *)
(* row, which write the sum over their first input). The doubling is a       *)
(* local copy of sm2_montjdouble_alt. Finally -G is added to a copy of the   *)
(* accumulator, the sum being used if the folded scalar is even, and the     *)
(* result is negated if the scalar was folded. The proof is that of          *)
(* p256_montjscalarmulbase_alt for SM2.                                      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/ccsm2.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/sm2_montjdouble_alt.ml";;
needs "common/sm2_signed_comb.ml";;
needs "arm/proofs/utils/sm2_scalarmulbase_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, with the local subroutines: the mixed additions with the table  *)
(* scan for 64-entry rows (at 0xbfc) and for the 128-entry top row (at       *)
(* 0x2b58), and the doubling (at 0x54b4). The table is the .rodata data,     *)
(* checked against the comb definitions below.                               *)
(* ------------------------------------------------------------------------- *)

let sm2_montjscalarmulbase_alt_mc,sm2_montjscalarmulbase_alt_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "sm2_montjscalarmulbase_alt_table"
      | "_sm2_montjscalarmulbase_alt_table"
        -> "sm2_montjscalarmulbase_alt_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "sm2_montjscalarmulbase_alt_mc"
    "arm/sm2/sm2_montjscalarmulbase_alt.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10d43ff;         (* arm_SUB SP SP (rvalue (word 848)) *)
  w 0xaa0003f5;         (* arm_MOV X21 X0 *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xd288246a;         (* arm_MOV X10 (rvalue (word 16675)) *)
  w 0xf2a73aaa;         (* arm_MOVK X10 (word 14805) 16 *)
  w 0xf2de812a;         (* arm_MOVK X10 (word 62473) 32 *)
  w 0xf2ea776a;         (* arm_MOVK X10 (word 21435) 48 *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd280a56b;         (* arm_MOV X11 (rvalue (word 1323)) *)
  w 0xf2a438cb;         (* arm_MOVK X11 (word 8646) 16 *)
  w 0xf2dbed6b;         (* arm_MOVK X11 (word 57195) 32 *)
  w 0xf2ee406b;         (* arm_MOVK X11 (word 29187) 48 *)
  w 0x92c0002d;         (* arm_MOVN X13 (word 1) 32 *)
  w 0xeb0a0046;         (* arm_SUBS X6 X2 X10 *)
  w 0xfa0b0067;         (* arm_SBCS X7 X3 X11 *)
  w 0xba1f0088;         (* arm_ADCS X8 X4 XZR *)
  w 0xfa0d00a9;         (* arm_SBCS X9 X5 X13 *)
  w 0x9a863042;         (* arm_CSEL X2 X2 X6 Condition_CC *)
  w 0x9a873063;         (* arm_CSEL X3 X3 X7 Condition_CC *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8930a5;         (* arm_CSEL X5 X5 X9 Condition_CC *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0xeb020146;         (* arm_SUBS X6 X10 X2 *)
  w 0xfa030167;         (* arm_SBCS X7 X11 X3 *)
  w 0xfa040188;         (* arm_SBCS X8 X12 X4 *)
  w 0xda0501a9;         (* arm_SBC X9 X13 X5 *)
  w 0xd294122a;         (* arm_MOV X10 (rvalue (word 41105)) *)
  w 0xf2b39d4a;         (* arm_MOVK X10 (word 40170) 16 *)
  w 0xf2df408a;         (* arm_MOVK X10 (word 64004) 32 *)
  w 0xf2f53baa;         (* arm_MOVK X10 (word 43485) 48 *)
  w 0xd28052ab;         (* arm_MOV X11 (rvalue (word 661)) *)
  w 0xf2b21c6b;         (* arm_MOVK X11 (word 37091) 16 *)
  w 0xf2ddf6ab;         (* arm_MOVK X11 (word 61365) 32 *)
  w 0xf2f7202b;         (* arm_MOVK X11 (word 47361) 48 *)
  w 0xb2007bed;         (* arm_MOV X13 (rvalue (word 9223372034707292159)) *)
  w 0xeb02015f;         (* arm_CMP X10 X2 *)
  w 0xfa03017f;         (* arm_SBCS XZR X11 X3 *)
  w 0xfa04019f;         (* arm_SBCS XZR X12 X4 *)
  w 0xfa0501bf;         (* arm_SBCS XZR X13 X5 *)
  w 0x9a9f27f9;         (* arm_CSET X25 Condition_CC *)
  w 0x9a8230c2;         (* arm_CSEL X2 X6 X2 Condition_CC *)
  w 0x9a8330e3;         (* arm_CSEL X3 X7 X3 Condition_CC *)
  w 0x9a843104;         (* arm_CSEL X4 X8 X4 Condition_CC *)
  w 0x9a853125;         (* arm_CSEL X5 X9 X5 Condition_CC *)
  w 0x92400058;         (* arm_AND X24 X2 (rvalue (word 1)) *)
  w 0xd2400318;         (* arm_EOR X24 X24 (rvalue (word 1)) *)
  w 0x93c20462;         (* arm_EXTR X2 X3 X2 1 *)
  w 0x93c30483;         (* arm_EXTR X3 X4 X3 1 *)
  w 0x93c404a4;         (* arm_EXTR X4 X5 X4 1 *)
  w 0xd341fca5;         (* arm_LSR X5 X5 1 *)
  w 0xb24100a5;         (* arm_ORR X5 X5 (rvalue (word 9223372036854775808)) *)
  w 0x910403e0;         (* arm_ADD X0 SP (rvalue (word 256)) *)
  w 0x93c58fea;         (* arm_EXTR X10 XZR X5 35 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd35c714c;         (* arm_UBFM X12 X10 28 28 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240196b;         (* arm_AND X11 X11 (rvalue (word 127)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c51fea;         (* arm_EXTR X10 XZR X5 7 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c4acaa;         (* arm_EXTR X10 X5 X4 43 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c43caa;         (* arm_EXTR X10 X5 X4 15 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3cc8a;         (* arm_EXTR X10 X4 X3 51 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c35c8a;         (* arm_EXTR X10 X4 X3 23 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2ec6a;         (* arm_EXTR X10 X3 X2 59 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c27c6a;         (* arm_EXTR X10 X3 X2 31 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c20c6a;         (* arm_EXTR X10 X3 X2 3 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c58bea;         (* arm_EXTR X10 XZR X5 34 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd35c714c;         (* arm_UBFM X12 X10 28 28 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240196b;         (* arm_AND X11 X11 (rvalue (word 127)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c51bea;         (* arm_EXTR X10 XZR X5 6 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c4a8aa;         (* arm_EXTR X10 X5 X4 42 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c438aa;         (* arm_EXTR X10 X5 X4 14 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3c88a;         (* arm_EXTR X10 X4 X3 50 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3588a;         (* arm_EXTR X10 X4 X3 22 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2e86a;         (* arm_EXTR X10 X3 X2 58 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2786a;         (* arm_EXTR X10 X3 X2 30 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2086a;         (* arm_EXTR X10 X3 X2 2 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c587ea;         (* arm_EXTR X10 XZR X5 33 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd35c714c;         (* arm_UBFM X12 X10 28 28 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240196b;         (* arm_AND X11 X11 (rvalue (word 127)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c517ea;         (* arm_EXTR X10 XZR X5 5 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c4a4aa;         (* arm_EXTR X10 X5 X4 41 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c434aa;         (* arm_EXTR X10 X5 X4 13 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3c48a;         (* arm_EXTR X10 X4 X3 49 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3548a;         (* arm_EXTR X10 X4 X3 21 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2e46a;         (* arm_EXTR X10 X3 X2 57 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2746a;         (* arm_EXTR X10 X3 X2 29 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2046a;         (* arm_EXTR X10 X3 X2 1 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c583ea;         (* arm_EXTR X10 XZR X5 32 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd35c714c;         (* arm_UBFM X12 X10 28 28 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240196b;         (* arm_AND X11 X11 (rvalue (word 127)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c513ea;         (* arm_EXTR X10 XZR X5 4 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c4a0aa;         (* arm_EXTR X10 X5 X4 40 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c430aa;         (* arm_EXTR X10 X5 X4 12 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3c08a;         (* arm_EXTR X10 X4 X3 48 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c3508a;         (* arm_EXTR X10 X4 X3 20 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2e06a;         (* arm_EXTR X10 X3 X2 56 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2706a;         (* arm_EXTR X10 X3 X2 28 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2006a;         (* arm_EXTR X10 X3 X2 0 *)
  w 0x9200e14b;         (* arm_AND X11 X10 (rvalue (word 1229782938247303441)) *)
  w 0xaa4b0d6b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 3) *)
  w 0x9200c56b;         (* arm_AND X11 X11 (rvalue (word 217020518514230019)) *)
  w 0xaa4b196b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 6) *)
  w 0x92008d6b;         (* arm_AND X11 X11 (rvalue (word 4222189076152335)) *)
  w 0xaa4b316b;         (* arm_ORR X11 X11 (Shiftedreg X11 LSR 12) *)
  w 0xd358614c;         (* arm_UBFM X12 X10 24 24 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c016b;         (* arm_EOR X11 X11 X12 *)
  w 0x9240156b;         (* arm_AND X11 X11 (rvalue (word 63)) *)
  w 0x9100056b;         (* arm_ADD X11 X11 (rvalue (word 1)) *)
  w 0xa881300b;         (* arm_STP X11 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0xd280002b;         (* arm_MOV X11 (rvalue (word 1)) *)
  w 0xa9007c0b;         (* arm_STP X11 XZR X0 (Immediate_Offset (iword (&0))) *)
  ADRP (mk_var("sm2_montjscalarmulbase_alt_table_data",`:num`),0,2112,19);
  ADD_rri64 (mk_var("sm2_montjscalarmulbase_alt_table_data",`:num`),0,19,19);
  w 0x910403f6;         (* arm_ADD X22 SP (rvalue (word 256)) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c19;         (* arm_DUP_GEN Q25 X0 64 128 *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e400;         (* arm_MOVI Q0 (word 0) *)
  w 0x4f00e401;         (* arm_MOVI Q1 (word 0) *)
  w 0x4f00e402;         (* arm_MOVI Q2 (word 0) *)
  w 0x4f00e403;         (* arm_MOVI Q3 (word 0) *)
  w 0xd2801003;         (* arm_MOV X3 (rvalue (word 128)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xad404410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad414c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&32))) *)
  w 0x91010000;         (* arm_ADD X0 X0 (rvalue (word 64)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffec1;         (* arm_BNE (word 2097112) *)
  w 0xad0007e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&0))) *)
  w 0xad010fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9421fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94327e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800003;         (* arm_MOVN X3 (word 0) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9021fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90327e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xa90407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xd2c00021;         (* arm_MOVZ X1 (word 1) 32 *)
  w 0xa90507ff;         (* arm_STP XZR X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa8c10ac1;         (* arm_LDP X1 X2 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x91400a60;         (* arm_ADD X0 X19 (rvalue (word 8192)) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e400;         (* arm_MOVI Q0 (word 0) *)
  w 0x4f00e401;         (* arm_MOVI Q1 (word 0) *)
  w 0x4f00e402;         (* arm_MOVI Q2 (word 0) *)
  w 0x4f00e403;         (* arm_MOVI Q3 (word 0) *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xad404410;         (* arm_LDP Q16 Q17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad414c12;         (* arm_LDP Q18 Q19 X0 (Immediate_Offset (iword (&32))) *)
  w 0x91010000;         (* arm_ADD X0 X0 (rvalue (word 64)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffec1;         (* arm_BNE (word 2097112) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800003;         (* arm_MOVN X3 (word 0) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9081fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90927e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x91400a7c;         (* arm_ADD X28 X19 (rvalue (word 8192)) *)
  w 0xd2800094;         (* arm_MOV X20 (rvalue (word 4)) *)
  w 0x14000032;         (* arm_B (word 200) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800003;         (* arm_MOVN X3 (word 0) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9081fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90927e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x940012ad;         (* arm_BL (word 19124) *)
  w 0x91400a7c;         (* arm_ADD X28 X19 (rvalue (word 8192)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910183e2;         (* arm_ADD X2 SP (rvalue (word 96)) *)
  w 0x94000077;         (* arm_BL (word 476) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800003;         (* arm_MOVN X3 (word 0) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9081fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90927e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xd28000f7;         (* arm_MOV X23 (rvalue (word 7)) *)
  w 0x9140079c;         (* arm_ADD X28 X28 (rvalue (word 4096)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910183e2;         (* arm_ADD X2 SP (rvalue (word 96)) *)
  w 0x9400005b;         (* arm_BL (word 364) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0x92800003;         (* arm_MOVN X3 (word 0) 0 *)
  w 0xfa080063;         (* arm_SBCS X3 X3 X8 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9081fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90927e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xf10006f7;         (* arm_SUBS X23 X23 (rvalue (word 1)) *)
  w 0x54fffc81;         (* arm_BNE (word 2097040) *)
  w 0xaa1303fc;         (* arm_MOV X28 X19 *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910183e2;         (* arm_ADD X2 SP (rvalue (word 96)) *)
  w 0x94000815;         (* arm_BL (word 8276) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff501;         (* arm_BNE (word 2096800) *)
  w 0x4eb91f38;         (* arm_MOV_VEC Q24 Q25 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0xaa1303fc;         (* arm_MOV X28 X19 *)
  w 0x910283e0;         (* arm_ADD X0 SP (rvalue (word 160)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91402a62;         (* arm_ADD X2 X19 (rvalue (word 40960)) *)
  w 0x94000035;         (* arm_BL (word 212) *)
  w 0xeb1f031f;         (* arm_CMP X24 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90006a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94b0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&176))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90106a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&16))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94e0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&224))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90406a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&64))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94f0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&240))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90506a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&80))) *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9431fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94c27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94d2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&208))) *)
  w 0x9a841104;         (* arm_CSEL X4 X8 X4 Condition_NE *)
  w 0x9a851125;         (* arm_CSEL X5 X9 X5 Condition_NE *)
  w 0x9a861146;         (* arm_CSEL X6 X10 X6 Condition_NE *)
  w 0x9a871167;         (* arm_CSEL X7 X11 X7 Condition_NE *)
  w 0x92800008;         (* arm_MOVN X8 (word 0) 0 *)
  w 0xeb040108;         (* arm_SUBS X8 X8 X4 *)
  w 0xb2607fe9;         (* arm_MOV X9 (rvalue (word 18446744069414584320)) *)
  w 0xfa050129;         (* arm_SBCS X9 X9 X5 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0xfa06014a;         (* arm_SBCS X10 X10 X6 *)
  w 0x92c0002b;         (* arm_MOVN X11 (word 1) 32 *)
  w 0xda07016b;         (* arm_SBC X11 X11 X7 *)
  w 0xeb1f033f;         (* arm_CMP X25 XZR *)
  w 0x9a841104;         (* arm_CSEL X4 X8 X4 Condition_NE *)
  w 0x9a851125;         (* arm_CSEL X5 X9 X5 Condition_NE *)
  w 0x9a861146;         (* arm_CSEL X6 X10 X6 Condition_NE *)
  w 0x9a871167;         (* arm_CSEL X7 X11 X7 Condition_NE *)
  w 0xa90216a4;         (* arm_STP X4 X5 X21 (Immediate_Offset (iword (&32))) *)
  w 0xa9031ea6;         (* arm_STP X6 X7 X21 (Immediate_Offset (iword (&48))) *)
  w 0x910d43ff;         (* arm_ADD SP SP (rvalue (word 848)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10303ff;         (* arm_SUB SP SP (rvalue (word 192)) *)
  w 0xaa0003ef;         (* arm_MOV X15 X0 *)
  w 0xaa0103f0;         (* arm_MOV X16 X1 *)
  w 0xaa0203f1;         (* arm_MOV X17 X2 *)
  w 0xa9440e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&64))) *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0xa9451604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&80))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0x3dc01390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 64)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x3dc01791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 80)) *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x3dc01b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 96)) *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0x3dc01f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 112)) *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x3dc02390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 128)) *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x3dc02791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 144)) *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x3dc02b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 160)) *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x3dc02f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 176)) *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x3dc04390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 256)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x3dc04791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 272)) *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x3dc04b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 288)) *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x3dc04f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 304)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0xda9f33e2;         (* arm_CSETM X2 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x92607c43;         (* arm_AND X3 X2 (rvalue (word 18446744069414584320)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x925ff845;         (* arm_AND X5 X2 (rvalue (word 18446744069414584319)) *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9441203;         (* arm_LDP X3 X4 X16 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9422227;         (* arm_LDP X7 X8 X17 (Immediate_Offset (iword (&32))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x3dc05390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 320)) *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9432a29;         (* arm_LDP X9 X10 X17 (Immediate_Offset (iword (&48))) *)
  w 0x3dc05791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 336)) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc05b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 352)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc05f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 368)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9451a05;         (* arm_LDP X5 X6 X16 (Immediate_Offset (iword (&80))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x3dc07390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 448)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x3dc07791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 464)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x3dc07b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 480)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc07f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 496)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x3dc08390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 512)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x3dc08791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 528)) *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x3dc08b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 544)) *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc08f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 560)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x3dc0a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 640)) *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x3dc0a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 656)) *)
  w 0xa90237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc0ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 672)) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9402227;         (* arm_LDP X7 X8 X17 (Immediate_Offset (iword (&0))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc0af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 688)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9412a29;         (* arm_LDP X9 X10 X17 (Immediate_Offset (iword (&16))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x3dc0b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 704)) *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc0b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 720)) *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc0bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 736)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc0bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 752)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x3dc0d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 832)) *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x3dc0d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 848)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc0db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 864)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc0df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 880)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x3dc0e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 896)) *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x3dc0e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 912)) *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc0eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 928)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc0ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 944)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa90437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x3dc10390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1024)) *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc10791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1040)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc10b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1056)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc10f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1072)) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc11390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1088)) *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc11791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1104)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc11b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1120)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc11f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1136)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x3dc13390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1216)) *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc13791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1232)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc13b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1248)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x3dc13f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1264)) *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc14390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1280)) *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc14791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1296)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc14b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1312)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc14f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1328)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0xa90303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9400e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&0))) *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9410e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&16))) *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9420e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc16390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1408)) *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&48))) *)
  w 0x3dc16791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1424)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc16b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1440)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc16f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1456)) *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94b17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0x3dc17390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1472)) *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x3dc17791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1488)) *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x3dc17b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1504)) *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x3dc17f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1520)) *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x3dc19390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1600)) *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x3dc19791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1616)) *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0x3dc19b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1632)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0x3dc19f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1648)) *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc1a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1664)) *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x3dc1a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1680)) *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x3dc1ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1696)) *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x3dc1af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1712)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0xda9f33e2;         (* arm_CSETM X2 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x92607c43;         (* arm_AND X3 X2 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x925ff845;         (* arm_AND X5 X2 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9072fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x3dc1c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1792)) *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x3dc1c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1808)) *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x3dc1cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1824)) *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x3dc1cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1840)) *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0x3dc1d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1856)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0x3dc1d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1872)) *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x3dc1db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1888)) *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x3dc1df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1904)) *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x3dc1f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1984)) *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0x3dc1f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2000)) *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc1fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2016)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9402207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&0))) *)
  w 0x3dc1ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2032)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9412a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&16))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x3dc20390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2048)) *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc20791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2064)) *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc20b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2080)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc20f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2096)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x3dc22390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2176)) *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x3dc22791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2192)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc22b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2208)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc22f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2224)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x3dc23390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2240)) *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x3dc23791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2256)) *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc23b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2272)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc23f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2288)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc25390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2368)) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc25791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2384)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc25b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2400)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc25f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2416)) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc26390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2432)) *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc26791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2448)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc26b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2464)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc26f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2480)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x3dc28390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2560)) *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc28791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2576)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc28b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2592)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc28f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2608)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc29390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2624)) *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc29791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2640)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc29b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2656)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc29f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2672)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xa90503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc2b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2752)) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc2b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2768)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc2bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2784)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc2bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2800)) *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa9442207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9452a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&80))) *)
  w 0x3dc2c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2816)) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc2c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2832)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc2cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2848)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc2cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2864)) *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x3dc2e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2944)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc2e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2960)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc2eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2976)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc2ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2992)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x3dc2f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3008)) *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc2f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3024)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc2fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3040)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc2ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3056)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90a37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc31390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3136)) *)
  w 0xa90b03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc31791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3152)) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc31b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3168)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc31f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3184)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc32390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3200)) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc32791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3216)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc32b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3232)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc32f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3248)) *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9422207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9432a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&48))) *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc34390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3328)) *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc34791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3344)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc34b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3360)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc34f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3376)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x3dc35390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3392)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x3dc35791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3408)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc35b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3424)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc35f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3440)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x3dc37390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3520)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc37791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3536)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc37b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3552)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc37f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3568)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc38390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3584)) *)
  w 0xa90703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc38791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3600)) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc38b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3616)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x3dc38f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3632)) *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9492be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x3dc3a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3712)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc3a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3728)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc3ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3744)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc3af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3760)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc3b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3776)) *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc3b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3792)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x3dc3bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3808)) *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x3dc3bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3824)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x3dc3d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3904)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc3d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3920)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x3dc3db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3936)) *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x3dc3df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3952)) *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x3dc3e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3968)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x3dc3e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3984)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc3eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4000)) *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9440600;         (* arm_LDP X0 X1 X16 (Immediate_Offset (iword (&64))) *)
  w 0x3dc3ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4016)) *)
  w 0xa9450e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&80))) *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xaa030045;         (* arm_ORR X5 X2 X3 *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb1f009f;         (* arm_CMP X4 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa940362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa941362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa942362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&32))) *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0xa9491fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa943362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&48))) *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xd280002c;         (* arm_MOV X12 (rvalue (word 1)) *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xd2c0002d;         (* arm_MOVZ X13 (word 1) 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90005e0;         (* arm_STP X0 X1 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9010de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90215e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9031de6;         (* arm_STP X6 X7 X15 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90425e8;         (* arm_STP X8 X9 X15 (Immediate_Offset (iword (&64))) *)
  w 0xa9052dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&80))) *)
  w 0x910303ff;         (* arm_ADD SP SP (rvalue (word 192)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10303ff;         (* arm_SUB SP SP (rvalue (word 192)) *)
  w 0xaa0003ef;         (* arm_MOV X15 X0 *)
  w 0xaa0103f0;         (* arm_MOV X16 X1 *)
  w 0xaa0203f1;         (* arm_MOV X17 X2 *)
  w 0xa9440e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&64))) *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0xa9451604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&80))) *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x3dc01390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 64)) *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x3dc01791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 80)) *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x3dc01b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 96)) *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0x3dc01f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 112)) *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0x3dc02390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 128)) *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x3dc02791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 144)) *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x3dc02b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 160)) *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x3dc02f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 176)) *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x3dc04390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 256)) *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0x3dc04791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 272)) *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x3dc04b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 288)) *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0x3dc04f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 304)) *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0x3dc05390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 320)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc05791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 336)) *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0x3dc05b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 352)) *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc05f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 368)) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0x3dc07390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 448)) *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0x3dc07791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 464)) *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0x3dc07b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 480)) *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0x3dc07f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 496)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x3dc08390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 512)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x3dc08791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 528)) *)
  w 0xda9f33e2;         (* arm_CSETM X2 Condition_CS *)
  w 0x3dc08b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 544)) *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x3dc08f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 560)) *)
  w 0x92607c43;         (* arm_AND X3 X2 (rvalue (word 18446744069414584320)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x925ff845;         (* arm_AND X5 X2 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9441203;         (* arm_LDP X3 X4 X16 (Immediate_Offset (iword (&64))) *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0xa9422227;         (* arm_LDP X7 X8 X17 (Immediate_Offset (iword (&32))) *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9432a29;         (* arm_LDP X9 X10 X17 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc0a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 640)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc0a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 656)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc0ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 672)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc0af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 688)) *)
  w 0xa9451a05;         (* arm_LDP X5 X6 X16 (Immediate_Offset (iword (&80))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc0b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 704)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc0b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 720)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc0bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 736)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x3dc0bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 752)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc0d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 832)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc0d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 848)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc0db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 864)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc0df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 880)) *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc0e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 896)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc0e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 912)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc0eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 928)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc0ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 944)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x3dc10390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1024)) *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc10791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1040)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc10b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1056)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc10f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1072)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc11390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1088)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc11791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1104)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc11b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1120)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x3dc11f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1136)) *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc13390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1216)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc13791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1232)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc13b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1248)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x3dc13f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1264)) *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9402227;         (* arm_LDP X7 X8 X17 (Immediate_Offset (iword (&0))) *)
  w 0x3dc14390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1280)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc14791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1296)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc14b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1312)) *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x3dc14f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1328)) *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9412a29;         (* arm_LDP X9 X10 X17 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc16390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1408)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc16791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1424)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x3dc16b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1440)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc16f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1456)) *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc17390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1472)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc17791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1488)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc17b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1504)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc17f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1520)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc19390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1600)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc19791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1616)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x3dc19b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1632)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x3dc19f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1648)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc1a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1664)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc1a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1680)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x3dc1ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1696)) *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x3dc1af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1712)) *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc1c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1792)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc1c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1808)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x3dc1cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1824)) *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x3dc1cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1840)) *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc1d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1856)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc1d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1872)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc1db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1888)) *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc1df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1904)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc1f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1984)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc1f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2000)) *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x3dc1fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2016)) *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x3dc1ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2032)) *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc20390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2048)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc20791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2064)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc20b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2080)) *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x3dc20f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2096)) *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc22390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2176)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc22791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2192)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc22b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2208)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x3dc22f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2224)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc23390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2240)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc23791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2256)) *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x3dc23b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2272)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc23f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2288)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc25390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2368)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x3dc25791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2384)) *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x3dc25b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2400)) *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x3dc25f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2416)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc26390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2432)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc26791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2448)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x3dc26b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2464)) *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x3dc26f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2480)) *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc28390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2560)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc28791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2576)) *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x3dc28b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2592)) *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x3dc28f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2608)) *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc29390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2624)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x3dc29791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2640)) *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x3dc29b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2656)) *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x3dc29f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2672)) *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa90237ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90303ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9400e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0xa9410e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&16))) *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x3dc2b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2752)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc2b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2768)) *)
  w 0xa90b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc2bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2784)) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc2bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2800)) *)
  w 0xa9420e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&32))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9430e04;         (* arm_LDP X4 X3 X16 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc2c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2816)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x3dc2c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2832)) *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc2cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2848)) *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x3dc2cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2864)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0xa94b17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x3dc2e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2944)) *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x3dc2e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2960)) *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x3dc2eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2976)) *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0x3dc2ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2992)) *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0x3dc2f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3008)) *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x3dc2f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3024)) *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x3dc2fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3040)) *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x3dc2ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3056)) *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0x3dc31390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3136)) *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x3dc31791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3152)) *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0x3dc31b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3168)) *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0x3dc31f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3184)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0x3dc32390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3200)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc32791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3216)) *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0x3dc32b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3232)) *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0x3dc32f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3248)) *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x3dc34390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3328)) *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x3dc34791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3344)) *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x3dc34b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3360)) *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x3dc34f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3376)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f33e2;         (* arm_CSETM X2 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x92607c43;         (* arm_AND X3 X2 (rvalue (word 18446744069414584320)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x925ff845;         (* arm_AND X5 X2 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x3dc35390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3392)) *)
  w 0xa90627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc35791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3408)) *)
  w 0xa9072fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc35b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3424)) *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc35f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3440)) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b057c4b;         (* arm_MUL X11 X2 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc57c4c;         (* arm_UMULH X12 X2 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc47c47;         (* arm_UMULH X7 X2 X4 *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0x9b047c66;         (* arm_MUL X6 X3 X4 *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0x9bc47c67;         (* arm_UMULH X7 X3 X4 *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab06016b;         (* arm_ADDS X11 X11 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b057c8d;         (* arm_MUL X13 X4 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc57c8e;         (* arm_UMULH X14 X4 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba07018c;         (* arm_ADCS X12 X12 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b057c66;         (* arm_MUL X6 X3 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc57c67;         (* arm_UMULH X7 X3 X5 *)
  w 0x3dc37390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3520)) *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x3dc37791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3536)) *)
  w 0xab06018c;         (* arm_ADDS X12 X12 X6 *)
  w 0x3dc37b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3552)) *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0x3dc37f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3568)) *)
  w 0x9a1f01ce;         (* arm_ADC X14 X14 XZR *)
  w 0xab090129;         (* arm_ADDS X9 X9 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0a014a;         (* arm_ADCS X10 X10 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b016b;         (* arm_ADCS X11 X11 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0e01ce;         (* arm_ADCS X14 X14 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a9f37e7;         (* arm_CSET X7 Condition_CS *)
  w 0x3dc38390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3584)) *)
  w 0x9bc27c46;         (* arm_UMULH X6 X2 X2 *)
  w 0x3dc38791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3600)) *)
  w 0x9b027c48;         (* arm_MUL X8 X2 X2 *)
  w 0x3dc38b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3616)) *)
  w 0xab060129;         (* arm_ADDS X9 X9 X6 *)
  w 0x3dc38f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3632)) *)
  w 0x9b037c66;         (* arm_MUL X6 X3 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc37c66;         (* arm_UMULH X6 X3 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b047c86;         (* arm_MUL X6 X4 X4 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc47c86;         (* arm_UMULH X6 X4 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0x9b057ca6;         (* arm_MUL X6 X5 X5 *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0x9bc57ca6;         (* arm_UMULH X6 X5 X5 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0x9a0600e7;         (* arm_ADC X7 X7 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0x3dc3a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3712)) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0x3dc3a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3728)) *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0x3dc3ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3744)) *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0x3dc3af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3760)) *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0x3dc3b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3776)) *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0x3dc3b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3792)) *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0x3dc3bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3808)) *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc3bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3824)) *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0x3dc3d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3904)) *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0x3dc3d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3920)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0x3dc3db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3936)) *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0x3dc3df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3952)) *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc3e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3968)) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc3e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3984)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc3eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4000)) *)
  w 0xa9402207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&0))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc3ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4016)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9412a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x3dc40390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4096)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc40791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4112)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc40b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4128)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc40f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4144)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc41390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4160)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc41791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4176)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc41b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4192)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc41f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4208)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x3dc42390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4224)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x3dc42791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4240)) *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc42b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4256)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc42f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4272)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x3dc43390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4288)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc43791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4304)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc43b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4320)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc43f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4336)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc44390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4352)) *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc44791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4368)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc44b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4384)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc44f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4400)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x3dc45390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4416)) *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x3dc45791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4432)) *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc45b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4448)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc45f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4464)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x3dc46390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4480)) *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc46791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4496)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc46b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4512)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc46f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4528)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x3dc47390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4544)) *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc47791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4560)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc47b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4576)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc47f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4592)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x3dc48390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4608)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc48791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4624)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc48b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4640)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc48f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4656)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc49390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4672)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc49791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4688)) *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc49b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4704)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x3dc49f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4720)) *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc4a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4736)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc4a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4752)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc4ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4768)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc4af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4784)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc4b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4800)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc4b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4816)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc4bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4832)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x3dc4bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4848)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc4c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4864)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc4c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4880)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc4cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4896)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x3dc4cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4912)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x3dc4d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4928)) *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc4d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4944)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc4db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4960)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc4df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4976)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc4e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4992)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc4e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5008)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc4eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5024)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x3dc4ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5040)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc4f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5056)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc4f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5072)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc4fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5088)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x3dc4ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5104)) *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc50390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5120)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc50791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5136)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc50b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5152)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc50f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5168)) *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc51390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5184)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc51791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5200)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc51b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5216)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc51f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5232)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc52390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5248)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc52791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5264)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc52b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5280)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc52f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5296)) *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc53390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5312)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc53791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5328)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc53b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5344)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x3dc53f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5360)) *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90437ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90503ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc54390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5376)) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc54791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5392)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc54b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5408)) *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc54f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5424)) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc55390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5440)) *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x3dc55791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5456)) *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x3dc55b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5472)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x3dc55f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5488)) *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc56390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5504)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc56791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5520)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc56b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5536)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x3dc56f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5552)) *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc57390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5568)) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc57791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5584)) *)
  w 0xa9442207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&64))) *)
  w 0x3dc57b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5600)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc57f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5616)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9452a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc58390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5632)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc58791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5648)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc58b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5664)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc58f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5680)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x3dc59390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5696)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc59791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5712)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc59b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5728)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc59f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5744)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc5a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5760)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc5a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5776)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc5ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5792)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc5af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5808)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x3dc5b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5824)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc5b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5840)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc5bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5856)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc5bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5872)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x3dc5c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5888)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc5c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5904)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc5cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5920)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc5cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5936)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc5d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5952)) *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc5d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5968)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc5db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5984)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc5df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6000)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc5e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6016)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x3dc5e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6032)) *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc5eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6048)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc5ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6064)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x3dc5f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6080)) *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc5f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6096)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc5fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6112)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc5ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6128)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x3dc60390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6144)) *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc60791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6160)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc60b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6176)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc60f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6192)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x3dc61390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6208)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc61791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6224)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc61b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6240)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc61f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6256)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90a37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b03ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc62390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6272)) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc62791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6288)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc62b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6304)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc62f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6320)) *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x3dc63390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6336)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc63791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6352)) *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x3dc63b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6368)) *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x3dc63f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6384)) *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc64390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6400)) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc64791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6416)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc64b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6432)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc64f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6448)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc65390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6464)) *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc65791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6480)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc65b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6496)) *)
  w 0xa9422207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&32))) *)
  w 0x3dc65f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6512)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9432a09;         (* arm_LDP X9 X10 X16 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0x3dc66390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6528)) *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc66791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6544)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc66b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6560)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc66f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6576)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc67390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6592)) *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x3dc67791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6608)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc67b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6624)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc67f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6640)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x3dc68390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6656)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc68791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6672)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc68b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6688)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc68f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6704)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x3dc69390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6720)) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x3dc69791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6736)) *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc69b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6752)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc69f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6768)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc6a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6784)) *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc6a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6800)) *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc6ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6816)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc6af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6832)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x3dc6b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6848)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc6b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6864)) *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc6bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6880)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc6bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6896)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x3dc6c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6912)) *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc6c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6928)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x3dc6cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6944)) *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc6cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6960)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x3dc6d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6976)) *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc6d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6992)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc6db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7008)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc6df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7024)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc6e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7040)) *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x3dc6e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7056)) *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0x3dc6eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7072)) *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc6ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7088)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x3dc6f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7104)) *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x3dc6f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7120)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc6fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7136)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc6ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7152)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa90703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc70390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7168)) *)
  w 0xa94213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc70791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7184)) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc70b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7200)) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x3dc70f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7216)) *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9492be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x3dc71390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7232)) *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x3dc71791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7248)) *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0x3dc71b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7264)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc71f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7280)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c8b;         (* arm_MUL X11 X4 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c8b;         (* arm_MUL X11 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097c8b;         (* arm_MUL X11 X4 X9 *)
  w 0x3dc72390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7296)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x3dc72791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7312)) *)
  w 0x9b0a7c8b;         (* arm_MUL X11 X4 X10 *)
  w 0x3dc72b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7328)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc72f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7344)) *)
  w 0x9bca7c83;         (* arm_UMULH X3 X4 X10 *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc77c8b;         (* arm_UMULH X11 X4 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c8b;         (* arm_UMULH X11 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97c8b;         (* arm_UMULH X11 X4 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc73390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7360)) *)
  w 0x9a1f0063;         (* arm_ADC X3 X3 XZR *)
  w 0x3dc73791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7376)) *)
  w 0x9b077cab;         (* arm_MUL X11 X5 X7 *)
  w 0x3dc73b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7392)) *)
  w 0xab0b01ce;         (* arm_ADDS X14 X14 X11 *)
  w 0x3dc73f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7408)) *)
  w 0x9b087cab;         (* arm_MUL X11 X5 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b0a7cab;         (* arm_MUL X11 X5 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bca7ca4;         (* arm_UMULH X4 X5 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x3dc74390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7424)) *)
  w 0x9bc77cab;         (* arm_UMULH X11 X5 X7 *)
  w 0x3dc74791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7440)) *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x3dc74b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7456)) *)
  w 0x9bc87cab;         (* arm_UMULH X11 X5 X8 *)
  w 0x3dc74f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7472)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc97cab;         (* arm_UMULH X11 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077ccb;         (* arm_MUL X11 X6 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0000;         (* arm_ADDS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087ccb;         (* arm_MUL X11 X6 X8 *)
  w 0x3dc75390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7488)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x9b097ccb;         (* arm_MUL X11 X6 X9 *)
  w 0x3dc75791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7504)) *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc75b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7520)) *)
  w 0x9b0a7ccb;         (* arm_MUL X11 X6 X10 *)
  w 0x3dc75f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7536)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bca7cc5;         (* arm_UMULH X5 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x3dc76390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7552)) *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0x3dc76791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7568)) *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x3dc76b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7584)) *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0x3dc76f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7600)) *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0x3dc77390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7616)) *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0x3dc77791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7632)) *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0x3dc77b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7648)) *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0x3dc77f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7664)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0x3dc78390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7680)) *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x3dc78791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7696)) *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0x3dc78b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7712)) *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0x3dc78f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7728)) *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0x3dc79390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7744)) *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0x3dc79791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7760)) *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0x3dc79b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7776)) *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0x3dc79f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7792)) *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0x3dc7a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7808)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0x3dc7a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7824)) *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0x3dc7ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7840)) *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0x3dc7af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7856)) *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc7b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7872)) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc7b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7888)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc7bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7904)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc7bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7920)) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc7c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7936)) *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x3dc7c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7952)) *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x3dc7cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7968)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x3dc7cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7984)) *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9440600;         (* arm_LDP X0 X1 X16 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9450e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xaa030045;         (* arm_ORR X5 X2 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0x3dc7d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8000)) *)
  w 0xeb1f009f;         (* arm_CMP X4 XZR *)
  w 0x3dc7d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8016)) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc7db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8032)) *)
  w 0xa940362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&0))) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x3dc7df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8048)) *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa941362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa942362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&32))) *)
  w 0x3dc7e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8064)) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x3dc7e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8080)) *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0x3dc7eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8096)) *)
  w 0xa9491fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc7ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8112)) *)
  w 0xa943362c;         (* arm_LDP X12 X13 X17 (Immediate_Offset (iword (&48))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xd280002c;         (* arm_MOV X12 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2407fed;         (* arm_MOV X13 (rvalue (word 4294967295)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0x3dc7f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8128)) *)
  w 0xa94b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc7f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8144)) *)
  w 0xd2c0002d;         (* arm_MOVZ X13 (word 1) 32 *)
  w 0x3dc7fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8160)) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x3dc7ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8176)) *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90005e0;         (* arm_STP X0 X1 X15 (Immediate_Offset (iword (&0))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9010de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90215e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9031de6;         (* arm_STP X6 X7 X15 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90425e8;         (* arm_STP X8 X9 X15 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9052dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&80))) *)
  w 0x910303ff;         (* arm_ADD SP SP (rvalue (word 192)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10303ff;         (* arm_SUB SP SP (rvalue (word 192)) *)
  w 0xaa0003ef;         (* arm_MOV X15 X0 *)
  w 0xaa0103f0;         (* arm_MOV X16 X1 *)
  w 0xa9440e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&64))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa9451604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&80))) *)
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
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9420e02;         (* arm_LDP X2 X3 X16 (Immediate_Offset (iword (&32))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa9431604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&48))) *)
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
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90227e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9032fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9401a05;         (* arm_LDP X5 X6 X16 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412207;         (* arm_LDP X7 X8 X16 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9401604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&0))) *)
  w 0xa94027e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xab080084;         (* arm_ADDS X4 X4 X8 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xa9411e06;         (* arm_LDP X6 X7 X16 (Immediate_Offset (iword (&16))) *)
  w 0xa9412fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0a00c6;         (* arm_ADCS X6 X6 X10 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0xda9f33e2;         (* arm_CSETM X2 Condition_CS *)
  w 0xeb020084;         (* arm_SUBS X4 X4 X2 *)
  w 0x92607c43;         (* arm_AND X3 X2 (rvalue (word 18446744069414584320)) *)
  w 0xfa0300a5;         (* arm_SBCS X5 X5 X3 *)
  w 0x925ff841;         (* arm_AND X1 X2 (rvalue (word 18446744069414584319)) *)
  w 0xfa0200c6;         (* arm_SBCS X6 X6 X2 *)
  w 0xda0100e7;         (* arm_SBC X7 X7 X1 *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9051fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94413e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&64))) *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9472be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9451be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&80))) *)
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
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9421604;         (* arm_LDP X4 X5 X16 (Immediate_Offset (iword (&32))) *)
  w 0xa9442608;         (* arm_LDP X8 X9 X16 (Immediate_Offset (iword (&64))) *)
  w 0xab080084;         (* arm_ADDS X4 X4 X8 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xa9431e06;         (* arm_LDP X6 X7 X16 (Immediate_Offset (iword (&48))) *)
  w 0xa9452e0a;         (* arm_LDP X10 X11 X16 (Immediate_Offset (iword (&80))) *)
  w 0xba0a00c6;         (* arm_ADCS X6 X6 X10 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb1000488;         (* arm_ADDS X8 X4 (rvalue (word 1)) *)
  w 0xb2607fe9;         (* arm_MOV X9 (rvalue (word 18446744069414584320)) *)
  w 0xfa0900a9;         (* arm_SBCS X9 X5 X9 *)
  w 0xba1f00ca;         (* arm_ADCS X10 X6 XZR *)
  w 0x92c0002b;         (* arm_MOVN X11 (word 1) 32 *)
  w 0xfa0b00eb;         (* arm_SBCS X11 X7 X11 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8930a5;         (* arm_CSEL X5 X5 X9 Condition_CC *)
  w 0x9a8a30c6;         (* arm_CSEL X6 X6 X10 Condition_CC *)
  w 0x9a8b30e7;         (* arm_CSEL X7 X7 X11 Condition_CC *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9051fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9401203;         (* arm_LDP X3 X4 X16 (Immediate_Offset (iword (&0))) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa9411a05;         (* arm_LDP X5 X6 X16 (Immediate_Offset (iword (&16))) *)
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
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90837ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90903ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9460fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94717e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&112))) *)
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
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90a27e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b2fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9440fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94517e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&80))) *)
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
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90427e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9052fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&80))) *)
  w 0xd2800121;         (* arm_MOV X1 (rvalue (word 9)) *)
  w 0x92800002;         (* arm_MOVN X2 (word 0) 0 *)
  w 0xa94a2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb090049;         (* arm_SUBS X9 X2 X9 *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0xfa0a006a;         (* arm_SBCS X10 X3 X10 *)
  w 0xa94b33eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa0b004b;         (* arm_SBCS X11 X2 X11 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda0c008c;         (* arm_SBC X12 X4 X12 *)
  w 0x9b097c23;         (* arm_MUL X3 X1 X9 *)
  w 0x9b0a7c24;         (* arm_MUL X4 X1 X10 *)
  w 0x9b0b7c25;         (* arm_MUL X5 X1 X11 *)
  w 0x9b0c7c26;         (* arm_MUL X6 X1 X12 *)
  w 0x9bc97c29;         (* arm_UMULH X9 X1 X9 *)
  w 0x9bca7c2a;         (* arm_UMULH X10 X1 X10 *)
  w 0x9bcb7c2b;         (* arm_UMULH X11 X1 X11 *)
  w 0x9bcc7c27;         (* arm_UMULH X7 X1 X12 *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0b00c6;         (* arm_ADCS X6 X6 X11 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xd2800181;         (* arm_MOV X1 (rvalue (word 12)) *)
  w 0xa9482be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&128))) *)
  w 0x9b017d28;         (* arm_MUL X8 X9 X1 *)
  w 0x9bc17d29;         (* arm_UMULH X9 X9 X1 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9b017d48;         (* arm_MUL X8 X10 X1 *)
  w 0x9bc17d4a;         (* arm_UMULH X10 X10 X1 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xa94933eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b017d68;         (* arm_MUL X8 X11 X1 *)
  w 0x9bc17d6b;         (* arm_UMULH X11 X11 X1 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x9b017d88;         (* arm_MUL X8 X12 X1 *)
  w 0x9bc17d8c;         (* arm_UMULH X12 X12 X1 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0b00c6;         (* arm_ADCS X6 X6 X11 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x910004e7;         (* arm_ADD X7 X7 (rvalue (word 1)) *)
  w 0xd3607ce8;         (* arm_LSL X8 X7 32 *)
  w 0xcb070109;         (* arm_SUB X9 X8 X7 *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0x92607ce9;         (* arm_AND X9 X7 (rvalue (word 18446744069414584320)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x925ff8e8;         (* arm_AND X8 X7 (rvalue (word 18446744069414584319)) *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0xa90a13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&176))) *)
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
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0x9b037c49;         (* arm_MUL X9 X2 X3 *)
  w 0x9bc37c4a;         (* arm_UMULH X10 X2 X3 *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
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
  w 0xd3607d04;         (* arm_LSL X4 X8 32 *)
  w 0xd360fd05;         (* arm_LSR X5 X8 32 *)
  w 0xeb080082;         (* arm_SUBS X2 X4 X8 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020129;         (* arm_SUBS X9 X9 X2 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xd3607d24;         (* arm_LSL X4 X9 32 *)
  w 0xd360fd25;         (* arm_LSR X5 X9 32 *)
  w 0xeb090082;         (* arm_SUBS X2 X4 X9 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02014a;         (* arm_SUBS X10 X10 X2 *)
  w 0xfa03016b;         (* arm_SBCS X11 X11 X3 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0xda050129;         (* arm_SBC X9 X9 X5 *)
  w 0xd3607d44;         (* arm_LSL X4 X10 32 *)
  w 0xd360fd45;         (* arm_LSR X5 X10 32 *)
  w 0xeb0a0082;         (* arm_SUBS X2 X4 X10 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb02016b;         (* arm_SUBS X11 X11 X2 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xda05014a;         (* arm_SBC X10 X10 X5 *)
  w 0xd3607d64;         (* arm_LSL X4 X11 32 *)
  w 0xd360fd65;         (* arm_LSR X5 X11 32 *)
  w 0xeb0b0082;         (* arm_SUBS X2 X4 X11 *)
  w 0xda1f00a3;         (* arm_SBC X3 X5 XZR *)
  w 0xeb020108;         (* arm_SUBS X8 X8 X2 *)
  w 0xfa030129;         (* arm_SBCS X9 X9 X3 *)
  w 0xfa04014a;         (* arm_SBCS X10 X10 X4 *)
  w 0xda05016b;         (* arm_SBC X11 X11 X5 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba0e014a;         (* arm_ADCS X10 X10 X14 *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9a9f37e2;         (* arm_CSET X2 Condition_CS *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0x92c00025;         (* arm_MOVN X5 (word 1) 32 *)
  w 0xb100050c;         (* arm_ADDS X12 X8 (rvalue (word 1)) *)
  w 0xfa03012d;         (* arm_SBCS X13 X9 X3 *)
  w 0xba1f014e;         (* arm_ADCS X14 X10 XZR *)
  w 0xfa050167;         (* arm_SBCS X7 X11 X5 *)
  w 0xfa1f005f;         (* arm_SBCS XZR X2 XZR *)
  w 0x9a8c3108;         (* arm_CSEL X8 X8 X12 Condition_CC *)
  w 0x9a8d3129;         (* arm_CSEL X9 X9 X13 Condition_CC *)
  w 0x9a8e314a;         (* arm_CSEL X10 X10 X14 Condition_CC *)
  w 0x9a87316b;         (* arm_CSEL X11 X11 X7 Condition_CC *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012fea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94623e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b077c6c;         (* arm_MUL X12 X3 X7 *)
  w 0x9bc77c6d;         (* arm_UMULH X13 X3 X7 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0x9bc87c6e;         (* arm_UMULH X14 X3 X8 *)
  w 0xab0b01ad;         (* arm_ADDS X13 X13 X11 *)
  w 0xa9472be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b097c6b;         (* arm_MUL X11 X3 X9 *)
  w 0x9bc97c60;         (* arm_UMULH X0 X3 X9 *)
  w 0xba0b01ce;         (* arm_ADCS X14 X14 X11 *)
  w 0x9b0a7c6b;         (* arm_MUL X11 X3 X10 *)
  w 0x9bca7c61;         (* arm_UMULH X1 X3 X10 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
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
  w 0x9bc77ccb;         (* arm_UMULH X11 X6 X7 *)
  w 0xab0b0021;         (* arm_ADDS X1 X1 X11 *)
  w 0x9bc87ccb;         (* arm_UMULH X11 X6 X8 *)
  w 0xba0b0063;         (* arm_ADCS X3 X3 X11 *)
  w 0x9bc97ccb;         (* arm_UMULH X11 X6 X9 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xd3607d8b;         (* arm_LSL X11 X12 32 *)
  w 0xd360fd86;         (* arm_LSR X6 X12 32 *)
  w 0xeb0c0168;         (* arm_SUBS X8 X11 X12 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ad;         (* arm_SUBS X13 X13 X8 *)
  w 0xfa0701ce;         (* arm_SBCS X14 X14 X7 *)
  w 0xfa0b0000;         (* arm_SBCS X0 X0 X11 *)
  w 0xda06018c;         (* arm_SBC X12 X12 X6 *)
  w 0xd3607dab;         (* arm_LSL X11 X13 32 *)
  w 0xd360fda6;         (* arm_LSR X6 X13 32 *)
  w 0xeb0d0168;         (* arm_SUBS X8 X11 X13 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb0801ce;         (* arm_SUBS X14 X14 X8 *)
  w 0xfa070000;         (* arm_SBCS X0 X0 X7 *)
  w 0xfa0b018c;         (* arm_SBCS X12 X12 X11 *)
  w 0xda0601ad;         (* arm_SBC X13 X13 X6 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0xd360fdc6;         (* arm_LSR X6 X14 32 *)
  w 0xeb0e0168;         (* arm_SUBS X8 X11 X14 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb080000;         (* arm_SUBS X0 X0 X8 *)
  w 0xfa07018c;         (* arm_SBCS X12 X12 X7 *)
  w 0xfa0b01ad;         (* arm_SBCS X13 X13 X11 *)
  w 0xda0601ce;         (* arm_SBC X14 X14 X6 *)
  w 0xd3607c0b;         (* arm_LSL X11 X0 32 *)
  w 0xd360fc06;         (* arm_LSR X6 X0 32 *)
  w 0xeb000168;         (* arm_SUBS X8 X11 X0 *)
  w 0xda1f00c7;         (* arm_SBC X7 X6 XZR *)
  w 0xeb08018c;         (* arm_SUBS X12 X12 X8 *)
  w 0xfa0701ad;         (* arm_SBCS X13 X13 X7 *)
  w 0xfa0b01ce;         (* arm_SBCS X14 X14 X11 *)
  w 0xda060000;         (* arm_SBC X0 X0 X6 *)
  w 0xab01018c;         (* arm_ADDS X12 X12 X1 *)
  w 0xba0301ad;         (* arm_ADCS X13 X13 X3 *)
  w 0xba0401ce;         (* arm_ADCS X14 X14 X4 *)
  w 0xba050000;         (* arm_ADCS X0 X0 X5 *)
  w 0x9a9f37e8;         (* arm_CSET X8 Condition_CS *)
  w 0xb2607feb;         (* arm_MOV X11 (rvalue (word 18446744069414584320)) *)
  w 0x92c00026;         (* arm_MOVN X6 (word 1) 32 *)
  w 0xb1000581;         (* arm_ADDS X1 X12 (rvalue (word 1)) *)
  w 0xfa0b01a3;         (* arm_SBCS X3 X13 X11 *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xfa060005;         (* arm_SBCS X5 X0 X6 *)
  w 0xfa1f011f;         (* arm_SBCS XZR X8 XZR *)
  w 0x9a81318c;         (* arm_CSEL X12 X12 X1 Condition_CC *)
  w 0x9a8331ad;         (* arm_CSEL X13 X13 X3 Condition_CC *)
  w 0x9a8431ce;         (* arm_CSEL X14 X14 X4 Condition_CC *)
  w 0x9a853000;         (* arm_CSEL X0 X0 X5 Condition_CC *)
  w 0xa90637ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90703ee;         (* arm_STP X14 X0 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x92607c64;         (* arm_AND X4 X3 (rvalue (word 18446744069414584320)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba0300e7;         (* arm_ADCS X7 X7 X3 *)
  w 0x925ff864;         (* arm_AND X4 X3 (rvalue (word 18446744069414584319)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90419e5;         (* arm_STP X5 X6 X15 (Immediate_Offset (iword (&64))) *)
  w 0xa90521e7;         (* arm_STP X7 X8 X15 (Immediate_Offset (iword (&80))) *)
  w 0xa9480be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&128))) *)
  w 0xd37ef420;         (* arm_LSL X0 X1 2 *)
  w 0xa94a1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&160))) *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0x93c1f841;         (* arm_EXTR X1 X2 X1 62 *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xa94913e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0x93c2f862;         (* arm_EXTR X2 X3 X2 62 *)
  w 0xa94b1fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&176))) *)
  w 0xfa060042;         (* arm_SBCS X2 X2 X6 *)
  w 0x93c3f883;         (* arm_EXTR X3 X4 X3 62 *)
  w 0xfa070063;         (* arm_SBCS X3 X3 X7 *)
  w 0xd37efc84;         (* arm_LSR X4 X4 62 *)
  w 0xda1f0084;         (* arm_SBC X4 X4 XZR *)
  w 0x91000484;         (* arm_ADD X4 X4 (rvalue (word 1)) *)
  w 0xd3607c85;         (* arm_LSL X5 X4 32 *)
  w 0xcb0400a6;         (* arm_SUB X6 X5 X4 *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xab040000;         (* arm_ADDS X0 X0 X4 *)
  w 0x92607c86;         (* arm_AND X6 X4 (rvalue (word 18446744069414584320)) *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xba040042;         (* arm_ADCS X2 X2 X4 *)
  w 0x925ff885;         (* arm_AND X5 X4 (rvalue (word 18446744069414584319)) *)
  w 0x9a050063;         (* arm_ADC X3 X3 X5 *)
  w 0xa90005e0;         (* arm_STP X0 X1 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9010de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&16))) *)
  w 0xd2800101;         (* arm_MOV X1 (rvalue (word 8)) *)
  w 0x92800002;         (* arm_MOVN X2 (word 0) 0 *)
  w 0xa9402be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb090049;         (* arm_SUBS X9 X2 X9 *)
  w 0xb2607fe3;         (* arm_MOV X3 (rvalue (word 18446744069414584320)) *)
  w 0xfa0a006a;         (* arm_SBCS X10 X3 X10 *)
  w 0xa94133eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0b004b;         (* arm_SBCS X11 X2 X11 *)
  w 0x92c00024;         (* arm_MOVN X4 (word 1) 32 *)
  w 0xda0c008c;         (* arm_SBC X12 X4 X12 *)
  w 0xd37df123;         (* arm_LSL X3 X9 3 *)
  w 0x93c9f544;         (* arm_EXTR X4 X10 X9 61 *)
  w 0x93caf565;         (* arm_EXTR X5 X11 X10 61 *)
  w 0x93cbf586;         (* arm_EXTR X6 X12 X11 61 *)
  w 0xd37dfd87;         (* arm_LSR X7 X12 61 *)
  w 0xd2800061;         (* arm_MOV X1 (rvalue (word 3)) *)
  w 0xa9462be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0x9b017d28;         (* arm_MUL X8 X9 X1 *)
  w 0x9bc17d29;         (* arm_UMULH X9 X9 X1 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9b017d48;         (* arm_MUL X8 X10 X1 *)
  w 0x9bc17d4a;         (* arm_UMULH X10 X10 X1 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0xa94733eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0x9b017d68;         (* arm_MUL X8 X11 X1 *)
  w 0x9bc17d6b;         (* arm_UMULH X11 X11 X1 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x9b017d88;         (* arm_MUL X8 X12 X1 *)
  w 0x9bc17d8c;         (* arm_UMULH X12 X12 X1 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0b00c6;         (* arm_ADCS X6 X6 X11 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x910004e7;         (* arm_ADD X7 X7 (rvalue (word 1)) *)
  w 0xd3607ce8;         (* arm_LSL X8 X7 32 *)
  w 0xcb070109;         (* arm_SUB X9 X8 X7 *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xab070063;         (* arm_ADDS X3 X3 X7 *)
  w 0x92607ce9;         (* arm_AND X9 X7 (rvalue (word 18446744069414584320)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x925ff8e8;         (* arm_AND X8 X7 (rvalue (word 18446744069414584319)) *)
  w 0x9a0800c6;         (* arm_ADC X6 X6 X8 *)
  w 0xa90211e3;         (* arm_STP X3 X4 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa90319e5;         (* arm_STP X5 X6 X15 (Immediate_Offset (iword (&48))) *)
  w 0x910303ff;         (* arm_ADD SP SP (rvalue (word 192)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let sm2_montjscalarmulbase_alt_table_data =
  last sm2_montjscalarmulbase_alt_const_data_list;;

let SM2_MONTJSCALARMULBASE_ALT_EXEC =
  ARM_MK_EXEC_RULE sm2_montjscalarmulbase_alt_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed additions with the table scan interleaved:                      *)
(* Lsm2_montjscalarmulbase_alt_sm2_montjmixadd_scan64 and _scan128. Each is  *)
(* sm2_montjmixadd_alt with the 634 (64 entries) or 1274 (128 entries)       *)
(* instructions of a constant-time scan of a table row spread through it.    *)
(* Unlike sm2_montjmixadd_alt, it takes three pointers p3, p1, p2 in x0, x1, *)
(* x2 (p3 may be p1), the row in x28 and the scan index bf in v24 (with v23  *)
(* = 0 and v25 = 1 in each lane), and returns the selected entry in v0-v3.   *)
(* The scan instructions are described by sm2_hmb_scan_analyse and stepped   *)
(* by the scan-aware tactics of the utils file.                              *)
(* ------------------------------------------------------------------------- *)

let sm2_montjscalarmulbase_alt_mixadd_scan64_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/sm2/sm2_montjscalarmulbase_alt.o") in
  define_word_list "sm2_montjscalarmulbase_alt_mixadd_scan64_mc"
    (term_of_bytes (Bytes.sub text 0xbfc 0x1f5c));;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_EXEC =
  ARM_MK_EXEC_RULE sm2_montjscalarmulbase_alt_mixadd_scan64_mc;;

let sm2_montjscalarmulbase_alt_mixadd_scan128_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/sm2/sm2_montjscalarmulbase_alt.o") in
  define_word_list "sm2_montjscalarmulbase_alt_mixadd_scan128_mc"
    (term_of_bytes (Bytes.sub text 0x2b58 0x295c));;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_EXEC =
  ARM_MK_EXEC_RULE sm2_montjscalarmulbase_alt_mixadd_scan128_mc;;

let sm2_hmb_regs =
  {scan_acc = 0; scan_ld = 16; scan_mask = 22; scan_cnt = 23;
   scan_bf = 24; scan_one = 25};;

let sm2_hmb_mixadd_scan64 =
  sm2_hmb_scan_analyse sm2_hmb_regs "X28" 64
    sm2_montjscalarmulbase_alt_mixadd_scan64_mc
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_EXEC 634;;

let sm2_hmb_mixadd_scan128 =
  sm2_hmb_scan_analyse sm2_hmb_regs "X28" 128
    sm2_montjscalarmulbase_alt_mixadd_scan128_mc
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_EXEC 1274;;

(* ------------------------------------------------------------------------- *)
(* Local variables and the field operation templates with the scan state, as *)
(* in arm/proofs/sm2_montjmixadd_alt.ml.                                     *)
(* ------------------------------------------------------------------------- *)

let sm2_hmb_scan_lvs =
 ["x_1",[`X16`;`0`];
  "y_1",[`X16`;`32`];
  "z_1",[`X16`;`64`];
  "x_2",[`X17`;`0`];
  "y_2",[`X17`;`32`];
  "z_2",[`X17`;`64`];
  "x_3",[`X15`;`0`];
  "y_3",[`X15`;`32`];
  "z_3",[`X15`;`64`];
  "zp2",[`SP`;`0`];
  "ww",[`SP`;`0`];
  "resx",[`SP`;`0`];
  "yd",[`SP`;`32`];
  "y2a",[`SP`;`32`];
  "x2a",[`SP`;`64`];
  "zzx2",[`SP`;`64`];
  "zz",[`SP`;`96`];
  "t1",[`SP`;`96`];
  "t2",[`SP`;`128`];
  "zzx1",[`SP`;`128`];
  "resy",[`SP`;`128`];
  "xd",[`SP`;`160`];
  "resz",[`SP`;`160`]];;

let sm2_hmb_scan_qmaych =
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23]";;

(* The mc constant and the code length of a mixed addition with scan, as
   strings for the templates. *)

let sm2_hmb_scan_code sc =
  fst(dest_const(lhs(concl sc.scan_mc))),
  string_of_int(Array.length(snd sc.scan_exec)),
  string_of_int(64 * sc.scan_nent);;

let sm2_hmb_scan_montsqr_template sc p0 p1 =
  let mc,size,rsize = sm2_hmb_scan_code sc in
  parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,%s) (word_add (read p3 t) (word n3),32) /\\
    nonoverlapping (row:int64,%s) (word_add (read p3 t) (word n3),32)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc) %s /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X15 s = read X15 t /\\
              read X16 s = read X16 t /\\
              read X17 s = read X17 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\\s. read PC s = pcout /\\
              (a EXP 2 <= 2 EXP 256 * p_sm2
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                    8 * 4)) s =
                   (inverse_mod p_sm2 (2 EXP 256) * a EXP 2) MOD p_sm2) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (sm2_hmb_scan_state sc p0 "s")
  (sm2_hmb_scan_state sc p1 "s") sm2_hmb_scan_qmaych);;

let sm2_hmb_scan_amontsqr_template sc p0 p1 =
  let mc,size,rsize = sm2_hmb_scan_code sc in
  parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,%s) (word_add (read p3 t) (word n3),32) /\\
    nonoverlapping (row:int64,%s) (word_add (read p3 t) (word n3),32)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc) %s /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X15 s = read X15 t /\\
              read X16 s = read X16 t /\\
              read X17 s = read X17 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\\s. read PC s = pcout /\\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s
              < 2 EXP 256 /\\
              (read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s ==
               inverse_mod p_sm2 (2 EXP 256) * a EXP 2) (mod p_sm2) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (sm2_hmb_scan_state sc p0 "s")
  (sm2_hmb_scan_state sc p1 "s") sm2_hmb_scan_qmaych);;

let sm2_hmb_scan_montmul_template sc p0 p1 =
  let mc,size,rsize = sm2_hmb_scan_code sc in
  parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = b
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,%s) (word_add (read p3 t) (word n3),32) /\\
    nonoverlapping (row:int64,%s) (word_add (read p3 t) (word n3),32)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc) %s /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X15 s = read X15 t /\\
              read X16 s = read X16 t /\\
              read X17 s = read X17 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b)
         (\\s. read PC s = pcout /\\
              (a * b <= 2 EXP 256 * p_sm2
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 4)) s =
                   (inverse_mod p_sm2 (2 EXP 256) * a * b) MOD p_sm2) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (sm2_hmb_scan_state sc p0 "s")
  (sm2_hmb_scan_state sc p1 "s") sm2_hmb_scan_qmaych);;

let sm2_hmb_scan_sub_template sc p0 p1 =
  let mc,size,rsize = sm2_hmb_scan_code sc in
  parse_term (sprintf
 "!(t:armstate) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    aligned 16 (read SP t) /\\
    nonoverlapping (word pc,%s) (word_add (read p3 t) (word n3),32) /\\
    nonoverlapping (row:int64,%s) (word_add (read p3 t) (word n3),32)
    ==> ensures arm
         (\\s. aligned_bytes_loaded s (word pc) %s /\\
              read PC s = pcin /\\
              read SP s = read SP t /\\
              read X15 s = read X15 t /\\
              read X16 s = read X16 t /\\
              read X17 s = read X17 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
         (\\s. read PC s = pcout /\\
              (m < p_sm2 /\\ n < p_sm2
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 4)) s) = (&m - &n) rem &p_sm2) /\\
              %s)
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (sm2_hmb_scan_state sc p0 "s")
  (sm2_hmb_scan_state sc p1 "s") sm2_hmb_scan_qmaych);;

(* ------------------------------------------------------------------------- *)
(* The core tactics of the field operations of                               *)
(* arm/proofs/sm2_montjmixadd_alt.ml, stepping with the scan instructions,   *)
(* and the local field operation tactics.                                    *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_SCAN_MONTSQR_ALT_TAC sc =

  (*** Globalize the a EXP 2 <= 2 EXP 256 * p_sm2  assumption ***)

  ASM_CASES_TAC `a EXP 2 <= 2 EXP 256 * p_sm2` THENL
   [ASM_REWRITE_TAC[]; SM2_HMB_SCAN_SIM_TAC sc (1--95)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate the core pre-reduced result accumulation ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (1--82) (1--82) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COND_SWAP; GSYM WORD_BITVAL]) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s78; sum_s79; sum_s80; sum_s81; word(bitval carry_s81)]` THEN
  SUBGOAL_THEN
   `t < 2 * p_sm2 /\ (2 EXP 256 * t == a EXP 2) (mod p_sm2)`
  STRIP_ASSUME_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST
     (STRIP_ASSUME_TAC o end_itlist CONJ o SM2_HMB_SCAN_DECARRY_RULE) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 256 * p
         ==> 2 EXP 256 * t < ab + 2 EXP 256 * p ==> t < 2 * p`)) THEN
      MAP_EVERY EXPAND_TAC ["a"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[p_sm2; REAL_ARITH `a:real < b + c <=> a - b < c`] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
      REWRITE_TAC[REAL_CONGRUENCE; p_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MAP_EVERY EXPAND_TAC ["a"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (85--89) (83--95) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_sm2` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a EXP 2) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a EXP 2) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_sm2] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t < p_sm2 then &t:real else &t - &p_sm2`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s89 <=> t < p_sm2` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_sm2; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      SM2_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_sm2] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    SM2_HMB_SCAN_DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let SM2_HMB_SCAN_MONTMUL_ALT_TAC sc =

  (*** Globalize the a * b <= 2 EXP 256 * p_sm2  assumption ***)

  ASM_CASES_TAC `a * b <= 2 EXP 256 * p_sm2` THENL
   [ASM_REWRITE_TAC[]; SM2_HMB_SCAN_SIM_TAC sc (1--117)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate the core pre-reduced result accumulation ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (1--104) (1--104) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64]) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s100; sum_s101; sum_s102; sum_s103;
           word(bitval carry_s103)]` THEN
  SUBGOAL_THEN
   `t < 2 * p_sm2 /\ (2 EXP 256 * t == a * b) (mod p_sm2)`
  STRIP_ASSUME_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST
     (STRIP_ASSUME_TAC o end_itlist CONJ o SM2_HMB_SCAN_DECARRY_RULE) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 256 * p
         ==> 2 EXP 256 * t < ab + 2 EXP 256 * p ==> t < 2 * p`)) THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[p_sm2; REAL_ARITH `a:real < b + c <=> a - b < c`] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
      REWRITE_TAC[REAL_CONGRUENCE; p_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (107--111) (105--117) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_sm2` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_sm2] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t < p_sm2 then &t:real else &t - &p_sm2`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    REWRITE_TAC[p_sm2] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s111 <=> t < p_sm2` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_sm2; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      SM2_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_sm2] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    SM2_HMB_SCAN_DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let SM2_HMB_SCAN_SUB_ALT_TAC sc =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (1--8) (1--8) THEN

  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      SM2_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  SM2_HMB_SCAN_STEPS_TAC sc [9] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  SM2_HMB_SCAN_ACCSTEPS_TAC sc (10--17) (10--17) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s17" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 256` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_sm2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_sm2`; `n < p_sm2`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_sm2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    SM2_HMB_SCAN_DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_sm2] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

let SM2_HMB_SCAN_AMONTSQR_ALT_TAC sc =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Simulate the core pre-reduced result accumulation ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (1--82) (1--82) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COND_SWAP; GSYM WORD_BITVAL]) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
          [sum_s78; sum_s79; sum_s80; sum_s81; word(bitval carry_s81)]` THEN
  SUBGOAL_THEN
   `t < 2 EXP 256 + p_sm2 /\ (2 EXP 256 * t == a EXP 2) (mod p_sm2)`
  STRIP_ASSUME_TAC THENL
   [ACCUMULATOR_POP_ASSUM_LIST
     (STRIP_ASSUME_TAC o end_itlist CONJ o SM2_HMB_SCAN_DECARRY_RULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
       `2 EXP 256 * t <= (2 EXP 256 - 1) EXP 2 + (2 EXP 256 - 1) * p
        ==> t < 2 EXP 256 + p`) THEN
      REWRITE_TAC[p_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MAP_EVERY EXPAND_TAC ["a"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[p_sm2; REAL_ARITH `a:real < b + c <=> a - b < c`] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
      REWRITE_TAC[REAL_CONGRUENCE; p_sm2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MAP_EVERY EXPAND_TAC ["a"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Final correction stage ***)

  SM2_HMB_SCAN_ACCSTEPS_TAC sc (85--89) (83--90) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == ab) (mod p)
        ==> (e * i == 1) (mod p) /\ (s == t) (mod p)
            ==> (s == i * ab) (mod p)`)) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p_sm2] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `carry_s81 <=> 2 EXP 256 <= t` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `256` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_sm2; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
    ABBREV_TAC `b <=> 2 EXP 256 <= t`] THEN
  MATCH_MP_TAC(NUMBER_RULE `!b:num. x + b * p = y ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `bitval b` THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a + b:real = c <=> c - b = a`] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN CONJ_TAC THENL
   [EXPAND_TAC "b" THEN UNDISCH_TAC `t < 2 EXP 256 + p_sm2` THEN
    REWRITE_TAC[bitval; p_sm2; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  CONJ_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST (MP_TAC o end_itlist CONJ o
    SM2_HMB_SCAN_DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES; p_sm2] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REAL_INTEGER_TAC;;

let LOCAL_MONTSQR_SCAN_TAC sc =
  SM2_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc sm2_hmb_scan_lvs 95
    (sm2_hmb_scan_montsqr_template sc)
    (SM2_HMB_SCAN_CORE_PREP_TAC THEN SM2_HMB_SCAN_MONTSQR_ALT_TAC sc);;

let LOCAL_AMONTSQR_SCAN_TAC sc =
  SM2_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc sm2_hmb_scan_lvs 90
    (sm2_hmb_scan_amontsqr_template sc)
    (SM2_HMB_SCAN_CORE_PREP_TAC THEN SM2_HMB_SCAN_AMONTSQR_ALT_TAC sc);;

let LOCAL_MONTMUL_SCAN_TAC sc =
  SM2_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc sm2_hmb_scan_lvs 117
    (sm2_hmb_scan_montmul_template sc)
    (SM2_HMB_SCAN_CORE_PREP_TAC THEN SM2_HMB_SCAN_MONTMUL_ALT_TAC sc);;

let LOCAL_SUB_SCAN_TAC sc =
  SM2_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc sm2_hmb_scan_lvs 17
    (sm2_hmb_scan_sub_template sc)
    (SM2_HMB_SCAN_CORE_PREP_TAC THEN SM2_HMB_SCAN_SUB_ALT_TAC sc);;

(* The proof of the mixed addition with scan sc of a row of nrow bytes. *)

let SM2_HMB_MIXADD_SCAN_ALT_TAC sc nrow =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `row:int64`; `bf:int64`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ;
              bignum_pair_from_memory; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC (subst [mk_small_numeral nrow,`n:num`]
   `tt = read (memory :> bytes(row,n)) s0`) THEN

  LOCAL_AMONTSQR_SCAN_TAC sc 3 ["zp2";"z_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_AMONTSQR_SCAN_TAC sc 0 ["zz";"xd"] THEN
  LOCAL_MONTSQR_SCAN_TAC sc 0 ["ww";"yd"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["zzx1";"zz";"x_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["zzx2";"zz";"x2a"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["resx";"ww";"zzx1"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["t1";"zzx2";"zzx1"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["resz";"xd";"z_1"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["resx";"resx";"zzx2"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["t2";"zzx1";"resx"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["t1";"t1";"y_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["t2";"yd";"t2"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 64),8 * 4)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 4)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 32),8 * 4)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (stackpointer,8 * 4)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 128),8 * 4)) s21` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 160),8 * 4)) s21` THEN
  SM2_HMB_SCAN_STEPS_TAC sc (22--58) THEN
  SM2_HMB_SCAN_SEL_TO_ENTRY_TAC sc THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s58" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`val(b:int64) <= n`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_sm2; represents2_sm2; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_sm2] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_sm2]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3]` BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_sm2] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p_sm2] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_sm2; GSYM(NUM_REDUCE_CONV `2 EXP 256`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_sm2] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[SM2_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_sm2 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_sm2 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_sm2 (2 EXP 256) * z1`;
    `x2d = inverse_mod p_sm2 (2 EXP 256) * x2`;
    `y2d = inverse_mod p_sm2 (2 EXP 256) * y2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_sm2]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_sm2_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; ccsm2;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_sm2 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_sm2] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_sm2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,192))
            [(word pc,0x1f5c); (p1,96); (p2,64); (p3,96); (row,4096)] /\
        nonoverlapping (p3,96) (word pc,0x1f5c) /\
        nonoverlapping (p3,96) (row,4096) /\
        val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    sm2_montjscalarmulbase_alt_mixadd_scan64_mc /\
                  read PC s = word(pc + 0x4) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_pair_from_memory (p2,4) s = t2)
             (\s. read PC s = word (pc + 0x1f54) /\
                  (!P1 P2. represents_sm2 P1 t1 /\
                           represents2_sm2 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_sm2
                                (group_mul sm2_group P1 P2)
                                (bignum_triple_from_memory(p3,4) s)) /\
                  read Q0 s = sm2_hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = sm2_hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = sm2_hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = sm2_hmb_sel_entry row (val bf) 3 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(stackpointer,192)])`,
  SM2_HMB_MIXADD_SCAN_ALT_TAC sm2_hmb_mixadd_scan64 4096);;

(* ------------------------------------------------------------------------- *)
(* The subroutine forms of the mixed additions with scan, with the stack     *)
(* frame. (Named ..._SUBROUTINE_LEMMA rather than ..._SUBROUTINE_CORRECT     *)
(* since they are local subroutines, not specifications.)                    *)
(* ------------------------------------------------------------------------- *)

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 192),192))
          [(word pc,0x1f5c); (p1,96); (p2,64); (p3,96); (row,4096)] /\
      nonoverlapping (p3,96) (word pc,0x1f5c) /\
      nonoverlapping (p3,96) (row,4096) /\
      val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  sm2_montjscalarmulbase_alt_mixadd_scan64_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\
                read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,4) s = t1 /\
                bignum_pair_from_memory (p2,4) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_sm2 P1 t1 /\
                         represents2_sm2 P2 t2 /\ ~(P1 = P2)
                         ==> represents_sm2 (group_mul sm2_group P1 P2)
                               (bignum_triple_from_memory(p3,4) s)) /\
                read Q0 s = sm2_hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = sm2_hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = sm2_hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = sm2_hmb_sel_entry row (val bf) 3 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,96);
                       memory :> bytes(word_sub stackpointer (word 192),192)])`,
  REWRITE_TAC[sm2_hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_EXEC
   (REWRITE_RULE[sm2_hmb_sel_entry]
     SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_CORRECT)
   `[]` 192);;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,192))
            [(word pc,0x295c); (p1,96); (p2,64); (p3,96); (row,8192)] /\
        nonoverlapping (p3,96) (word pc,0x295c) /\
        nonoverlapping (p3,96) (row,8192) /\
        val bf <= 128
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    sm2_montjscalarmulbase_alt_mixadd_scan128_mc /\
                  read PC s = word(pc + 0x4) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_pair_from_memory (p2,4) s = t2)
             (\s. read PC s = word (pc + 0x2954) /\
                  (!P1 P2. represents_sm2 P1 t1 /\
                           represents2_sm2 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_sm2
                                (group_mul sm2_group P1 P2)
                                (bignum_triple_from_memory(p3,4) s)) /\
                  read Q0 s = sm2_hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = sm2_hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = sm2_hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = sm2_hmb_sel_entry row (val bf) 3 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(stackpointer,192)])`,
  SM2_HMB_MIXADD_SCAN_ALT_TAC sm2_hmb_mixadd_scan128 8192);;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 192),192))
          [(word pc,0x295c); (p1,96); (p2,64); (p3,96); (row,8192)] /\
      nonoverlapping (p3,96) (word pc,0x295c) /\
      nonoverlapping (p3,96) (row,8192) /\
      val bf <= 128
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  sm2_montjscalarmulbase_alt_mixadd_scan128_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\
                read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,4) s = t1 /\
                bignum_pair_from_memory (p2,4) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_sm2 P1 t1 /\
                         represents2_sm2 P2 t2 /\ ~(P1 = P2)
                         ==> represents_sm2 (group_mul sm2_group P1 P2)
                               (bignum_triple_from_memory(p3,4) s)) /\
                read Q0 s = sm2_hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = sm2_hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = sm2_hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = sm2_hmb_sel_entry row (val bf) 3 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,96);
                       memory :> bytes(word_sub stackpointer (word 192),192)])`,
  REWRITE_TAC[sm2_hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_EXEC
   (REWRITE_RULE[sm2_hmb_sel_entry]
     SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_CORRECT)
   `[]` 192);;

(* ------------------------------------------------------------------------- *)
(* The straight-line pieces of the main code and the two scan loops, by the  *)
(* proofs of the shared utils file.                                          *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_PREP_A = SM2_HMB_PREP_A_PROVE SM2_MONTJSCALARMULBASE_ALT_EXEC;;
let SM2_HMB_PREP_B = SM2_HMB_PREP_B_PROVE SM2_MONTJSCALARMULBASE_ALT_EXEC;;
let SM2_HMB_DIGITS = SM2_HMB_DIGITS_PROVE SM2_MONTJSCALARMULBASE_ALT_EXEC;;
let SM2_HMB_SEL_TOP =
  SM2_HMB_SEL_PROVE sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0x878 128;;
let SM2_HMB_SEL_ROW7 =
  SM2_HMB_SEL_PROVE sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0x928 64;;
let SM2_HMB_STOREENTRY_ACC = SM2_HMB_STOREENTRY_PROVE
  sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0x8a4 0 `X2`;;
let SM2_HMB_STOREENTRY_ROW7 = SM2_HMB_STOREENTRY_PROVE
  sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0x954 96 `X2`;;
let SM2_HMB_STOREENTRY_HEAD = SM2_HMB_STOREENTRY_PROVE
  sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0x9ac 96 `X29`;;
let SM2_HMB_STOREENTRY_OUTER = SM2_HMB_STOREENTRY_RULE
 (SM2_HMB_STOREENTRY_PROVE
   sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0xa24 96 `X29`);;
let SM2_HMB_STOREENTRY_INNER = SM2_HMB_STOREENTRY_RULE
 (SM2_HMB_STOREENTRY_PROVE
   sm2_hmb_regs SM2_MONTJSCALARMULBASE_ALT_EXEC 0xa94 96 `X29`);;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 8, 128 entries), the rows for   *)
(* the blocks 7, ..., 0 (64 entries each) and -G.                            *)
(* ------------------------------------------------------------------------- *)

let SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab sm2_montjscalarmulbase_alt_table_data <=>
   read (memory :> bytes(tab,41024)) s =
   num_of_bytelist sm2_montjscalarmulbase_alt_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` sm2_montjscalarmulbase_alt_table_data)]);;

let SM2_MONTJSCALARMULBASE_ALT_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,41024)) s =
   num_of_bytelist sm2_montjscalarmulbase_alt_table_data
   ==> (!idx. idx < 128
              ==> represents2_sm2
                   (group_zpow sm2_group g_sm2 (sm2_hmb_entry 8 idx))
                   (bignum_from_memory (word_add wpc (word(64 * idx)),4) s,
                    bignum_from_memory
                     (word_add wpc (word(64 * idx + 32)),4) s)) /\
       (!r. r < 8
            ==> !idx. idx < 64
                      ==> represents2_sm2
                           (group_zpow sm2_group g_sm2
                             (sm2_hmb_entry (7 - r) idx))
                           (bignum_from_memory
                             (word_add (word_add wpc (word(8192 + 4096 * r)))
                                       (word(64 * idx)),4) s,
                            bignum_from_memory
                             (word_add (word_add wpc (word(8192 + 4096 * r)))
                                       (word(64 * idx + 32)),4) s)) /\
       represents2_sm2 (group_zpow sm2_group g_sm2 (-- &1))
        (bignum_from_memory (word_add wpc (word 40960),4) s,
         bignum_from_memory (word_add wpc (word 40992),4) s)`,
  SM2_HMB_TABLE_TAC SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA
    sm2_montjscalarmulbase_alt_table_data
    (sm2_hmb_entry_represents2_thms()));;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks, the local subroutine calls and the stack frame in  *)
(* the main proof.                                                           *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_STORE_TAC =
  SM2_HMB_STORE_ENTRY_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
   SM2_MONTJSCALARMULBASE_ALT_TABLE_LEMMA represents2_sm2 192;;

let sm2_hmb_jdouble_offset = 0x54b4
and sm2_hmb_mixadd_scan64_offset = 0xbfc
and sm2_hmb_mixadd_scan128_offset = 0x2b58;;

let sm2_hmb_mc = SPECL [`pc:num`; `tables:num`] sm2_montjscalarmulbase_alt_mc;;

let SM2_HMB_JDOUBLE_LEMMA = prove
 (`!p3 p1 t1 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 192),192))
            [(word pc,0x1090); (p1,96); (p3,96)] /\
        nonoverlapping (p3,96) (word pc,0x1090)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) sm2_montjdouble_alt_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1] s /\
                  bignum_triple_from_memory (p1,4) s = t1)
             (\s. read PC s = returnaddress /\
                  !P. represents_sm2 P t1
                      ==> represents_sm2 (group_mul sm2_group P P)
                            (bignum_triple_from_memory(p3,4) s))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(word_sub stackpointer (word 192),192)])`,
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJDOUBLE_ALT_EXEC
   SM2_MONTJDOUBLE_ALT_CORRECT `[]` 192);;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory] SM2_HMB_JDOUBLE_LEMMA) in
  ARM_SUBROUTINE_SIM_TAC
   (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,sm2_hmb_jdouble_offset,
    sm2_montjdouble_alt_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 64),8 * 4)) s`;
   mk_binop `(+):num->num->num` `pc:num`
            (mk_small_numeral sm2_hmb_jdouble_offset);
   `read SP s`; `read X30 s`];;

(* The mixed additions and scans; bf is the scan index, a term without s,
   or the fixed index 1 (LOCAL_MIXADD_SCAN1_TAC). *)

let sm2_hmb_mixadd_scan_sim_th th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
  (REWRITE_RULE[sm2_hmb_sel_entry; bignum_triple_from_memory;
                bignum_pair_from_memory; SM2_HMB_DUP1] th);;

let sm2_hmb_mixadd_scan_args bf offset =
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 64),8 * 4)) s`;
   `read X2 s`;
   `read(memory :> bytes(read X2 s,8 * 4)) s,
    read(memory :> bytes(word_add (read X2 s) (word 32),8 * 4)) s`;
   `read X28 s`] @ bf @
  [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral offset);
   `read SP s`; `read X30 s`];;

let LOCAL_MIXADD_SCAN64_TAC =
  let th = sm2_hmb_mixadd_scan_sim_th
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SUBROUTINE_LEMMA in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,
      sm2_hmb_mixadd_scan64_offset,
      sm2_montjscalarmulbase_alt_mixadd_scan64_mc,th)
     (sm2_hmb_mixadd_scan_args [bf] sm2_hmb_mixadd_scan64_offset);;

let LOCAL_MIXADD_SCAN128_TAC =
  let th = sm2_hmb_mixadd_scan_sim_th
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SUBROUTINE_LEMMA in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,
      sm2_hmb_mixadd_scan128_offset,
      sm2_montjscalarmulbase_alt_mixadd_scan128_mc,th)
     (sm2_hmb_mixadd_scan_args [bf] sm2_hmb_mixadd_scan128_offset);;

let LOCAL_MIXADD_SCAN1_TAC =
  let th0 = SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SUBROUTINE_LEMMA in
  let vs = fst(strip_forall(concl th0)) in
  let vs' = filter (fun v -> fst(dest_var v) <> "bf") vs in
  let th1 = GENL vs'
    (SPECL (map (fun v -> if fst(dest_var v) = "bf" then `word 1:int64` else v)
                vs) th0) in
  let th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[sm2_hmb_sel_entry; bignum_triple_from_memory;
                  bignum_pair_from_memory; SM2_HMB_DUP1; VAL_WORD_1;
                  ARITH_RULE `1 <= 64`] th1) in
  ARM_SUBROUTINE_SIM_TAC
   (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,
    sm2_hmb_mixadd_scan64_offset,
    sm2_montjscalarmulbase_alt_mixadd_scan64_mc,th)
   (sm2_hmb_mixadd_scan_args [] sm2_hmb_mixadd_scan64_offset);;

(* ------------------------------------------------------------------------- *)
(* The stack frame of the main body, whose stack pointer is stackpointer +   *)
(* 192: acc (XA, YA, ZA), tabent (XT, YT), fixup (XB, YB, ZB) and the        *)
(* digits, at the offsets 0, 96, 160 and 256 from it as in the code.         *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_DIGITS_READ_SP = SPEC `448` SM2_HMB_DIGITS_READ_OFFSET;;

let SM2_HMB_ABBREV_ACC_TAB_TAC =
  SM2_HMB_ABBREV_STACK_TAC "s0"
   [("XA",192); ("YA",224); ("ZA",256); ("XT",288); ("YT",320)];;

let SM2_HMB_ABBREV_ACC_TAC sname suffix =
  SM2_HMB_ABBREV_STACK_TAC sname
   (map (fun (v,ofs) -> v ^ suffix,ofs)
        [("XA",192); ("YA",224); ("ZA",256)]);;

let SM2_HMB_ABBREV_ACCB_TAC sname =
  SM2_HMB_ABBREV_STACK_TAC sname [("XB",352); ("YB",384); ("ZB",416)];;
(* ------------------------------------------------------------------------- *)
(* The inner loop over the blocks 7, ..., 1 at position i: the additions of  *)
(* d(7,i), ..., d(1,i) with the scans for d(6,i), ..., d(0,i), then the      *)
(* addition of d(0,i) with the scan of the top row for the next position.    *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1040))
         [(word pc,0x6544); (word tables,41024)] /\
     2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (sm2_montjscalarmulbase_alt_mc pc tables) /\
               read PC s = word(pc + 0xa70) /\
               read SP s = word_add stackpointer (word 192) /\
               read X19 s = word tables /\
               read X28 s = word_add (word tables) (word 8192) /\
               read X22 s =
               word_add stackpointer (word(448 + 16 * (9 * (3 - i) + 2))) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 448),592)) s =
               sm2_hmb_digits u /\
               read (memory :> bytes(word tables,41024)) s =
               num_of_bytelist sm2_montjscalarmulbase_alt_table_data /\
               represents_sm2
                (group_zpow sm2_group g_sm2 (sm2_hmb_acc u i 8))
                (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s) /\
               represents2_sm2
                (group_zpow sm2_group g_sm2 (sm2_hmb_comb u 7 i))
                (read (memory :> bytes(word_add stackpointer (word 288),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 320),8 * 4)) s))
          (\s. read PC s = word(pc + 0xb08) /\
               read X28 s = word tables /\
               read X22 s =
               word_add stackpointer (word(448 + 16 * (9 * (4 - i) + 1))) /\
               read X29 s = sm2_hmb_pmask u (9 * (4 - i)) /\
               read Q0 s = sm2_hmb_sel_entry (word tables)
                             (val(sm2_hmb_pbf u (9 * (4 - i)))) 0 s /\
               read Q1 s = sm2_hmb_sel_entry (word tables)
                             (val(sm2_hmb_pbf u (9 * (4 - i)))) 1 s /\
               read Q2 s = sm2_hmb_sel_entry (word tables)
                             (val(sm2_hmb_pbf u (9 * (4 - i)))) 2 s /\
               read Q3 s = sm2_hmb_sel_entry (word tables)
                             (val(sm2_hmb_pbf u (9 * (4 - i)))) 3 s /\
               read Q25 s = word_duplicate (word 1:int64) /\
               represents_sm2
                (group_zpow sm2_group g_sm2 (sm2_hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,352)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `7` `pc + 0xa74` `pc + 0xae4`
   `\t s. (read SP s = word_add stackpointer (word 192) /\
           read X19 s = word tables /\
           read X28 s = word_add (word tables) (word(8192 + 4096 * t)) /\
           read X22 s =
           word_add stackpointer (word(448 + 16 * (9 * (3 - i) + 2 + t))) /\
           read X23 s = word(7 - t) /\
           read Q25 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 448),592)) s =
           sm2_hmb_digits u /\
           read (memory :> bytes(word tables,41024)) s =
           num_of_bytelist sm2_montjscalarmulbase_alt_table_data /\
           represents_sm2
            (group_zpow sm2_group g_sm2 (sm2_hmb_acc u i (8 - t)))
            (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s) /\
           represents2_sm2
            (group_zpow sm2_group g_sm2 (sm2_hmb_comb u (7 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 288),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 320),8 * 4)) s)) /\
          (read ZF s <=> t = 7)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SM2_HMB_DUP1]) THEN
    SM2_HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `9 * (3 - i) + 2 + t`] SM2_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`u:num`; `i:num`; `t:num`] SM2_HMB_PAIR_INNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ABBREV_TAC `bf:int64 = word(sm2_hmb_idx u (6 - t) i + 1)` THEN
    ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--8) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (8192 + 4096 * t)))
               (word 4096):int64 =
      word_add (word tables) (word(8192 + 4096 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (448 + 16 * (9 * (3 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(448 + 16 * (9 * (3 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [CONJ_TAC THEN SM2_HMB_PTR_EQ_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM SM2_HMB_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `6 - t`; `i:num`] SM2_HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[ARITH_RULE `6 - t < 8`] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN64_TAC `bf:int64` 9 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    SM2_HMB_STORE_TAC SM2_HMB_STOREENTRY_INNER "s9" `u:num`
      (`6 - t`,`i:num`) (Some `t + 1`) THEN
    ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (11--11) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word (7 - t)) (word 1):int64 = word(6 - t)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `7 - t = (6 - t) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[SM2_HMB_DUP1] THEN
    SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `6 - t < 2 EXP 64`] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
     [MATCH_MP_TAC SM2_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]] THEN
    SM2_HMB_MIXADD_RESULT_TAC
     `group_zpow sm2_group g_sm2 (sm2_hmb_acc u i (8 - t))`
     `group_zpow sm2_group g_sm2 (sm2_hmb_comb u (7 - t) i)`
     (SPECL [`u:num`; `i:num`; `7 - t`] SM2_HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `7 - t`] SM2_HMB_ACC_STEP_GROUP)
     [ARITH_RULE
       `t < 7 ==> 7 - t + 1 = 8 - t /\ 8 - (t + 1) = 7 - t /\ 7 - t < 8`
      |> C MP (ASSUME `t < 7`)];

    (*** The back edge ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The exit: the addition of d(0,i) and the scan of the top row ***)

    SUBGOAL_THEN `9 * (3 - i) + 2 + 7 = 9 * (4 - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `8 - 7 = 1 /\ 7 - 7 = 0`] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SM2_HMB_DUP1]) THEN
    SM2_HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `9 * (4 - i)`] SM2_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `bf = sm2_hmb_pbf u (9 * (4 - i))` THEN
    MP_TAC(SPECL [`u:num`; `9 * (4 - i)`] SM2_HMB_PBF_RANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM SM2_HMB_DUP_JOIN]) THEN
    LOCAL_MIXADD_SCAN128_TAC `bf:int64` 10 THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[sm2_hmb_sel_entry; SM2_HMB_SEL_OFFSETS] THEN
    ASM_REWRITE_TAC[SM2_HMB_DUP1] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    SM2_HMB_MIXADD_RESULT_TAC
     `group_zpow sm2_group g_sm2 (sm2_hmb_acc u i 1)`
     `group_zpow sm2_group g_sm2 (sm2_hmb_comb u 0 i)`
     (SPECL [`u:num`; `i:num`; `0`] SM2_HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `0`] SM2_HMB_ACC_STEP_GROUP) []]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the outer loop over positions 2, 1, 0.                   *)
(* ------------------------------------------------------------------------- *)

let sm2_hmb_outer_inv =
 `\j s. (read SP s = word_add stackpointer (word 192) /\
         read X19 s = word tables /\
         read X20 s = word(3 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(448 + 16 * (9 * (j + 1) + 1))) /\
         read X24 s = word(bitval(sm2_hmb_even n)) /\
         read X25 s = word(bitval(sm2_hmb_fold n)) /\
         read X28 s = word tables /\
         read X29 s = sm2_hmb_pmask (sm2_hmb_u n) (9 * (j + 1)) /\
         read Q0 s = sm2_hmb_sel_entry (word tables)
                       (val(sm2_hmb_pbf (sm2_hmb_u n) (9 * (j + 1)))) 0 s /\
         read Q1 s = sm2_hmb_sel_entry (word tables)
                       (val(sm2_hmb_pbf (sm2_hmb_u n) (9 * (j + 1)))) 1 s /\
         read Q2 s = sm2_hmb_sel_entry (word tables)
                       (val(sm2_hmb_pbf (sm2_hmb_u n) (9 * (j + 1)))) 2 s /\
         read Q3 s = sm2_hmb_sel_entry (word tables)
                       (val(sm2_hmb_pbf (sm2_hmb_u n) (9 * (j + 1)))) 3 s /\
         read Q25 s = word_duplicate (word 1:int64) /\
         read (memory :> bytes(word_add stackpointer (word 448),592)) s =
         sm2_hmb_digits (sm2_hmb_u n) /\
         read (memory :> bytes(word tables,41024)) s =
         num_of_bytelist sm2_montjscalarmulbase_alt_table_data /\
         represents_sm2
          (group_zpow sm2_group g_sm2
             (sm2_hmb_acc (sm2_hmb_u n) (3 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s,
           read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s,
           read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s)) /\
        (read ZF s <=> j = 3)`;;

let sm2_hmb_is_tabmem sname th =
  free_in (mk_var(sname,`:armstate`)) (concl th) &&
  free_in `sm2_montjscalarmulbase_alt_table_data` (concl th);;

(* ------------------------------------------------------------------------- *)
(* The initialization of the outer loop: the scalar preparation, the digit   *)
(* recoding, the first two lookups, the addition of d(8,3) and d(7,3) as the *)
(* first point and the inner loop for position 3.                            *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_MAIN_INIT_TAC =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES]
    (SPECL [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`]
           SM2_HMB_PREP_A)) THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] SM2_HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X2 s2`); ("h1",`read X3 s2`); ("h2",`read X4 s2`);
    ("h3",`read X5 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 192):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`]
           SM2_HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3] = sm2_hmb_u n`]) THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (4--5) THEN

  (*** The first two lookups (top row and row 7 at position 3) ***)

  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sm2_hmb_u n`; `s5:armstate`; `0`]
         SM2_HMB_DIGITS_READ_SP) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sm2_hmb_u n`; `s5:armstate`; `1`]
         SM2_HMB_DIGITS_READ_SP) THEN
  ASM_REWRITE_TAC[SM2_HMB_PAIR0; SM2_HMB_PAIR1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `bf0:int64 = word(sm2_hmb_idx (sm2_hmb_u n) 8 3 + 1)` THEN
  ABBREV_TAC `bf1:int64 = word(sm2_hmb_idx (sm2_hmb_u n) 7 3 + 1)` THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (6--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM SM2_HMB_DUP_JOIN]) THEN
  MP_TAC(SPECL [`sm2_hmb_u n`; `8`; `3`] SM2_HMB_VAL_BF) THEN
  MP_TAC(SPECL [`sm2_hmb_u n`; `7`; `3`] SM2_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SM2_HMB_DUP1]
   (SPECL [`pc:num`; `tables:num`; `word tables:int64`; `bf0:int64`]
          SM2_HMB_SEL_TOP)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s18" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  SM2_HMB_STATE_ASM_REWRITE_TAC "s18"
   [ASSUME `val(bf0:int64) = sm2_hmb_idx (sm2_hmb_u n) 8 3 + 1`;
    ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(8,3) as the initial accumulator, with z = 1 (Montgomery) ***)

  SM2_HMB_STORE_TAC SM2_HMB_STOREENTRY_ACC "s18" `sm2_hmb_u n`
    (`8`,`3`) None THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (20--24) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 256),8 * 4)) s24 =
    2 EXP 256 MOD p_sm2`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; p_sm2] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_sm2
     (group_zpow sm2_group g_sm2 (sm2_hmb_acc (sm2_hmb_u n) 3 8))
     (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s24,
      read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s24,
      read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s24)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SM2_HMB_ACC_FIRST_GROUP; SM2_HMB_REPRESENTS_SM2_2] THEN
    MATCH_MP_TAC SM2_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 7 for d(7,3) ***)

  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (25--33) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM SM2_HMB_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[SM2_HMB_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 8192):int64`; `bf1:int64`]
         SM2_HMB_SEL_ROW7)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s34" THEN
  SM2_HMB_STATE_ASM_REWRITE_TAC "s34"
   [ASSUME `val(bf1:int64) = sm2_hmb_idx (sm2_hmb_u n) 7 3 + 1`;
    ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,3) as the table entry ***)

  SM2_HMB_STORE_TAC SM2_HMB_STOREENTRY_ROW7 "s34" `sm2_hmb_u n`
    (`7`,`3`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_sm2
     (group_zpow sm2_group g_sm2 (sm2_hmb_comb (sm2_hmb_u n) 7 3))
     (read (memory :> bytes(word_add stackpointer (word 288),8 * 4)) s35,
      read (memory :> bytes(word_add stackpointer (word 320),8 * 4)) s35)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SM2_HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (36--38) THEN

  (*** The inner loop for position 3 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SM2_HMB_DUP1;
   ARITH_RULE `3 - 3 = 0 /\ 4 - 3 = 1 /\ 9 * 0 + 2 = 2 /\ 9 * 1 = 9 /\
               9 + 1 = 10 /\ 16 * 2 = 32 /\ 16 * 10 = 160 /\
               448 + 32 = 480 /\ 448 + 160 = 608`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `sm2_hmb_u n`;
             `3`] SM2_HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s39" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sm2_hmb_sel_entry]) THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (40--41) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[sm2_hmb_sel_entry; SM2_HMB_DUP1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The outer loop body for j = 0, 1, 2, at position 2 - j: the addition of   *)
(* d(8,2-j) after the doubling, with the scan for d(7,2-j), then the inner   *)
(* loop for position 2 - j.                                                  *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_MAIN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`sm2_hmb_u n`; `j:num`] SM2_HMB_PAIR_TOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SM2_HMB_VAL_BF] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SM2_HMB_DUP1]) THEN
  SM2_HMB_ABBREV_ACC_TAC "s0" "" THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sm2_hmb_u n`; `s0:armstate`;
                `9 * (j + 1) + 1`] SM2_HMB_DIGITS_READ_SP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`sm2_hmb_u n`; `j:num`] SM2_HMB_PAIR_ROW7) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  ABBREV_TAC `bf:int64 = word(sm2_hmb_idx (sm2_hmb_u n) 7 (2 - j) + 1)` THEN
  MP_TAC(SPECL [`sm2_hmb_u n`; `7`; `2 - j`] SM2_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN

  (*** Store d(8,2-j) as the table entry ***)

  SM2_HMB_STORE_TAC SM2_HMB_STOREENTRY_HEAD "s0" `sm2_hmb_u n`
    (`8`,`2 - j`) None THEN

  (*** The doubling ***)

  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow sm2_group g_sm2 (sm2_hmb_acc (sm2_hmb_u n) (3 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SM2_HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(8,2-j) with the scan of row 7 ***)

  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (6--13) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (448 + 16 * (9 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(448 + 16 * (9 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [SM2_HMB_PTR_EQ_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM SM2_HMB_DUP_JOIN]) THEN
  LOCAL_MIXADD_SCAN64_TAC `bf:int64` 14 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_sm2
     (group_zpow sm2_group g_sm2 (sm2_hmb_acc (sm2_hmb_u n) (2 - j) 8))
     (read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s14,
      read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s14,
      read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s14)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sm2_hmb_u n`; `2 - j`] SM2_HMB_ACC_DOUBLE_GROUP) THEN
    MP_TAC(SPECL [`sm2_hmb_u n`; `2 - j`] SM2_HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
    REWRITE_TAC[GSYM SM2_HMB_ZPOW_DOUBLE] THEN
    SUBGOAL_THEN `2 - j < 3 /\ 2 - j + 1 = 3 - j` (fun th -> REWRITE_TAC[th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SM2_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Store d(7,2-j) as the table entry ***)

  SM2_HMB_STORE_TAC SM2_HMB_STOREENTRY_OUTER "s14" `sm2_hmb_u n`
    (`7`,`2 - j`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_sm2
     (group_zpow sm2_group g_sm2 (sm2_hmb_comb (sm2_hmb_u n) 7 (2 - j)))
     (read (memory :> bytes(word_add stackpointer (word 288),8 * 4)) s15,
      read (memory :> bytes(word_add stackpointer (word 320),8 * 4)) s15)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SM2_HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The inner loop for position 2 - j ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SM2_HMB_DUP1;
   MP (ARITH_RULE `j < 3 ==> 3 - (2 - j) = j + 1 /\ 4 - (2 - j) = (j + 1) + 1`)
      (ASSUME `j < 3`)]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `sm2_hmb_u n`;
             `2 - j`] SM2_HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC "s16" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[sm2_hmb_sel_entry]) THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (17--17) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[sm2_hmb_sel_entry; SM2_HMB_DUP1] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[MP (ARITH_RULE `j < 3 ==> 3 - (j + 1) = 2 - j`)
                 (ASSUME `j < 3`)] THEN
  SUBGOAL_THEN `word_sub (word (3 - j)) (word 1):int64 = word(2 - j)`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `3 - j = (2 - j) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `2 - j < 2 EXP 64`] THEN
  ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The postlude: the fixup addition of -G, which is used if the folded       *)
(* scalar is even, and the conditional negation if the scalar was folded.    *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SM2_HMB_DUP1]) THEN
  SM2_HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SM2_MONTJSCALARMULBASE_ALT_TABLE_LEMMA o
              check (sm2_hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 40960),8 * 4)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 40992),8 * 4)) s0` THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--8) THEN

  (*** The addition of -G to the accumulator, into the fixup point ***)

  LOCAL_MIXADD_SCAN1_TAC 9 THEN
  SUBGOAL_THEN
   `represents_sm2
     (group_mul sm2_group
       (group_zpow sm2_group g_sm2 (sm2_hmb_acc (sm2_hmb_u n) 0 0))
       (group_zpow sm2_group g_sm2 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 352),8 * 4)) s9,
      read (memory :> bytes(word_add stackpointer (word 384),8 * 4)) s9,
      read (memory :> bytes(word_add stackpointer (word 416),8 * 4)) s9)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SM2_HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The selection and the conditional negation ***)

  SM2_HMB_ABBREV_ACCB_TAC "s9" THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 192),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 224),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 256),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 352),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 384),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 416),8 * 4)) s9` THEN
  ARM_ACCSTEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC [40;42;44;46] (10--53) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let SM2_HMB_POST_PLAIN_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let SM2_HMB_POST_NEG_TAC yv =
  let yname = fst(dest_var yv) in
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (subst [yv,`y:num`] `y < p_sm2`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && free_in yv (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "represents_sm2"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[represents_sm2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [yv,`y:num`]
   `bignum_of_wordlist [sum_s40; sum_s42; sum_s44; sum_s46] =
    p_sm2 - y`) SUBST1_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[p_sm2] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    EXPAND_TAC yname THEN
    REWRITE_TAC[bignum_of_wordlist; p_sm2; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SM2_HMB_REPRESENTS_NEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_SM2];
    MP_TAC(SPEC `n:num` SM2_HMB_FIXUP_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`sm2_group`; `g_sm2`] GROUP_ZPOW_0)] THEN
    REWRITE_TAC[SM2_HMB_ZPOW_EQ] THEN MATCH_MP_TAC SM2_HMB_NOT_CONG THEN
    REWRITE_TAC[INT_SUB_RZERO; INT_OF_NUM_LT; INT_OF_NUM_POW;
      INT_OF_NUM_LE] THEN
    MP_TAC(SPEC `n:num` SM2_HMB_KF_LT) THEN
    MP_TAC(SPEC `n:num` SM2_HMB_KF_EQ_0) THEN
    UNDISCH_TAC `sm2_hmb_fold n` THEN REWRITE_TAC[sm2_hmb_fold] THEN
    ARITH_TAC];;

let SM2_HMB_MAIN_POST_TAC =
  REWRITE_TAC[ARITH_RULE `3 - 3 = 0`; SM2_HMB_TRIPLE_BYTES] THEN
  REWRITE_TAC[GSYM(SPEC `n:num` SM2_HMB_FINAL_GROUP)] THEN
  ASM_CASES_TAC `sm2_hmb_even n` THEN ASM_CASES_TAC `sm2_hmb_fold n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  SM2_HMB_POST_COMMON_TAC THENL
   [SM2_HMB_POST_NEG_TAC `YB:num`; SM2_HMB_POST_PLAIN_TAC;
    SM2_HMB_POST_NEG_TAC `YA:num`; SM2_HMB_POST_PLAIN_TAC];;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main body (from after the register pushes and stack    *)
(* allocation to just before the stack deallocation).                        *)
(* ------------------------------------------------------------------------- *)

let SM2_MONTJSCALARMULBASE_ALT_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x840)) /\
        ALL (nonoverlapping (stackpointer,1040))
            [(word pc,0x6544); (word tables,41024); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x6544)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (sm2_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    sm2_montjscalarmulbase_alt_table_data /\
                  read SP s = word_add stackpointer (word 192) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = word (pc + 0xbdc) /\
                  represents_sm2 (group_pow sm2_group g_sm2 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,1040)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` SM2_HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `3` `pc + 0x9ac` `pc + 0xb0c` sm2_hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; SM2_HMB_MAIN_INIT_TAC; SM2_HMB_MAIN_BODY_TAC;
    SM2_HMB_MAIN_BACK_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC;
    SM2_HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let SM2_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x840)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1136),1136))
            [(word pc,0x6544); (word tables,41024); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x6544)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (sm2_montjscalarmulbase_alt_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    sm2_montjscalarmulbase_alt_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = returnaddress /\
                  represents_sm2 (group_pow sm2_group g_sm2 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(word_sub stackpointer (word 1136),1136)])`,
  REWRITE_TAC[SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst SM2_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst SM2_MONTJSCALARMULBASE_ALT_EXEC]
      SM2_MONTJSCALARMULBASE_ALT_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1136);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. The addresses depend only on the public  *)
(* pointers and the loop counters: every lookup scans a whole row.           *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* The library has no safety theorem for sm2_montjdouble_alt, so it is       *)
(* proved here for the code of the local copy, under a local name, with its  *)
(* subroutine form.                                                          *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_JDOUBLE_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,192))
               [(word pc,0x1090); (p1,96); (p3,96)] /\
           nonoverlapping (p3,96) (word pc,0x1090)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) sm2_montjdouble_alt_mc /\
                    read PC s = word (pc + 0x4) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x1088) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,96; p3,96; stackpointer,192]
                          [p3,96; stackpointer,192]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,96);
                           memory :> bytes(stackpointer,192)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       SM2_MONTJDOUBLE_ALT_EXEC));;

let SM2_HMB_JDOUBLE_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 192),192))
              [(word pc,0x1090); (p1,96); (p3,96)] /\
          nonoverlapping (p3,96) (word pc,0x1090)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) sm2_montjdouble_alt_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p3 pc
                                (word_sub stackpointer (word 192))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,96; p3,96; word_sub stackpointer (word 192),192]
                          [p3,96; word_sub stackpointer (word 192),192]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,96);
                  memory :> bytes(word_sub stackpointer (word 192),192)])`,
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJDOUBLE_ALT_EXEC
   SM2_HMB_JDOUBLE_SAFE `[]` 192 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,192))
               [(word pc,0x1f5c); (p1,96); (p2,64); (p3,96); (row,4096)] /\
           nonoverlapping (p3,96) (word pc,0x1f5c) /\
           nonoverlapping (p3,96) (row,4096)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      sm2_montjscalarmulbase_alt_mixadd_scan64_mc /\
                    read PC s = word (pc + 0x4) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x1f54) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,4096; stackpointer,192]
                          [p3,96; stackpointer,192]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,96);
                           memory :> bytes(stackpointer,192)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_EXEC));;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 192),192))
              [(word pc,0x1f5c); (p1,96); (p2,64); (p3,96); (row,4096)] /\
          nonoverlapping (p3,96) (word pc,0x1f5c) /\
          nonoverlapping (p3,96) (row,4096)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      sm2_montjscalarmulbase_alt_mixadd_scan64_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc
                                (word_sub stackpointer (word 192))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,4096;
                           word_sub stackpointer (word 192),192]
                          [p3,96; word_sub stackpointer (word 192),192]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,96);
                  memory :> bytes(word_sub stackpointer (word 192),192)])`,
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_EXEC
   SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SAFE `[]` 192 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,192))
               [(word pc,0x295c); (p1,96); (p2,64); (p3,96); (row,8192)] /\
           nonoverlapping (p3,96) (word pc,0x295c) /\
           nonoverlapping (p3,96) (row,8192)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      sm2_montjscalarmulbase_alt_mixadd_scan128_mc /\
                    read PC s = word (pc + 0x4) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x2954) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,8192; stackpointer,192]
                          [p3,96; stackpointer,192]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,96);
                           memory :> bytes(stackpointer,192)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_EXEC));;

let SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 192),192))
              [(word pc,0x295c); (p1,96); (p2,64); (p3,96); (row,8192)] /\
          nonoverlapping (p3,96) (word pc,0x295c) /\
          nonoverlapping (p3,96) (row,8192)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      sm2_montjscalarmulbase_alt_mixadd_scan128_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc
                                (word_sub stackpointer (word 192))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,8192;
                           word_sub stackpointer (word 192),192]
                          [p3,96; word_sub stackpointer (word 192),192]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,96);
                  memory :> bytes(word_sub stackpointer (word 192),192)])`,
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_EXEC
   SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SAFE `[]` 192 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Safety of the main function. The event trace is split along the control   *)
(* flow as in sm2_hmb_safe_events: the initialization (straight-line code    *)
(* with the two scan loops and the inner loop for round 3), then the outer   *)
(* loop over the rounds 2, 1, 0 with the inner loop nested in each           *)
(* iteration, then the final correction and the copy to the output.          *)
(* ------------------------------------------------------------------------- *)

let SM2_HMB_MIXADD_SAFE_TAC lab offset mc =
  fun n ->
    REMOVE_THEN lab (fun th ->
      ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,offset,mc,th)
        [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
         `read X28 s`;
         mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral offset);
         `read SP s`; `read X30 s`] n THENL
       [SM2_HMB_EXISTS_E2_TAC; LABEL_TAC lab th]);;

let SM2_HMB_MIXADD64_SAFE_TAC =
  SM2_HMB_MIXADD_SAFE_TAC "H_MIXADD64_SAFE" sm2_hmb_mixadd_scan64_offset
    sm2_montjscalarmulbase_alt_mixadd_scan64_mc;;

let SM2_HMB_MIXADD128_SAFE_TAC =
  SM2_HMB_MIXADD_SAFE_TAC "H_MIXADD128_SAFE" sm2_hmb_mixadd_scan128_offset
    sm2_montjscalarmulbase_alt_mixadd_scan128_mc;;

let SM2_HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (sm2_hmb_mc,SM2_MONTJSCALARMULBASE_ALT_EXEC,sm2_hmb_jdouble_offset,
       sm2_montjdouble_alt_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral sm2_hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [SM2_HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The invariants: the outer loop, the inner loop for round 3, the two scan  *)
(* loops, the inner loop of the outer loop and the point after the doubling  *)
(* in the outer loop.                                                        *)

let sm2_hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 192) /\
        read X19 s = word tables /\
        read X20 s = word(3 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(608 + 144 * i))`;;

let sm2_hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 192) /\
        read X19 s = word tables /\
        read X20 s = word 4 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(480 + 16 * j)) /\
        read X23 s = word(7 - j) /\
        read X28 s = word_add (word tables) (word(8192 + 4096 * j))`;;

let sm2_hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 192) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 480) /\
        read X0 s = word_add (word tables) (word(8192 + 64 * j)) /\
        read X3 s = word(64 - j)`;;

let sm2_hmb_safe_s128_inv =
 `\j s. read SP s = word_add stackpointer (word 192) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 464) /\
        read X0 s = word_add (word tables) (word(64 * j)) /\
        read X3 s = word(128 - j)`;;

let sm2_hmb_safe_ib_inv =
  subst [`624 + 144 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 192) /\
         read X19 s = word tables /\
         read X20 s = word(3 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(7 - j) /\
         read X28 s = word_add (word tables) (word(8192 + 4096 * j))`;;

let sm2_hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 192) /\
      read X19 s = word tables /\
      read X20 s = word(3 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(608 + 144 * i))`;;

(* The initialization, up to the outer loop. *)

let SM2_HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0xa74` `pc + 0xae8`
    sm2_hmb_safe_ib0_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0x928` `pc + 0x954`
      sm2_hmb_safe_s64_inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ENSURES_EVENTS_WHILE_UP2_TAC `128` `pc + 0x878` `pc + 0x8a4`
        sm2_hmb_safe_s128_inv THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SM2_HMB_SAFE_INIT_S128_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC;
        SM2_HMB_SAFE_SCAN_BODY_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC `128`;
        SM2_HMB_SAFE_STRAIGHT_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC 33];
      SM2_HMB_SAFE_SCAN_BODY_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC `64`;
      SM2_HMB_SAFE_STRAIGHT_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC 23];
    SM2_HMB_SAFE_IB_BODY_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
      SM2_HMB_MIXADD64_SAFE_TAC `480`;
    SM2_HMB_SAFE_POST_IB0_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
      SM2_HMB_MIXADD128_SAFE_TAC];;

let SM2_HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--8) THEN
  SM2_HMB_MIXADD64_SAFE_TAC 9 THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (10--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SM2_HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let SM2_HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  SM2_HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[SM2_HMB_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0xa74` `pc + 0xae8`
    sm2_hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    SM2_HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                           ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xa04` sm2_hmb_safe_mid_inv THEN
    CONJ_TAC THENL
     [SM2_HMB_SAFE_OBPRE1_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
        SM2_HMB_JDOUBLE_SAFE_TAC;
      SM2_HMB_SAFE_OBPRE2_TAC];
    SM2_HMB_SAFE_IB_BODY_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
      SM2_HMB_MIXADD64_SAFE_TAC `624 + 144 * i`;
    SM2_HMB_SAFE_OBPOST_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
      SM2_HMB_MIXADD128_SAFE_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the          *)
(* negation for a folded scalar and the copy to the output.                  *)

let SM2_HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (1--7) THEN
  SM2_HMB_MIXADD64_SAFE_TAC 8 THEN
  ARM_STEPS_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC (9--52) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`41024`]
    ~keep_maychanges:true
    (assoc "sm2_montjscalarmulbase_alt" subroutine_signatures)
    SM2_MONTJSCALARMULBASE_ALT_CORRECT
    SM2_MONTJSCALARMULBASE_ALT_EXEC;;

let SM2_MONTJSCALARMULBASE_ALT_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x840)) /\
           ALL (nonoverlapping (stackpointer,1040))
               [(word pc,0x6544); (word tables,41024); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x6544)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (sm2_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      sm2_montjscalarmulbase_alt_table_data /\
                    read SP s = word_add stackpointer (word 192) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xbdc) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,32; res,96; stackpointer,1040;
                           word tables,41024]
                          [res,96; stackpointer,1040]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,96);
                           memory :> bytes(stackpointer,1040)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the three subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC SM2_HMB_JDOUBLE_SAFE_SUBROUTINE_LEMMA
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN64_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD64_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    SM2_MONTJSCALARMULBASE_ALT_MIXADD_SCAN128_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD128_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC sm2_hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the rounds 2, 1, 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `3` `pc + 0x9ac` `pc + 0xb10`
    sm2_hmb_safe_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; SM2_HMB_SAFE_INIT_TAC; SM2_HMB_SAFE_OUTER_BODY_TAC;
    SM2_HMB_SAFE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the subroutine, including the stack frame.                      *)
(* ------------------------------------------------------------------------- *)

let full_subr_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`41024`]
    ~keep_maychanges:true
    (assoc "sm2_montjscalarmulbase_alt" subroutine_signatures)
    SM2_MONTJSCALARMULBASE_ALT_SUBROUTINE_CORRECT
    SM2_MONTJSCALARMULBASE_ALT_EXEC;;

let SM2_MONTJSCALARMULBASE_ALT_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x840)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1136),1136))
               [(word pc,0x6544); (word tables,41024); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x6544)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (sm2_montjscalarmulbase_alt_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      sm2_montjscalarmulbase_alt_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1136))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,32; res,96;
                           word_sub stackpointer (word 1136),1136;
                           word tables,41024]
                          [res,96; word_sub stackpointer (word 1136),1136]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,96);
                  memory :> bytes(word_sub stackpointer (word 1136),1136)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
              fst SM2_MONTJSCALARMULBASE_ALT_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC SM2_MONTJSCALARMULBASE_ALT_EXEC
   (REWRITE_RULE[SM2_MONTJSCALARMULBASE_ALT_BYTES_LOADED_DATA;
                 fst SM2_MONTJSCALARMULBASE_ALT_EXEC]
    SM2_MONTJSCALARMULBASE_ALT_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1136 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
