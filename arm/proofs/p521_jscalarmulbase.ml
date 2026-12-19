(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-521 generator by a folded signed      *)
(* comb (5 blocks of 7 teeth, spacing 15) with a 46224-byte table of affine  *)
(* multiples, using Jacobian doublings and mixed additions. The mathematics  *)
(* of the comb is in common/p521_signed_comb.ml.                             *)
(*                                                                           *)
(* The code reduces the scalar mod n_521, folds it, and writes the 76        *)
(* (bf, mask) pairs (bf = index + 1) of the comb digits to the stack. Then   *)
(* for rounds i = 14 downto 0 the accumulator is doubled (if i < 14) and the *)
(* comb digits d(4,i), ..., d(0,i) are added by mixed additions. Each table  *)
(* lookup is a constant-time scan of a whole table row: the first two by     *)
(* separate loops, the others interleaved with the preceding mixed addition  *)
(* (the local subroutine p521_jmixadd_scan, a copy of p521_jmixadd whose     *)
(* eight field multiplications each scan 8 of the 64 entries). The doubling  *)
(* is a local copy of p521_jdouble and the reduction a local copy of         *)
(* bignum_mod_n521_9. Finally -G is added, the sum being used if the folded  *)
(* scalar is even, and the result is negated if the scalar was folded.       *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p521_jdouble.ml";;
needs "arm/proofs/bignum_mod_n521_9.ml";;
needs "common/p521_signed_comb.ml";;
needs "arm/proofs/utils/p521_scalarmulbase_common.ml";;

(**** print_literal_relocs_from_elf "arm/p521/p521_jscalarmulbase.o";;
 ****)
(* ------------------------------------------------------------------------- *)
(* The code of arm/p521/p521_jscalarmulbase.o. Its one relocated symbol is   *)
(* the precomputed table (p521_jscalarmulbase_table_data, the last element   *)
(* of p521_jscalarmulbase_const_data_list).                                  *)
(* ------------------------------------------------------------------------- *)

let p521_jscalarmulbase_mc,p521_jscalarmulbase_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1"
      | "p521_jscalarmulbase_table"
      | "_p521_jscalarmulbase_table"
        -> "p521_jscalarmulbase_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p521_jscalarmulbase_mc"
    "arm/p521/p521_jscalarmulbase.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd11c43ff;         (* arm_SUB SP SP (rvalue (word 1808)) *)
  w 0xaa0003f5;         (* arm_MOV X21 X0 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x94001221;         (* arm_BL (word 18564) *)
  w 0xa9400be1;         (* arm_LDP X1 X2 SP (Immediate_Offset (iword (&0))) *)
  w 0xa94113e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xf94023e9;         (* arm_LDR X9 SP (Immediate_Offset (word 64)) *)
  w 0xd28c812a;         (* arm_MOV X10 (rvalue (word 25609)) *)
  w 0xf2b2270a;         (* arm_MOVK X10 (word 37176) 16 *)
  w 0xf2d6e3ca;         (* arm_MOVK X10 (word 46878) 32 *)
  w 0xf2f76dea;         (* arm_MOVK X10 (word 47983) 48 *)
  w 0xd288f5cb;         (* arm_MOV X11 (rvalue (word 18350)) *)
  w 0xf2b1338b;         (* arm_MOVK X11 (word 35228) 16 *)
  w 0xf2d9370b;         (* arm_MOVK X11 (word 51640) 32 *)
  w 0xf2e776ab;         (* arm_MOVK X11 (word 15285) 48 *)
  w 0xd294ba0c;         (* arm_MOV X12 (rvalue (word 42448)) *)
  w 0xf2bee12c;         (* arm_MOVK X12 (word 63241) 16 *)
  w 0xf2c0290c;         (* arm_MOVK X12 (word 328) 32 *)
  w 0xf2eff98c;         (* arm_MOVK X12 (word 32716) 48 *)
  w 0xd292cd6d;         (* arm_MOV X13 (rvalue (word 38507)) *)
  w 0xf2b7e5ed;         (* arm_MOVK X13 (word 48943) 16 *)
  w 0xf2d0f06d;         (* arm_MOVK X13 (word 34691) 32 *)
  w 0xf2ea30cd;         (* arm_MOVK X13 (word 20870) 48 *)
  w 0x928000ae;         (* arm_MOVN X14 (word 5) 0 *)
  w 0x92800014;         (* arm_MOVN X20 (word 0) 0 *)
  w 0xd2803ff3;         (* arm_MOV X19 (rvalue (word 511)) *)
  w 0xeb01014a;         (* arm_SUBS X10 X10 X1 *)
  w 0xfa02016b;         (* arm_SBCS X11 X11 X2 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa0501ce;         (* arm_SBCS X14 X14 X5 *)
  w 0xfa06028f;         (* arm_SBCS X15 X20 X6 *)
  w 0xfa070290;         (* arm_SBCS X16 X20 X7 *)
  w 0xfa080291;         (* arm_SBCS X17 X20 X8 *)
  w 0xda090273;         (* arm_SBC X19 X19 X9 *)
  w 0xeb01015f;         (* arm_CMP X10 X1 *)
  w 0xfa02017f;         (* arm_SBCS XZR X11 X2 *)
  w 0xfa03019f;         (* arm_SBCS XZR X12 X3 *)
  w 0xfa0401bf;         (* arm_SBCS XZR X13 X4 *)
  w 0xfa0501df;         (* arm_SBCS XZR X14 X5 *)
  w 0xfa0601ff;         (* arm_SBCS XZR X15 X6 *)
  w 0xfa07021f;         (* arm_SBCS XZR X16 X7 *)
  w 0xfa08023f;         (* arm_SBCS XZR X17 X8 *)
  w 0xfa09027f;         (* arm_SBCS XZR X19 X9 *)
  w 0x9a9f27f9;         (* arm_CSET X25 Condition_CC *)
  w 0x9a813141;         (* arm_CSEL X1 X10 X1 Condition_CC *)
  w 0x9a823162;         (* arm_CSEL X2 X11 X2 Condition_CC *)
  w 0x9a833183;         (* arm_CSEL X3 X12 X3 Condition_CC *)
  w 0x9a8431a4;         (* arm_CSEL X4 X13 X4 Condition_CC *)
  w 0x9a8531c5;         (* arm_CSEL X5 X14 X5 Condition_CC *)
  w 0x9a8631e6;         (* arm_CSEL X6 X15 X6 Condition_CC *)
  w 0x9a873207;         (* arm_CSEL X7 X16 X7 Condition_CC *)
  w 0x9a883228;         (* arm_CSEL X8 X17 X8 Condition_CC *)
  w 0x9a893269;         (* arm_CSEL X9 X19 X9 Condition_CC *)
  w 0x92400038;         (* arm_AND X24 X1 (rvalue (word 1)) *)
  w 0xd2400318;         (* arm_EOR X24 X24 (rvalue (word 1)) *)
  w 0x93c10441;         (* arm_EXTR X1 X2 X1 1 *)
  w 0x93c20462;         (* arm_EXTR X2 X3 X2 1 *)
  w 0x93c30483;         (* arm_EXTR X3 X4 X3 1 *)
  w 0x93c404a4;         (* arm_EXTR X4 X5 X4 1 *)
  w 0x93c504c5;         (* arm_EXTR X5 X6 X5 1 *)
  w 0x93c604e6;         (* arm_EXTR X6 X7 X6 1 *)
  w 0x93c70507;         (* arm_EXTR X7 X8 X7 1 *)
  w 0x93c80528;         (* arm_EXTR X8 X9 X8 1 *)
  w 0xd341fd29;         (* arm_LSR X9 X9 1 *)
  w 0xb2740129;         (* arm_ORR X9 X9 (rvalue (word 4096)) *)
  w 0x910943e0;         (* arm_ADD X0 SP (rvalue (word 592)) *)
  w 0xd290002d;         (* arm_MOV X13 (rvalue (word 32769)) *)
  w 0xf2a8000d;         (* arm_MOVK X13 (word 16384) 16 *)
  w 0xf2c4000d;         (* arm_MOVK X13 (word 8192) 32 *)
  w 0xf2e2000d;         (* arm_MOVK X13 (word 4096) 48 *)
  w 0x93c7c90a;         (* arm_EXTR X10 X8 X7 50 *)
  w 0x93c8f52b;         (* arm_EXTR X11 X9 X8 61 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c624ea;         (* arm_EXTR X10 X7 X6 9 *)
  w 0x93c7510b;         (* arm_EXTR X11 X8 X7 20 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c480aa;         (* arm_EXTR X10 X5 X4 32 *)
  w 0x93c5accb;         (* arm_EXTR X11 X6 X5 43 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2dc6a;         (* arm_EXTR X10 X3 X2 55 *)
  w 0x93c408ab;         (* arm_EXTR X11 X5 X4 2 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1384a;         (* arm_EXTR X10 X2 X1 14 *)
  w 0x93c2646b;         (* arm_EXTR X11 X3 X2 25 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7c50a;         (* arm_EXTR X10 X8 X7 49 *)
  w 0x93c8f12b;         (* arm_EXTR X11 X9 X8 60 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c620ea;         (* arm_EXTR X10 X7 X6 8 *)
  w 0x93c74d0b;         (* arm_EXTR X11 X8 X7 19 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c47caa;         (* arm_EXTR X10 X5 X4 31 *)
  w 0x93c5a8cb;         (* arm_EXTR X11 X6 X5 42 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2d86a;         (* arm_EXTR X10 X3 X2 54 *)
  w 0x93c404ab;         (* arm_EXTR X11 X5 X4 1 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1344a;         (* arm_EXTR X10 X2 X1 13 *)
  w 0x93c2606b;         (* arm_EXTR X11 X3 X2 24 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7c10a;         (* arm_EXTR X10 X8 X7 48 *)
  w 0x93c8ed2b;         (* arm_EXTR X11 X9 X8 59 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c61cea;         (* arm_EXTR X10 X7 X6 7 *)
  w 0x93c7490b;         (* arm_EXTR X11 X8 X7 18 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c478aa;         (* arm_EXTR X10 X5 X4 30 *)
  w 0x93c5a4cb;         (* arm_EXTR X11 X6 X5 41 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2d46a;         (* arm_EXTR X10 X3 X2 53 *)
  w 0x93c400ab;         (* arm_EXTR X11 X5 X4 0 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1304a;         (* arm_EXTR X10 X2 X1 12 *)
  w 0x93c25c6b;         (* arm_EXTR X11 X3 X2 23 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7bd0a;         (* arm_EXTR X10 X8 X7 47 *)
  w 0x93c8e92b;         (* arm_EXTR X11 X9 X8 58 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c618ea;         (* arm_EXTR X10 X7 X6 6 *)
  w 0x93c7450b;         (* arm_EXTR X11 X8 X7 17 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c474aa;         (* arm_EXTR X10 X5 X4 29 *)
  w 0x93c5a0cb;         (* arm_EXTR X11 X6 X5 40 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2d06a;         (* arm_EXTR X10 X3 X2 52 *)
  w 0x93c3fc8b;         (* arm_EXTR X11 X4 X3 63 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c12c4a;         (* arm_EXTR X10 X2 X1 11 *)
  w 0x93c2586b;         (* arm_EXTR X11 X3 X2 22 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7b90a;         (* arm_EXTR X10 X8 X7 46 *)
  w 0x93c8e52b;         (* arm_EXTR X11 X9 X8 57 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c614ea;         (* arm_EXTR X10 X7 X6 5 *)
  w 0x93c7410b;         (* arm_EXTR X11 X8 X7 16 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c470aa;         (* arm_EXTR X10 X5 X4 28 *)
  w 0x93c59ccb;         (* arm_EXTR X11 X6 X5 39 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2cc6a;         (* arm_EXTR X10 X3 X2 51 *)
  w 0x93c3f88b;         (* arm_EXTR X11 X4 X3 62 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1284a;         (* arm_EXTR X10 X2 X1 10 *)
  w 0x93c2546b;         (* arm_EXTR X11 X3 X2 21 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7b50a;         (* arm_EXTR X10 X8 X7 45 *)
  w 0x93c8e12b;         (* arm_EXTR X11 X9 X8 56 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c610ea;         (* arm_EXTR X10 X7 X6 4 *)
  w 0x93c73d0b;         (* arm_EXTR X11 X8 X7 15 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c46caa;         (* arm_EXTR X10 X5 X4 27 *)
  w 0x93c598cb;         (* arm_EXTR X11 X6 X5 38 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2c86a;         (* arm_EXTR X10 X3 X2 50 *)
  w 0x93c3f48b;         (* arm_EXTR X11 X4 X3 61 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1244a;         (* arm_EXTR X10 X2 X1 9 *)
  w 0x93c2506b;         (* arm_EXTR X11 X3 X2 20 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7b10a;         (* arm_EXTR X10 X8 X7 44 *)
  w 0x93c8dd2b;         (* arm_EXTR X11 X9 X8 55 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c60cea;         (* arm_EXTR X10 X7 X6 3 *)
  w 0x93c7390b;         (* arm_EXTR X11 X8 X7 14 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c468aa;         (* arm_EXTR X10 X5 X4 26 *)
  w 0x93c594cb;         (* arm_EXTR X11 X6 X5 37 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2c46a;         (* arm_EXTR X10 X3 X2 49 *)
  w 0x93c3f08b;         (* arm_EXTR X11 X4 X3 60 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1204a;         (* arm_EXTR X10 X2 X1 8 *)
  w 0x93c24c6b;         (* arm_EXTR X11 X3 X2 19 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7ad0a;         (* arm_EXTR X10 X8 X7 43 *)
  w 0x93c8d92b;         (* arm_EXTR X11 X9 X8 54 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c608ea;         (* arm_EXTR X10 X7 X6 2 *)
  w 0x93c7350b;         (* arm_EXTR X11 X8 X7 13 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c464aa;         (* arm_EXTR X10 X5 X4 25 *)
  w 0x93c590cb;         (* arm_EXTR X11 X6 X5 36 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2c06a;         (* arm_EXTR X10 X3 X2 48 *)
  w 0x93c3ec8b;         (* arm_EXTR X11 X4 X3 59 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c11c4a;         (* arm_EXTR X10 X2 X1 7 *)
  w 0x93c2486b;         (* arm_EXTR X11 X3 X2 18 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a90a;         (* arm_EXTR X10 X8 X7 42 *)
  w 0x93c8d52b;         (* arm_EXTR X11 X9 X8 53 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c604ea;         (* arm_EXTR X10 X7 X6 1 *)
  w 0x93c7310b;         (* arm_EXTR X11 X8 X7 12 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c460aa;         (* arm_EXTR X10 X5 X4 24 *)
  w 0x93c58ccb;         (* arm_EXTR X11 X6 X5 35 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2bc6a;         (* arm_EXTR X10 X3 X2 47 *)
  w 0x93c3e88b;         (* arm_EXTR X11 X4 X3 58 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1184a;         (* arm_EXTR X10 X2 X1 6 *)
  w 0x93c2446b;         (* arm_EXTR X11 X3 X2 17 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a50a;         (* arm_EXTR X10 X8 X7 41 *)
  w 0x93c8d12b;         (* arm_EXTR X11 X9 X8 52 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c600ea;         (* arm_EXTR X10 X7 X6 0 *)
  w 0x93c72d0b;         (* arm_EXTR X11 X8 X7 11 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c45caa;         (* arm_EXTR X10 X5 X4 23 *)
  w 0x93c588cb;         (* arm_EXTR X11 X6 X5 34 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2b86a;         (* arm_EXTR X10 X3 X2 46 *)
  w 0x93c3e48b;         (* arm_EXTR X11 X4 X3 57 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1144a;         (* arm_EXTR X10 X2 X1 5 *)
  w 0x93c2406b;         (* arm_EXTR X11 X3 X2 16 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7a10a;         (* arm_EXTR X10 X8 X7 40 *)
  w 0x93c8cd2b;         (* arm_EXTR X11 X9 X8 51 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c5fcca;         (* arm_EXTR X10 X6 X5 63 *)
  w 0x93c7290b;         (* arm_EXTR X11 X8 X7 10 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c458aa;         (* arm_EXTR X10 X5 X4 22 *)
  w 0x93c584cb;         (* arm_EXTR X11 X6 X5 33 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2b46a;         (* arm_EXTR X10 X3 X2 45 *)
  w 0x93c3e08b;         (* arm_EXTR X11 X4 X3 56 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1104a;         (* arm_EXTR X10 X2 X1 4 *)
  w 0x93c23c6b;         (* arm_EXTR X11 X3 X2 15 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c79d0a;         (* arm_EXTR X10 X8 X7 39 *)
  w 0x93c8c92b;         (* arm_EXTR X11 X9 X8 50 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c5f8ca;         (* arm_EXTR X10 X6 X5 62 *)
  w 0x93c7250b;         (* arm_EXTR X11 X8 X7 9 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c454aa;         (* arm_EXTR X10 X5 X4 21 *)
  w 0x93c580cb;         (* arm_EXTR X11 X6 X5 32 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2b06a;         (* arm_EXTR X10 X3 X2 44 *)
  w 0x93c3dc8b;         (* arm_EXTR X11 X4 X3 55 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c10c4a;         (* arm_EXTR X10 X2 X1 3 *)
  w 0x93c2386b;         (* arm_EXTR X11 X3 X2 14 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7990a;         (* arm_EXTR X10 X8 X7 38 *)
  w 0x93c8c52b;         (* arm_EXTR X11 X9 X8 49 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c5f4ca;         (* arm_EXTR X10 X6 X5 61 *)
  w 0x93c7210b;         (* arm_EXTR X11 X8 X7 8 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c450aa;         (* arm_EXTR X10 X5 X4 20 *)
  w 0x93c57ccb;         (* arm_EXTR X11 X6 X5 31 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2ac6a;         (* arm_EXTR X10 X3 X2 43 *)
  w 0x93c3d88b;         (* arm_EXTR X11 X4 X3 54 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1084a;         (* arm_EXTR X10 X2 X1 2 *)
  w 0x93c2346b;         (* arm_EXTR X11 X3 X2 13 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7950a;         (* arm_EXTR X10 X8 X7 37 *)
  w 0x93c8c12b;         (* arm_EXTR X11 X9 X8 48 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c5f0ca;         (* arm_EXTR X10 X6 X5 60 *)
  w 0x93c71d0b;         (* arm_EXTR X11 X8 X7 7 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c44caa;         (* arm_EXTR X10 X5 X4 19 *)
  w 0x93c578cb;         (* arm_EXTR X11 X6 X5 30 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2a86a;         (* arm_EXTR X10 X3 X2 42 *)
  w 0x93c3d48b;         (* arm_EXTR X11 X4 X3 53 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1044a;         (* arm_EXTR X10 X2 X1 1 *)
  w 0x93c2306b;         (* arm_EXTR X11 X3 X2 12 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c7910a;         (* arm_EXTR X10 X8 X7 36 *)
  w 0x93c8bd2b;         (* arm_EXTR X11 X9 X8 47 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c5ecca;         (* arm_EXTR X10 X6 X5 59 *)
  w 0x93c7190b;         (* arm_EXTR X11 X8 X7 6 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c448aa;         (* arm_EXTR X10 X5 X4 18 *)
  w 0x93c574cb;         (* arm_EXTR X11 X6 X5 29 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c2a46a;         (* arm_EXTR X10 X3 X2 41 *)
  w 0x93c3d08b;         (* arm_EXTR X11 X4 X3 52 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0x93c1004a;         (* arm_EXTR X10 X2 X1 0 *)
  w 0x93c22c6b;         (* arm_EXTR X11 X3 X2 11 *)
  w 0x8a0d014a;         (* arm_AND X10 X10 X13 *)
  w 0xaa4a394a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 14) *)
  w 0xaa4a714a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 28) *)
  w 0xaa4ae14a;         (* arm_ORR X10 X10 (Shiftedreg X10 LSR 56) *)
  w 0xaa0b154a;         (* arm_ORR X10 X10 (Shiftedreg X11 LSL 5) *)
  w 0xd34f3d6c;         (* arm_UBFM X12 X11 15 15 *)
  w 0xd100058c;         (* arm_SUB X12 X12 (rvalue (word 1)) *)
  w 0xca0c014a;         (* arm_EOR X10 X10 X12 *)
  w 0x9240154a;         (* arm_AND X10 X10 (rvalue (word 63)) *)
  w 0x9100054a;         (* arm_ADD X10 X10 (rvalue (word 1)) *)
  w 0xa881300a;         (* arm_STP X10 X12 X0 (Postimmediate_Offset (iword (&16))) *)
  w 0xd280002a;         (* arm_MOV X10 (rvalue (word 1)) *)
  w 0xa9007c0a;         (* arm_STP X10 XZR X0 (Immediate_Offset (iword (&0))) *)
  ADRP (mk_var("p521_jscalarmulbase_table_data",`:num`),0,4224,19);
  ADD_rri64 (mk_var("p521_jscalarmulbase_table_data",`:num`),0,19,19);
  w 0x910943f6;         (* arm_ADD X22 SP (rvalue (word 592)) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c1c;         (* arm_DUP_GEN Q28 X0 64 128 *)
  w 0xa8c172c1;         (* arm_LDP X1 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c3b;         (* arm_DUP_GEN Q27 X1 64 128 *)
  w 0x4f00e41a;         (* arm_MOVI Q26 (word 0) *)
  w 0x4f00e410;         (* arm_MOVI Q16 (word 0) *)
  w 0x4f00e411;         (* arm_MOVI Q17 (word 0) *)
  w 0x4f00e412;         (* arm_MOVI Q18 (word 0) *)
  w 0x4f00e413;         (* arm_MOVI Q19 (word 0) *)
  w 0x4f00e414;         (* arm_MOVI Q20 (word 0) *)
  w 0x4f00e415;         (* arm_MOVI Q21 (word 0) *)
  w 0x4f00e416;         (* arm_MOVI Q22 (word 0) *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e418;         (* arm_MOVI Q24 (word 0) *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x3dc0201d;         (* arm_LDR Q29 X0 (Immediate_Offset (word 128)) *)
  w 0x91024000;         (* arm_ADD X0 X0 (rvalue (word 144)) *)
  w 0x6eb91c10;         (* arm_BIT Q16 Q0 Q25 128 *)
  w 0x6eb91c31;         (* arm_BIT Q17 Q1 Q25 128 *)
  w 0x6eb91c52;         (* arm_BIT Q18 Q2 Q25 128 *)
  w 0x6eb91c73;         (* arm_BIT Q19 Q3 Q25 128 *)
  w 0x6eb91c94;         (* arm_BIT Q20 Q4 Q25 128 *)
  w 0x6eb91cb5;         (* arm_BIT Q21 Q5 Q25 128 *)
  w 0x6eb91cd6;         (* arm_BIT Q22 Q6 Q25 128 *)
  w 0x6eb91cf7;         (* arm_BIT Q23 Q7 Q25 128 *)
  w 0x6eb91fb8;         (* arm_BIT Q24 Q29 Q25 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffdc1;         (* arm_BNE (word 2097080) *)
  w 0xad0047f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&0))) *)
  w 0xad014ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&32))) *)
  w 0xad0257f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&64))) *)
  w 0xad035ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&96))) *)
  w 0x3d8023f8;         (* arm_STR Q24 SP (Immediate_Offset (word 128)) *)
  w 0xa94487e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&72))) *)
  w 0xa9458fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&88))) *)
  w 0xa94697e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&104))) *)
  w 0xa9479fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&120))) *)
  w 0xf94047e8;         (* arm_LDR X8 SP (Immediate_Offset (word 136)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa90487e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&72))) *)
  w 0xa9058fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&88))) *)
  w 0xa90697e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&104))) *)
  w 0xa9079fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&120))) *)
  w 0xf90047e8;         (* arm_STR X8 SP (Immediate_Offset (word 136)) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xa9097fe0;         (* arm_STP X0 XZR SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&192))) *)
  w 0xf9006bff;         (* arm_STR XZR SP (Immediate_Offset (word 208)) *)
  w 0xa8c172c1;         (* arm_LDP X1 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c3b;         (* arm_DUP_GEN Q27 X1 64 128 *)
  w 0x4f00e41a;         (* arm_MOVI Q26 (word 0) *)
  w 0x4f00e410;         (* arm_MOVI Q16 (word 0) *)
  w 0x4f00e411;         (* arm_MOVI Q17 (word 0) *)
  w 0x4f00e412;         (* arm_MOVI Q18 (word 0) *)
  w 0x4f00e413;         (* arm_MOVI Q19 (word 0) *)
  w 0x4f00e414;         (* arm_MOVI Q20 (word 0) *)
  w 0x4f00e415;         (* arm_MOVI Q21 (word 0) *)
  w 0x4f00e416;         (* arm_MOVI Q22 (word 0) *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e418;         (* arm_MOVI Q24 (word 0) *)
  w 0xd2800803;         (* arm_MOV X3 (rvalue (word 64)) *)
  w 0x91400a60;         (* arm_ADD X0 X19 (rvalue (word 8192)) *)
  w 0x91100000;         (* arm_ADD X0 X0 (rvalue (word 1024)) *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xad400400;         (* arm_LDP Q0 Q1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xad410c02;         (* arm_LDP Q2 Q3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xad421404;         (* arm_LDP Q4 Q5 X0 (Immediate_Offset (iword (&64))) *)
  w 0xad431c06;         (* arm_LDP Q6 Q7 X0 (Immediate_Offset (iword (&96))) *)
  w 0x3dc0201d;         (* arm_LDR Q29 X0 (Immediate_Offset (word 128)) *)
  w 0x91024000;         (* arm_ADD X0 X0 (rvalue (word 144)) *)
  w 0x6eb91c10;         (* arm_BIT Q16 Q0 Q25 128 *)
  w 0x6eb91c31;         (* arm_BIT Q17 Q1 Q25 128 *)
  w 0x6eb91c52;         (* arm_BIT Q18 Q2 Q25 128 *)
  w 0x6eb91c73;         (* arm_BIT Q19 Q3 Q25 128 *)
  w 0x6eb91c94;         (* arm_BIT Q20 Q4 Q25 128 *)
  w 0x6eb91cb5;         (* arm_BIT Q21 Q5 Q25 128 *)
  w 0x6eb91cd6;         (* arm_BIT Q22 Q6 Q25 128 *)
  w 0x6eb91cf7;         (* arm_BIT Q23 Q7 Q25 128 *)
  w 0x6eb91fb8;         (* arm_BIT Q24 Q29 Q25 128 *)
  w 0xf1000463;         (* arm_SUBS X3 X3 (rvalue (word 1)) *)
  w 0x54fffdc1;         (* arm_BNE (word 2097080) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x9140127d;         (* arm_ADD X29 X19 (rvalue (word 16384)) *)
  w 0x912003bd;         (* arm_ADD X29 X29 (rvalue (word 2048)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000171;         (* arm_BL (word 1476) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x91401a7d;         (* arm_ADD X29 X19 (rvalue (word 24576)) *)
  w 0x913003bd;         (* arm_ADD X29 X29 (rvalue (word 3072)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000151;         (* arm_BL (word 1348) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x9140267d;         (* arm_ADD X29 X19 (rvalue (word 36864)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000132;         (* arm_BL (word 1224) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0xaa1303fd;         (* arm_MOV X29 X19 *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000113;         (* arm_BL (word 1100) *)
  w 0xd28001d7;         (* arm_MOV X23 (rvalue (word 14)) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x9400067e;         (* arm_BL (word 6648) *)
  w 0x91400a7d;         (* arm_ADD X29 X19 (rvalue (word 8192)) *)
  w 0x911003bd;         (* arm_ADD X29 X29 (rvalue (word 1024)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x940000ef;         (* arm_BL (word 956) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x9140127d;         (* arm_ADD X29 X19 (rvalue (word 16384)) *)
  w 0x912003bd;         (* arm_ADD X29 X29 (rvalue (word 2048)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x940000cf;         (* arm_BL (word 828) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x91401a7d;         (* arm_ADD X29 X19 (rvalue (word 24576)) *)
  w 0x913003bd;         (* arm_ADD X29 X29 (rvalue (word 3072)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x940000af;         (* arm_BL (word 700) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0x9140267d;         (* arm_ADD X29 X19 (rvalue (word 36864)) *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000090;         (* arm_BL (word 576) *)
  w 0xad0747f0;         (* arm_STP Q16 Q17 SP (Immediate_Offset (iword (&224))) *)
  w 0xad084ff2;         (* arm_STP Q18 Q19 SP (Immediate_Offset (iword (&256))) *)
  w 0xad0957f4;         (* arm_STP Q20 Q21 SP (Immediate_Offset (iword (&288))) *)
  w 0xad0a5ff6;         (* arm_STP Q22 Q23 SP (Immediate_Offset (iword (&320))) *)
  w 0x3d805bf8;         (* arm_STR Q24 SP (Immediate_Offset (word 352)) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9538fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa95497e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9559fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf940b7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 360)) *)
  w 0xca1c0000;         (* arm_EOR X0 X0 X28 *)
  w 0xca1c0021;         (* arm_EOR X1 X1 X28 *)
  w 0xca1c0042;         (* arm_EOR X2 X2 X28 *)
  w 0xca1c0063;         (* arm_EOR X3 X3 X28 *)
  w 0xca1c0084;         (* arm_EOR X4 X4 X28 *)
  w 0xca1c00a5;         (* arm_EOR X5 X5 X28 *)
  w 0xca1c00c6;         (* arm_EOR X6 X6 X28 *)
  w 0xca1c00e7;         (* arm_EOR X7 X7 X28 *)
  w 0x92402389;         (* arm_AND X9 X28 (rvalue (word 511)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xa91287e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa9138fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&312))) *)
  w 0xa91497e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&328))) *)
  w 0xa9159fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&344))) *)
  w 0xf900b7e8;         (* arm_STR X8 SP (Immediate_Offset (word 360)) *)
  w 0xaa1303fd;         (* arm_MOV X29 X19 *)
  w 0xa8c172c3;         (* arm_LDP X3 X28 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910383e2;         (* arm_ADD X2 SP (rvalue (word 224)) *)
  w 0x94000071;         (* arm_BL (word 452) *)
  w 0xf10006f7;         (* arm_SUBS X23 X23 (rvalue (word 1)) *)
  w 0x54ffebc1;         (* arm_BNE (word 2096504) *)
  w 0xd2800023;         (* arm_MOV X3 (rvalue (word 1)) *)
  w 0x9105c3e0;         (* arm_ADD X0 SP (rvalue (word 368)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91402e62;         (* arm_ADD X2 X19 (rvalue (word 45056)) *)
  w 0x91100042;         (* arm_ADD X2 X2 (rvalue (word 1024)) *)
  w 0x94000069;         (* arm_BL (word 420) *)
  w 0x9105c3f4;         (* arm_ADD X20 SP (rvalue (word 368)) *)
  w 0xeb1f031f;         (* arm_CMP X24 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9400e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&0))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90006a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9410e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&16))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90106a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9420e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&32))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90206a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&32))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&48))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90306a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&48))) *)
  w 0xf94023e0;         (* arm_LDR X0 SP (Immediate_Offset (word 64)) *)
  w 0xf9402282;         (* arm_LDR X2 X20 (Immediate_Offset (word 64)) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0xf90022a0;         (* arm_STR X0 X21 (Immediate_Offset (word 64)) *)
  w 0xa94907e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9490e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&144))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90906a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&144))) *)
  w 0xa94a07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94a0e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&160))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90a06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&160))) *)
  w 0xa94b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94b0e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&176))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90b06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&176))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa94c0e82;         (* arm_LDP X2 X3 X20 (Immediate_Offset (iword (&192))) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0x9a811061;         (* arm_CSEL X1 X3 X1 Condition_NE *)
  w 0xa90c06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&192))) *)
  w 0xf9406be0;         (* arm_LDR X0 SP (Immediate_Offset (word 208)) *)
  w 0xf9406a82;         (* arm_LDR X2 X20 (Immediate_Offset (word 208)) *)
  w 0x9a801040;         (* arm_CSEL X0 X2 X0 Condition_NE *)
  w 0xf9006aa0;         (* arm_STR X0 X21 (Immediate_Offset (word 208)) *)
  w 0xa94487e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&72))) *)
  w 0xa9458fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&88))) *)
  w 0xa94697e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&104))) *)
  w 0xa9479fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&120))) *)
  w 0xf94047e8;         (* arm_LDR X8 SP (Immediate_Offset (word 136)) *)
  w 0xa944aa89;         (* arm_LDP X9 X10 X20 (Immediate_Offset (iword (&72))) *)
  w 0xa945b28b;         (* arm_LDP X11 X12 X20 (Immediate_Offset (iword (&88))) *)
  w 0xa946ba8d;         (* arm_LDP X13 X14 X20 (Immediate_Offset (iword (&104))) *)
  w 0xa947c28f;         (* arm_LDP X15 X16 X20 (Immediate_Offset (iword (&120))) *)
  w 0xf9404691;         (* arm_LDR X17 X20 (Immediate_Offset (word 136)) *)
  w 0x9a801120;         (* arm_CSEL X0 X9 X0 Condition_NE *)
  w 0x9a811141;         (* arm_CSEL X1 X10 X1 Condition_NE *)
  w 0x9a821162;         (* arm_CSEL X2 X11 X2 Condition_NE *)
  w 0x9a831183;         (* arm_CSEL X3 X12 X3 Condition_NE *)
  w 0x9a8411a4;         (* arm_CSEL X4 X13 X4 Condition_NE *)
  w 0x9a8511c5;         (* arm_CSEL X5 X14 X5 Condition_NE *)
  w 0x9a8611e6;         (* arm_CSEL X6 X15 X6 Condition_NE *)
  w 0x9a871207;         (* arm_CSEL X7 X16 X7 Condition_NE *)
  w 0x9a881228;         (* arm_CSEL X8 X17 X8 Condition_NE *)
  w 0xaa01000a;         (* arm_ORR X10 X0 X1 *)
  w 0xaa03004b;         (* arm_ORR X11 X2 X3 *)
  w 0xaa05008c;         (* arm_ORR X12 X4 X5 *)
  w 0xaa0700cd;         (* arm_ORR X13 X6 X7 *)
  w 0xaa0b014a;         (* arm_ORR X10 X10 X11 *)
  w 0xaa0d018c;         (* arm_ORR X12 X12 X13 *)
  w 0xaa08014a;         (* arm_ORR X10 X10 X8 *)
  w 0xaa0c014a;         (* arm_ORR X10 X10 X12 *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f03ea;         (* arm_CSETM X10 Condition_NE *)
  w 0xeb1f033f;         (* arm_CMP X25 XZR *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0xca0a0000;         (* arm_EOR X0 X0 X10 *)
  w 0xca0a0021;         (* arm_EOR X1 X1 X10 *)
  w 0xca0a0042;         (* arm_EOR X2 X2 X10 *)
  w 0xca0a0063;         (* arm_EOR X3 X3 X10 *)
  w 0xca0a0084;         (* arm_EOR X4 X4 X10 *)
  w 0xca0a00a5;         (* arm_EOR X5 X5 X10 *)
  w 0xca0a00c6;         (* arm_EOR X6 X6 X10 *)
  w 0xca0a00e7;         (* arm_EOR X7 X7 X10 *)
  w 0x9240214a;         (* arm_AND X10 X10 (rvalue (word 511)) *)
  w 0xca0a0108;         (* arm_EOR X8 X8 X10 *)
  w 0xa90486a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&72))) *)
  w 0xa9058ea2;         (* arm_STP X2 X3 X21 (Immediate_Offset (iword (&88))) *)
  w 0xa90696a4;         (* arm_STP X4 X5 X21 (Immediate_Offset (iword (&104))) *)
  w 0xa9079ea6;         (* arm_STP X6 X7 X21 (Immediate_Offset (iword (&120))) *)
  w 0xf90046a8;         (* arm_STR X8 X21 (Immediate_Offset (word 136)) *)
  w 0x911c43ff;         (* arm_ADD SP SP (rvalue (word 1808)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10803ff;         (* arm_SUB SP SP (rvalue (word 512)) *)
  w 0xaa0003fa;         (* arm_MOV X26 X0 *)
  w 0xaa0103fb;         (* arm_MOV X27 X1 *)
  w 0xaa0203fc;         (* arm_MOV X28 X2 *)
  w 0x4e080c7b;         (* arm_DUP_GEN Q27 X3 64 128 *)
  w 0xd2800024;         (* arm_MOV X4 (rvalue (word 1)) *)
  w 0x4e080c9c;         (* arm_DUP_GEN Q28 X4 64 128 *)
  w 0x4f00e41a;         (* arm_MOVI Q26 (word 0) *)
  w 0x4f00e410;         (* arm_MOVI Q16 (word 0) *)
  w 0x4f00e411;         (* arm_MOVI Q17 (word 0) *)
  w 0x4f00e412;         (* arm_MOVI Q18 (word 0) *)
  w 0x4f00e413;         (* arm_MOVI Q19 (word 0) *)
  w 0x4f00e414;         (* arm_MOVI Q20 (word 0) *)
  w 0x4f00e415;         (* arm_MOVI Q21 (word 0) *)
  w 0x4f00e416;         (* arm_MOVI Q22 (word 0) *)
  w 0x4f00e417;         (* arm_MOVI Q23 (word 0) *)
  w 0x4f00e418;         (* arm_MOVI Q24 (word 0) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x940003af;         (* arm_BL (word 3772) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x91012382;         (* arm_ADD X2 X28 (rvalue (word 72)) *)
  w 0x94000099;         (* arm_BL (word 612) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91000382;         (* arm_ADD X2 X28 (rvalue (word 0)) *)
  w 0x94000095;         (* arm_BL (word 596) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910123e2;         (* arm_ADD X2 SP (rvalue (word 72)) *)
  w 0x94000091;         (* arm_BL (word 580) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x91000362;         (* arm_ADD X2 X27 (rvalue (word 0)) *)
  w 0x9400053c;         (* arm_BL (word 5360) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x91012362;         (* arm_ADD X2 X27 (rvalue (word 72)) *)
  w 0x94000538;         (* arm_BL (word 5344) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x94000398;         (* arm_BL (word 3680) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x94000395;         (* arm_BL (word 3668) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x91000362;         (* arm_ADD X2 X27 (rvalue (word 0)) *)
  w 0x9400007f;         (* arm_BL (word 508) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400007b;         (* arm_BL (word 492) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000526;         (* arm_BL (word 5272) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000522;         (* arm_BL (word 5256) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x91024362;         (* arm_ADD X2 X27 (rvalue (word 144)) *)
  w 0x9400006f;         (* arm_BL (word 444) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400051a;         (* arm_BL (word 5224) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0x94000516;         (* arm_BL (word 5208) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x91012362;         (* arm_ADD X2 X27 (rvalue (word 72)) *)
  w 0x94000063;         (* arm_BL (word 396) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x9400005f;         (* arm_BL (word 380) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x9400050a;         (* arm_BL (word 5160) *)
  w 0xa9490760;         (* arm_LDP X0 X1 X27 (Immediate_Offset (iword (&144))) *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xa94a0f62;         (* arm_LDP X2 X3 X27 (Immediate_Offset (iword (&160))) *)
  w 0xaa030042;         (* arm_ORR X2 X2 X3 *)
  w 0xa94b1764;         (* arm_LDP X4 X5 X27 (Immediate_Offset (iword (&176))) *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0xa94c1f66;         (* arm_LDP X6 X7 X27 (Immediate_Offset (iword (&192))) *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xf9406b68;         (* arm_LDR X8 X27 (Immediate_Offset (word 208)) *)
  w 0xaa020000;         (* arm_ORR X0 X0 X2 *)
  w 0xaa060084;         (* arm_ORR X4 X4 X6 *)
  w 0xaa040000;         (* arm_ORR X0 X0 X4 *)
  w 0xaa080000;         (* arm_ORR X0 X0 X8 *)
  w 0xeb1f001f;         (* arm_CMP X0 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9405794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&0))) *)
  w 0x9a941000;         (* arm_CSEL X0 X0 X20 Condition_NE *)
  w 0x9a951021;         (* arm_CSEL X1 X1 X21 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9415794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9a941042;         (* arm_CSEL X2 X2 X20 Condition_NE *)
  w 0x9a951063;         (* arm_CSEL X3 X3 X21 Condition_NE *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9425794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&32))) *)
  w 0x9a941084;         (* arm_CSEL X4 X4 X20 Condition_NE *)
  w 0x9a9510a5;         (* arm_CSEL X5 X5 X21 Condition_NE *)
  w 0xa9431fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9435794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9a9410c6;         (* arm_CSEL X6 X6 X20 Condition_NE *)
  w 0x9a9510e7;         (* arm_CSEL X7 X7 X21 Condition_NE *)
  w 0xf94023e8;         (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  w 0xf9402394;         (* arm_LDR X20 X28 (Immediate_Offset (word 64)) *)
  w 0x9a941108;         (* arm_CSEL X8 X8 X20 Condition_NE *)
  w 0xa9522fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&288))) *)
  w 0xa944d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&72))) *)
  w 0x9a94114a;         (* arm_CSEL X10 X10 X20 Condition_NE *)
  w 0x9a95116b;         (* arm_CSEL X11 X11 X21 Condition_NE *)
  w 0xa95337ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&304))) *)
  w 0xa945d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&88))) *)
  w 0x9a94118c;         (* arm_CSEL X12 X12 X20 Condition_NE *)
  w 0x9a9511ad;         (* arm_CSEL X13 X13 X21 Condition_NE *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0xa946d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&104))) *)
  w 0x9a9411ce;         (* arm_CSEL X14 X14 X20 Condition_NE *)
  w 0x9a9511ef;         (* arm_CSEL X15 X15 X21 Condition_NE *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa947d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&120))) *)
  w 0x9a941210;         (* arm_CSEL X16 X16 X20 Condition_NE *)
  w 0x9a951231;         (* arm_CSEL X17 X17 X21 Condition_NE *)
  w 0xf940b3f3;         (* arm_LDR X19 SP (Immediate_Offset (word 352)) *)
  w 0xf9404794;         (* arm_LDR X20 X28 (Immediate_Offset (word 136)) *)
  w 0x9a941273;         (* arm_CSEL X19 X19 X20 Condition_NE *)
  w 0xa9000740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9021744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9031f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&48))) *)
  w 0xf9002348;         (* arm_STR X8 X26 (Immediate_Offset (word 64)) *)
  w 0xa904af4a;         (* arm_STP X10 X11 X26 (Immediate_Offset (iword (&72))) *)
  w 0xa905b74c;         (* arm_STP X12 X13 X26 (Immediate_Offset (iword (&88))) *)
  w 0xa906bf4e;         (* arm_STP X14 X15 X26 (Immediate_Offset (iword (&104))) *)
  w 0xa907c750;         (* arm_STP X16 X17 X26 (Immediate_Offset (iword (&120))) *)
  w 0xf9004753;         (* arm_STR X19 X26 (Immediate_Offset (word 136)) *)
  w 0xa95687e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&360))) *)
  w 0xd2800034;         (* arm_MOV X20 (rvalue (word 1)) *)
  w 0x9a941000;         (* arm_CSEL X0 X0 X20 Condition_NE *)
  w 0x9a9f1021;         (* arm_CSEL X1 X1 XZR Condition_NE *)
  w 0xa9578fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&376))) *)
  w 0x9a9f1042;         (* arm_CSEL X2 X2 XZR Condition_NE *)
  w 0x9a9f1063;         (* arm_CSEL X3 X3 XZR Condition_NE *)
  w 0xa95897e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&392))) *)
  w 0x9a9f1084;         (* arm_CSEL X4 X4 XZR Condition_NE *)
  w 0x9a9f10a5;         (* arm_CSEL X5 X5 XZR Condition_NE *)
  w 0xa9599fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&408))) *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x9a9f10e7;         (* arm_CSEL X7 X7 XZR Condition_NE *)
  w 0xf940d7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 424)) *)
  w 0x9a9f1108;         (* arm_CSEL X8 X8 XZR Condition_NE *)
  w 0xa9090740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&144))) *)
  w 0xa90a0f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&160))) *)
  w 0xa90b1744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&176))) *)
  w 0xa90c1f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&192))) *)
  w 0xf9006b48;         (* arm_STR X8 X26 (Immediate_Offset (word 208)) *)
  w 0x910803ff;         (* arm_ADD SP SP (rvalue (word 512)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xa9411825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9402047;         (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9412849;         (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&16))) *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x3dc003a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 0)) *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x3dc007a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 16)) *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x3dc00ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 32)) *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x3dc00fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 48)) *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0x3dc013a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 64)) *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0x6eb91c10;         (* arm_BIT Q16 Q0 Q25 128 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x3dc017a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 80)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x6eb91c31;         (* arm_BIT Q17 Q1 Q25 128 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0x3dc01ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 96)) *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x6eb91c52;         (* arm_BIT Q18 Q2 Q25 128 *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x3dc01fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 112)) *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0x6eb91c73;         (* arm_BIT Q19 Q3 Q25 128 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0x3dc023a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 128)) *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb91c94;         (* arm_BIT Q20 Q4 Q25 128 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0x6eb91cb5;         (* arm_BIT Q21 Q5 Q25 128 *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0x6eb91cd6;         (* arm_BIT Q22 Q6 Q25 128 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0x6eb91cf7;         (* arm_BIT Q23 Q7 Q25 128 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0x6eb91c18;         (* arm_BIT Q24 Q0 Q25 128 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x3dc027a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 144)) *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x3dc02ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 160)) *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x3dc02fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 176)) *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x3dc033a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 192)) *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0x3dc037a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 208)) *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb91c30;         (* arm_BIT Q16 Q1 Q25 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x3dc03ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 224)) *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x6eb91c51;         (* arm_BIT Q17 Q2 Q25 128 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0x3dc03fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 240)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0x6eb91c72;         (* arm_BIT Q18 Q3 Q25 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xd377d975;         (* arm_LSL X21 X11 9 *)
  w 0x3dc043a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 256)) *)
  w 0x93cbdd8b;         (* arm_EXTR X11 X12 X11 55 *)
  w 0x93ccddac;         (* arm_EXTR X12 X13 X12 55 *)
  w 0x93cdddcd;         (* arm_EXTR X13 X14 X13 55 *)
  w 0xd377fdce;         (* arm_LSR X14 X14 55 *)
  w 0x6eb91c93;         (* arm_BIT Q19 Q4 Q25 128 *)
  w 0xa9421023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9422047;         (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&32))) *)
  w 0xa9432849;         (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&48))) *)
  w 0x3dc047a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 272)) *)
  w 0xa91b43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0xa91c4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d2ff5;         (* arm_STP X21 X11 SP (Immediate_Offset (iword (&464))) *)
  w 0xa91e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&480))) *)
  w 0x6eb91cb4;         (* arm_BIT Q20 Q5 Q25 128 *)
  w 0xf900fbee;         (* arm_STR X14 SP (Immediate_Offset (word 496)) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x6eb91cd5;         (* arm_BIT Q21 Q6 Q25 128 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x6eb91cf6;         (* arm_BIT Q22 Q7 Q25 128 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x6eb91c17;         (* arm_BIT Q23 Q0 Q25 128 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0x6eb91c38;         (* arm_BIT Q24 Q1 Q25 128 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0x3dc04ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 288)) *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0x3dc04fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 304)) *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0x3dc053a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 320)) *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0x3dc057a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 336)) *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0x3dc05ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 352)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x6eb91c50;         (* arm_BIT Q16 Q2 Q25 128 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0x3dc05fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 368)) *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x6eb91c71;         (* arm_BIT Q17 Q3 Q25 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x3dc063a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 384)) *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x6eb91c92;         (* arm_BIT Q18 Q4 Q25 128 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0x3dc067a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 400)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb91cb3;         (* arm_BIT Q19 Q5 Q25 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x3dc06ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 416)) *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x6eb91cd4;         (* arm_BIT Q20 Q6 Q25 128 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0x6eb91cf5;         (* arm_BIT Q21 Q7 Q25 128 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0x6eb91c16;         (* arm_BIT Q22 Q0 Q25 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0x6eb91c37;         (* arm_BIT Q23 Q1 Q25 128 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0x6eb91c58;         (* arm_BIT Q24 Q2 Q25 128 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0x3dc06fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 432)) *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0x3dc073a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 448)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x3dc077a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 464)) *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0x3dc07ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 480)) *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x3dc07fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 496)) *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xa95b5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&432))) *)
  w 0xab17016b;         (* arm_ADDS X11 X11 X23 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x6eb91c70;         (* arm_BIT Q16 Q3 Q25 128 *)
  w 0xa91b33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&448))) *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0x3dc083a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 512)) *)
  w 0xa91c3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95d5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&464))) *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0x6eb91c91;         (* arm_BIT Q17 Q4 Q25 128 *)
  w 0xa91d43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95e5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&480))) *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0x3dc087a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 528)) *)
  w 0xa91e4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&480))) *)
  w 0xf940fbf5;         (* arm_LDR X21 SP (Immediate_Offset (word 496)) *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xf900fbf5;         (* arm_STR X21 SP (Immediate_Offset (word 496)) *)
  w 0x6eb91cb2;         (* arm_BIT Q18 Q5 Q25 128 *)
  w 0xa9405837;         (* arm_LDP X23 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xeb170063;         (* arm_SUBS X3 X3 X23 *)
  w 0xfa160084;         (* arm_SBCS X4 X4 X22 *)
  w 0xa9415837;         (* arm_LDP X23 X22 X1 (Immediate_Offset (iword (&16))) *)
  w 0x3dc08ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 544)) *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0xa9405857;         (* arm_LDP X23 X22 X2 (Immediate_Offset (iword (&0))) *)
  w 0x6eb91cd3;         (* arm_BIT Q19 Q6 Q25 128 *)
  w 0xeb0702e7;         (* arm_SUBS X7 X23 X7 *)
  w 0xfa0802c8;         (* arm_SBCS X8 X22 X8 *)
  w 0xa9415857;         (* arm_LDP X23 X22 X2 (Immediate_Offset (iword (&16))) *)
  w 0x3dc08fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 560)) *)
  w 0xfa0902e9;         (* arm_SBCS X9 X23 X9 *)
  w 0xfa0a02ca;         (* arm_SBCS X10 X22 X10 *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xca180063;         (* arm_EOR X3 X3 X24 *)
  w 0x6eb91cf4;         (* arm_BIT Q20 Q7 Q25 128 *)
  w 0xeb180063;         (* arm_SUBS X3 X3 X24 *)
  w 0xca180084;         (* arm_EOR X4 X4 X24 *)
  w 0xfa180084;         (* arm_SBCS X4 X4 X24 *)
  w 0xca1800a5;         (* arm_EOR X5 X5 X24 *)
  w 0x6eb91c15;         (* arm_BIT Q21 Q0 Q25 128 *)
  w 0xfa1800a5;         (* arm_SBCS X5 X5 X24 *)
  w 0xca1800c6;         (* arm_EOR X6 X6 X24 *)
  w 0xda1800c6;         (* arm_SBC X6 X6 X24 *)
  w 0xca1900e7;         (* arm_EOR X7 X7 X25 *)
  w 0x6eb91c36;         (* arm_BIT Q22 Q1 Q25 128 *)
  w 0xeb1900e7;         (* arm_SUBS X7 X7 X25 *)
  w 0xca190108;         (* arm_EOR X8 X8 X25 *)
  w 0xfa190108;         (* arm_SBCS X8 X8 X25 *)
  w 0xca190129;         (* arm_EOR X9 X9 X25 *)
  w 0x6eb91c57;         (* arm_BIT Q23 Q2 Q25 128 *)
  w 0xfa190129;         (* arm_SBCS X9 X9 X25 *)
  w 0xca19014a;         (* arm_EOR X10 X10 X25 *)
  w 0xda19014a;         (* arm_SBC X10 X10 X25 *)
  w 0xca180339;         (* arm_EOR X25 X25 X24 *)
  w 0x6eb91c78;         (* arm_BIT Q24 Q3 Q25 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x3dc093a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 576)) *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0x3dc097a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 592)) *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0x3dc09ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 608)) *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0x3dc09fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 624)) *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0x3dc0a3a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 640)) *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0x6eb91c90;         (* arm_BIT Q16 Q4 Q25 128 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0x3dc0a7a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 656)) *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0x6eb91cb1;         (* arm_BIT Q17 Q5 Q25 128 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc0aba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 672)) *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0x6eb91cd2;         (* arm_BIT Q18 Q6 Q25 128 *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0x3dc0afa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 688)) *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb91cf3;         (* arm_BIT Q19 Q7 Q25 128 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0x3dc0b3a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 704)) *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0x6eb91c14;         (* arm_BIT Q20 Q0 Q25 128 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0x6eb91c35;         (* arm_BIT Q21 Q1 Q25 128 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x6eb91c56;         (* arm_BIT Q22 Q2 Q25 128 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0x6eb91c77;         (* arm_BIT Q23 Q3 Q25 128 *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0x6eb91c98;         (* arm_BIT Q24 Q4 Q25 128 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0x3dc0b7a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 720)) *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x3dc0bba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 736)) *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0x3dc0bfa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 752)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0x3dc0c3a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 768)) *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0x3dc0c7a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 784)) *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x6eb91cb0;         (* arm_BIT Q16 Q5 Q25 128 *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0x3dc0cba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 800)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0x6eb91cd1;         (* arm_BIT Q17 Q6 Q25 128 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0x3dc0cfa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 816)) *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xca19016b;         (* arm_EOR X11 X11 X25 *)
  w 0xab03016b;         (* arm_ADDS X11 X11 X3 *)
  w 0x6eb91cf2;         (* arm_BIT Q18 Q7 Q25 128 *)
  w 0xca19018c;         (* arm_EOR X12 X12 X25 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xca1901ad;         (* arm_EOR X13 X13 X25 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x3dc0d3a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 832)) *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0xca1901ef;         (* arm_EOR X15 X15 X25 *)
  w 0xa95d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0x6eb91c13;         (* arm_BIT Q19 Q0 Q25 128 *)
  w 0xa95e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xf940fbf4;         (* arm_LDR X20 SP (Immediate_Offset (word 496)) *)
  w 0xba0701ef;         (* arm_ADCS X15 X15 X7 *)
  w 0xca190210;         (* arm_EOR X16 X16 X25 *)
  w 0x3dc0d7a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 848)) *)
  w 0xba080210;         (* arm_ADCS X16 X16 X8 *)
  w 0xca190231;         (* arm_EOR X17 X17 X25 *)
  w 0xba090231;         (* arm_ADCS X17 X17 X9 *)
  w 0xca190273;         (* arm_EOR X19 X19 X25 *)
  w 0x6eb91c34;         (* arm_BIT Q20 Q1 Q25 128 *)
  w 0xba0a0273;         (* arm_ADCS X19 X19 X10 *)
  w 0x9a1f0295;         (* arm_ADC X21 X20 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0x6eb91c55;         (* arm_BIT Q21 Q2 Q25 128 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0x92402339;         (* arm_AND X25 X25 (rvalue (word 511)) *)
  w 0xd377d978;         (* arm_LSL X24 X11 9 *)
  w 0x6eb91c76;         (* arm_BIT Q22 Q3 Q25 128 *)
  w 0xaa190318;         (* arm_ORR X24 X24 X25 *)
  w 0xba1800e7;         (* arm_ADCS X7 X7 X24 *)
  w 0x93cbdd98;         (* arm_EXTR X24 X12 X11 55 *)
  w 0x6eb91c97;         (* arm_BIT Q23 Q4 Q25 128 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x93ccddb8;         (* arm_EXTR X24 X13 X12 55 *)
  w 0xba180129;         (* arm_ADCS X9 X9 X24 *)
  w 0x93cdddd8;         (* arm_EXTR X24 X14 X13 55 *)
  w 0x6eb91cb8;         (* arm_BIT Q24 Q5 Q25 128 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd377fdd8;         (* arm_LSR X24 X14 55 *)
  w 0x9a140314;         (* arm_ADC X20 X24 X20 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0x9240cc77;         (* arm_AND X23 X3 (rvalue (word 4503599627370495)) *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xf940202e;         (* arm_LDR X14 X1 (Immediate_Offset (word 64)) *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0xa940304b;         (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9240cd78;         (* arm_AND X24 X11 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0x3dc0dba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 864)) *)
  w 0x93c3d098;         (* arm_EXTR X24 X4 X3 52 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x93cbd198;         (* arm_EXTR X24 X12 X11 52 *)
  w 0x3dc0dfa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 880)) *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x3dc0e3a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 896)) *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d732d8;         (* arm_EXTR X24 X22 X23 12 *)
  w 0x3dc0e7a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 912)) *)
  w 0xab1801ef;         (* arm_ADDS X15 X15 X24 *)
  w 0xa9410c25;         (* arm_LDP X5 X3 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9412c4d;         (* arm_LDP X13 X11 X2 (Immediate_Offset (iword (&16))) *)
  w 0x93c4a0b8;         (* arm_EXTR X24 X5 X4 40 *)
  w 0x3dc0eba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 928)) *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cca1b8;         (* arm_EXTR X24 X13 X12 40 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x6eb91cd0;         (* arm_BIT Q16 Q6 Q25 128 *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0x3dc0efa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 944)) *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d662f8;         (* arm_EXTR X24 X23 X22 24 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x93c57078;         (* arm_EXTR X24 X3 X5 28 *)
  w 0x6eb91cf1;         (* arm_BIT Q17 Q7 Q25 128 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x93cd7178;         (* arm_EXTR X24 X11 X13 28 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x3dc0f3a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 960)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x6eb91c12;         (* arm_BIT Q18 Q0 Q25 128 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d792d8;         (* arm_EXTR X24 X22 X23 36 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x3dc0f7a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 976)) *)
  w 0x8a110219;         (* arm_AND X25 X16 X17 *)
  w 0xa9421424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa942344c;         (* arm_LDP X12 X13 X2 (Immediate_Offset (iword (&32))) *)
  w 0x93c34098;         (* arm_EXTR X24 X4 X3 16 *)
  w 0x6eb91c33;         (* arm_BIT Q19 Q1 Q25 128 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cb4198;         (* arm_EXTR X24 X12 X11 16 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x3dc0fba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 992)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd3503eb5;         (* arm_LSL X21 X21 48 *)
  w 0x8b1502f7;         (* arm_ADD X23 X23 X21 *)
  w 0x6eb91c54;         (* arm_BIT Q20 Q2 Q25 128 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d6c2f8;         (* arm_EXTR X24 X23 X22 48 *)
  w 0x6eb91c75;         (* arm_BIT Q21 Q3 Q25 128 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x8a130339;         (* arm_AND X25 X25 X19 *)
  w 0xd344fc98;         (* arm_LSR X24 X4 4 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x6eb91c96;         (* arm_BIT Q22 Q4 Q25 128 *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0xd344fd98;         (* arm_LSR X24 X12 4 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x6eb91cb7;         (* arm_BIT Q23 Q5 Q25 128 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x6eb91cd8;         (* arm_BIT Q24 Q6 Q25 128 *)
  w 0x93d7f2d5;         (* arm_EXTR X21 X22 X23 60 *)
  w 0x93c4e0b8;         (* arm_EXTR X24 X5 X4 56 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x6efa3779;         (* arm_CMHI_VEC Q25 Q27 Q26 64 128 *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cce1b8;         (* arm_EXTR X24 X13 X12 56 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x4efc875a;         (* arm_ADD_VEC Q26 Q26 Q28 64 128 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd378deb5;         (* arm_LSL X21 X21 8 *)
  w 0x3dc0ffa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 1008)) *)
  w 0x93d522f8;         (* arm_EXTR X24 X23 X21 8 *)
  w 0xba1800e7;         (* arm_ADCS X7 X7 X24 *)
  w 0x8a070339;         (* arm_AND X25 X25 X7 *)
  w 0xa9431023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&48))) *)
  w 0x3dc103a0;         (* arm_LDR Q0 X29 (Immediate_Offset (word 1024)) *)
  w 0xa943304b;         (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&48))) *)
  w 0x93c5b078;         (* arm_EXTR X24 X3 X5 44 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x3dc107a1;         (* arm_LDR Q1 X29 (Immediate_Offset (word 1040)) *)
  w 0x93cdb178;         (* arm_EXTR X24 X11 X13 44 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x3dc10ba2;         (* arm_LDR Q2 X29 (Immediate_Offset (word 1056)) *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d752d8;         (* arm_EXTR X24 X22 X23 20 *)
  w 0x3dc10fa3;         (* arm_LDR Q3 X29 (Immediate_Offset (word 1072)) *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x8a080339;         (* arm_AND X25 X25 X8 *)
  w 0x93c38098;         (* arm_EXTR X24 X4 X3 32 *)
  w 0x6eb91cf0;         (* arm_BIT Q16 Q7 Q25 128 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cb8198;         (* arm_EXTR X24 X12 X11 32 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x3dc113a4;         (* arm_LDR Q4 X29 (Immediate_Offset (word 1088)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0x6eb91c11;         (* arm_BIT Q17 Q0 Q25 128 *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d682f8;         (* arm_EXTR X24 X23 X22 32 *)
  w 0xba180129;         (* arm_ADCS X9 X9 X24 *)
  w 0x8a090339;         (* arm_AND X25 X25 X9 *)
  w 0x3dc117a5;         (* arm_LDR Q5 X29 (Immediate_Offset (word 1104)) *)
  w 0xd354fc98;         (* arm_LSR X24 X4 20 *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0xd354fd98;         (* arm_LSR X24 X12 20 *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x6eb91c32;         (* arm_BIT Q18 Q1 Q25 128 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x3dc11ba6;         (* arm_LDR Q6 X29 (Immediate_Offset (word 1120)) *)
  w 0x93d7b2d8;         (* arm_EXTR X24 X22 X23 44 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0x8a0a0339;         (* arm_AND X25 X25 X10 *)
  w 0x9b0e7cd8;         (* arm_MUL X24 X6 X14 *)
  w 0x6eb91c53;         (* arm_BIT Q19 Q2 Q25 128 *)
  w 0xd36cfed6;         (* arm_LSR X22 X22 44 *)
  w 0x8b160318;         (* arm_ADD X24 X24 X22 *)
  w 0x9a180294;         (* arm_ADC X20 X20 X24 *)
  w 0x3dc11fa7;         (* arm_LDR Q7 X29 (Immediate_Offset (word 1136)) *)
  w 0xd349fe96;         (* arm_LSR X22 X20 9 *)
  w 0xb277da94;         (* arm_ORR X20 X20 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba1601ff;         (* arm_ADCS XZR X15 X22 *)
  w 0x6eb91c74;         (* arm_BIT Q20 Q3 Q25 128 *)
  w 0xba1f033f;         (* arm_ADCS XZR X25 XZR *)
  w 0xba1f029f;         (* arm_ADCS XZR X20 XZR *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba1f0210;         (* arm_ADCS X16 X16 XZR *)
  w 0x6eb91c95;         (* arm_BIT Q21 Q4 Q25 128 *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0273;         (* arm_ADCS X19 X19 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6eb91cb6;         (* arm_BIT Q22 Q5 Q25 128 *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0x924021f6;         (* arm_AND X22 X15 (rvalue (word 511)) *)
  w 0x6eb91cd7;         (* arm_BIT Q23 Q6 Q25 128 *)
  w 0x93cf260f;         (* arm_EXTR X15 X16 X15 9 *)
  w 0x93d02630;         (* arm_EXTR X16 X17 X16 9 *)
  w 0xa900400f;         (* arm_STP X15 X16 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93d12671;         (* arm_EXTR X17 X19 X17 9 *)
  w 0x6eb91cf8;         (* arm_BIT Q24 Q7 Q25 128 *)
  w 0x93d324f3;         (* arm_EXTR X19 X7 X19 9 *)
  w 0xa9014c11;         (* arm_STP X17 X19 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93c72507;         (* arm_EXTR X7 X8 X7 9 *)
  w 0x93c82528;         (* arm_EXTR X8 X9 X8 9 *)
  w 0x911203bd;         (* arm_ADD X29 X29 (rvalue (word 1152)) *)
  w 0xa9022007;         (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93c92549;         (* arm_EXTR X9 X10 X9 9 *)
  w 0x93ca268a;         (* arm_EXTR X10 X20 X10 9 *)
  w 0xa9032809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421c26;         (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9432428;         (* arm_LDP X8 X9 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9b087ccc;         (* arm_MUL X12 X6 X8 *)
  w 0x9b097cf1;         (* arm_MUL X17 X7 X9 *)
  w 0x9bc87cd6;         (* arm_UMULH X22 X6 X8 *)
  w 0xeb0700d7;         (* arm_SUBS X23 X6 X7 *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb08012a;         (* arm_SUBS X10 X9 X8 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x9b0a7ef0;         (* arm_MUL X16 X23 X10 *)
  w 0x9bca7eea;         (* arm_UMULH X10 X23 X10 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xca0b0210;         (* arm_EOR X16 X16 X11 *)
  w 0xca0b014a;         (* arm_EOR X10 X10 X11 *)
  w 0xab16018d;         (* arm_ADDS X13 X12 X22 *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0x9bc97cf7;         (* arm_UMULH X23 X7 X9 *)
  w 0xab1101ad;         (* arm_ADDS X13 X13 X17 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0x9a0b02f7;         (* arm_ADC X23 X23 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0xba1702f7;         (* arm_ADCS X23 X23 X23 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9b067cca;         (* arm_MUL X10 X6 X6 *)
  w 0x9b077cf0;         (* arm_MUL X16 X7 X7 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0x9bc67ccb;         (* arm_UMULH X11 X6 X6 *)
  w 0x9bc77cf1;         (* arm_UMULH X17 X7 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1f02d6;         (* arm_ADCS X22 X22 XZR *)
  w 0xba1f02f7;         (* arm_ADCS X23 X23 XZR *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x9b087d0e;         (* arm_MUL X14 X8 X8 *)
  w 0x9b097d30;         (* arm_MUL X16 X9 X9 *)
  w 0x9b097d15;         (* arm_MUL X21 X8 X9 *)
  w 0x9bc87d0f;         (* arm_UMULH X15 X8 X8 *)
  w 0x9bc97d31;         (* arm_UMULH X17 X9 X9 *)
  w 0x9bc97d14;         (* arm_UMULH X20 X8 X9 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1601ce;         (* arm_ADDS X14 X14 X22 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xf9402033;         (* arm_LDR X19 X1 (Immediate_Offset (word 64)) *)
  w 0x8b130277;         (* arm_ADD X23 X19 X19 *)
  w 0x9b137e73;         (* arm_MUL X19 X19 X19 *)
  w 0x9240cc55;         (* arm_AND X21 X2 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0x93c2d074;         (* arm_EXTR X20 X3 X2 52 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d53296;         (* arm_EXTR X22 X20 X21 12 *)
  w 0xab16014a;         (* arm_ADDS X10 X10 X22 *)
  w 0x93c3a095;         (* arm_EXTR X21 X4 X3 40 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d462b6;         (* arm_EXTR X22 X21 X20 24 *)
  w 0xba16016b;         (* arm_ADCS X11 X11 X22 *)
  w 0x93c470b4;         (* arm_EXTR X20 X5 X4 28 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d59296;         (* arm_EXTR X22 X20 X21 36 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x93c540d5;         (* arm_EXTR X21 X6 X5 16 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d4c2b6;         (* arm_EXTR X22 X21 X20 48 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xd344fcd4;         (* arm_LSR X20 X6 4 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d5f298;         (* arm_EXTR X24 X20 X21 60 *)
  w 0x93c6e0f5;         (* arm_EXTR X21 X7 X6 56 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd378df18;         (* arm_LSL X24 X24 8 *)
  w 0x93d822b6;         (* arm_EXTR X22 X21 X24 8 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0x93c7b114;         (* arm_EXTR X20 X8 X7 44 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d55296;         (* arm_EXTR X22 X20 X21 20 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0x93c88135;         (* arm_EXTR X21 X9 X8 32 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d482b6;         (* arm_EXTR X22 X21 X20 32 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xd354fd34;         (* arm_LSR X20 X9 20 *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d5b296;         (* arm_EXTR X22 X20 X21 44 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xd36cfe94;         (* arm_LSR X20 X20 44 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x93ca2575;         (* arm_EXTR X21 X11 X10 9 *)
  w 0x93cb2594;         (* arm_EXTR X20 X12 X11 9 *)
  w 0xa9005015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93cc25b5;         (* arm_EXTR X21 X13 X12 9 *)
  w 0x93cd25d4;         (* arm_EXTR X20 X14 X13 9 *)
  w 0xa9015015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93ce25f5;         (* arm_EXTR X21 X15 X14 9 *)
  w 0x93cf2614;         (* arm_EXTR X20 X16 X15 9 *)
  w 0xa9025015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93d02635;         (* arm_EXTR X21 X17 X16 9 *)
  w 0x93d12674;         (* arm_EXTR X20 X19 X17 9 *)
  w 0xa9035015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0x92402156;         (* arm_AND X22 X10 (rvalue (word 511)) *)
  w 0xd349fe73;         (* arm_LSR X19 X19 9 *)
  w 0x8b1302d6;         (* arm_ADD X22 X22 X19 *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9b047c4c;         (* arm_MUL X12 X2 X4 *)
  w 0x9b057c71;         (* arm_MUL X17 X3 X5 *)
  w 0x9bc47c56;         (* arm_UMULH X22 X2 X4 *)
  w 0xeb030057;         (* arm_SUBS X23 X2 X3 *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb0400aa;         (* arm_SUBS X10 X5 X4 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x9b0a7ef0;         (* arm_MUL X16 X23 X10 *)
  w 0x9bca7eea;         (* arm_UMULH X10 X23 X10 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xca0b0210;         (* arm_EOR X16 X16 X11 *)
  w 0xca0b014a;         (* arm_EOR X10 X10 X11 *)
  w 0xab16018d;         (* arm_ADDS X13 X12 X22 *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0x9bc57c77;         (* arm_UMULH X23 X3 X5 *)
  w 0xab1101ad;         (* arm_ADDS X13 X13 X17 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0x9a0b02f7;         (* arm_ADC X23 X23 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0xba1702f7;         (* arm_ADCS X23 X23 X23 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9b027c4a;         (* arm_MUL X10 X2 X2 *)
  w 0x9b037c70;         (* arm_MUL X16 X3 X3 *)
  w 0x9b037c55;         (* arm_MUL X21 X2 X3 *)
  w 0x9bc27c4b;         (* arm_UMULH X11 X2 X2 *)
  w 0x9bc37c71;         (* arm_UMULH X17 X3 X3 *)
  w 0x9bc37c54;         (* arm_UMULH X20 X2 X3 *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1f02d6;         (* arm_ADCS X22 X22 XZR *)
  w 0xba1f02f7;         (* arm_ADCS X23 X23 XZR *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x9b047c8e;         (* arm_MUL X14 X4 X4 *)
  w 0x9b057cb0;         (* arm_MUL X16 X5 X5 *)
  w 0x9b057c95;         (* arm_MUL X21 X4 X5 *)
  w 0x9bc47c8f;         (* arm_UMULH X15 X4 X4 *)
  w 0x9bc57cb1;         (* arm_UMULH X17 X5 X5 *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1601ce;         (* arm_ADDS X14 X14 X22 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xa9405015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0xab0a02b5;         (* arm_ADDS X21 X21 X10 *)
  w 0xba0b0294;         (* arm_ADCS X20 X20 X11 *)
  w 0xa9005015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9415015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba0c02b5;         (* arm_ADCS X21 X21 X12 *)
  w 0xba0d0294;         (* arm_ADCS X20 X20 X13 *)
  w 0xa9015015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9425015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02b5;         (* arm_ADCS X21 X21 X14 *)
  w 0xba0f0294;         (* arm_ADCS X20 X20 X15 *)
  w 0xa9025015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9435015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0xba1002b5;         (* arm_ADCS X21 X21 X16 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xa9035015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf9402016;         (* arm_LDR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9b067c4a;         (* arm_MUL X10 X2 X6 *)
  w 0x9b077c6e;         (* arm_MUL X14 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9bc67c51;         (* arm_UMULH X17 X2 X6 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0x9bc77c71;         (* arm_UMULH X17 X3 X7 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9bc87c91;         (* arm_UMULH X17 X4 X8 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc97cb1;         (* arm_UMULH X17 X5 X9 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab0a01cb;         (* arm_ADDS X11 X14 X10 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0x9a1103f1;         (* arm_ADC X17 XZR X17 *)
  w 0xab0a01cc;         (* arm_ADDS X12 X14 X10 *)
  w 0xba0b01ed;         (* arm_ADCS X13 X15 X11 *)
  w 0xba0e020e;         (* arm_ADCS X14 X16 X14 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba1003f0;         (* arm_ADCS X16 XZR X16 *)
  w 0x9a1103f1;         (* arm_ADC X17 XZR X17 *)
  w 0xeb050096;         (* arm_SUBS X22 X4 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb080134;         (* arm_SUBS X20 X9 X8 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb030056;         (* arm_SUBS X22 X2 X3 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb0600f4;         (* arm_SUBS X20 X7 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba15016b;         (* arm_ADCS X11 X11 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba14018c;         (* arm_ADCS X12 X12 X20 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb050076;         (* arm_SUBS X22 X3 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb070134;         (* arm_SUBS X20 X9 X7 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb040056;         (* arm_SUBS X22 X2 X4 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb060114;         (* arm_SUBS X20 X8 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba15018c;         (* arm_ADCS X12 X12 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ad;         (* arm_ADCS X13 X13 X20 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb050056;         (* arm_SUBS X22 X2 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb060134;         (* arm_SUBS X20 X9 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ad;         (* arm_ADCS X13 X13 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ce;         (* arm_ADCS X14 X14 X20 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb040076;         (* arm_SUBS X22 X3 X4 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb070114;         (* arm_SUBS X20 X8 X7 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ad;         (* arm_ADCS X13 X13 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ce;         (* arm_ADCS X14 X14 X20 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xa9405015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93ce21e2;         (* arm_EXTR X2 X15 X14 8 *)
  w 0xab150042;         (* arm_ADDS X2 X2 X21 *)
  w 0x93cf2203;         (* arm_EXTR X3 X16 X15 8 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0xa9415015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93d02224;         (* arm_EXTR X4 X17 X16 8 *)
  w 0xba150084;         (* arm_ADCS X4 X4 X21 *)
  w 0x8a040076;         (* arm_AND X22 X3 X4 *)
  w 0xd348fe25;         (* arm_LSR X5 X17 8 *)
  w 0xba1400a5;         (* arm_ADCS X5 X5 X20 *)
  w 0x8a0502d6;         (* arm_AND X22 X22 X5 *)
  w 0xa9425015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xd37ff946;         (* arm_LSL X6 X10 1 *)
  w 0xba1500c6;         (* arm_ADCS X6 X6 X21 *)
  w 0x8a0602d6;         (* arm_AND X22 X22 X6 *)
  w 0x93cafd67;         (* arm_EXTR X7 X11 X10 63 *)
  w 0xba1400e7;         (* arm_ADCS X7 X7 X20 *)
  w 0x8a0702d6;         (* arm_AND X22 X22 X7 *)
  w 0xa9435015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0x93cbfd88;         (* arm_EXTR X8 X12 X11 63 *)
  w 0xba150108;         (* arm_ADCS X8 X8 X21 *)
  w 0x8a0802d6;         (* arm_AND X22 X22 X8 *)
  w 0x93ccfda9;         (* arm_EXTR X9 X13 X12 63 *)
  w 0xba140129;         (* arm_ADCS X9 X9 X20 *)
  w 0x8a0902d6;         (* arm_AND X22 X22 X9 *)
  w 0xf9402015;         (* arm_LDR X21 X0 (Immediate_Offset (word 64)) *)
  w 0x93cdfdca;         (* arm_EXTR X10 X14 X13 63 *)
  w 0x9240214a;         (* arm_AND X10 X10 (rvalue (word 511)) *)
  w 0x9a0a02aa;         (* arm_ADC X10 X21 X10 *)
  w 0xd349fd54;         (* arm_LSR X20 X10 9 *)
  w 0xb277d94a;         (* arm_ORR X10 X10 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba14005f;         (* arm_ADCS XZR X2 X20 *)
  w 0xba1f02df;         (* arm_ADCS XZR X22 XZR *)
  w 0xba1f015f;         (* arm_ADCS XZR X10 XZR *)
  w 0xba140042;         (* arm_ADCS X2 X2 X20 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9240214a;         (* arm_AND X10 X10 (rvalue (word 511)) *)
  w 0xa9000c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200a;         (* arm_STR X10 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9420c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa943302b;         (* arm_LDP X11 X12 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9430c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940202d;         (* arm_LDR X13 X1 (Immediate_Offset (word 64)) *)
  w 0xf9402044;         (* arm_LDR X4 X2 (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9001805;         (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9012007;         (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa903300b;         (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200d;         (* arm_STR X13 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10803ff;         (* arm_SUB SP SP (rvalue (word 512)) *)
  w 0xaa0003fb;         (* arm_MOV X27 X0 *)
  w 0xaa0103fc;         (* arm_MOV X28 X1 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x91024381;         (* arm_ADD X1 X28 (rvalue (word 144)) *)
  w 0x9400046a;         (* arm_BL (word 4520) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x91012381;         (* arm_ADD X1 X28 (rvalue (word 72)) *)
  w 0x94000467;         (* arm_BL (word 4508) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0400a5;         (* arm_ADCS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xa943338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xf940238d;         (* arm_LDR X13 X28 (Immediate_Offset (word 64)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0x9a0401ad;         (* arm_ADC X13 X13 X4 *)
  w 0xf10801a4;         (* arm_SUBS X4 X13 (rvalue (word 512)) *)
  w 0xda9f33e4;         (* arm_CSETM X4 Condition_CS *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92770084;         (* arm_AND X4 X4 (rvalue (word 512)) *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xda0401ad;         (* arm_SBC X13 X13 X4 *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa943338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940238d;         (* arm_LDR X13 X28 (Immediate_Offset (word 64)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9142be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&336))) *)
  w 0xf900b3ed;         (* arm_STR X13 SP (Immediate_Offset (word 352)) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000179;         (* arm_BL (word 1508) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xa9449b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&72))) *)
  w 0xa9490f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&144))) *)
  w 0xba0400a5;         (* arm_ADCS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa945a387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&88))) *)
  w 0xa94a0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&160))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa946ab89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&104))) *)
  w 0xa94b0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&176))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xa947b38b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&120))) *)
  w 0xa94c0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&192))) *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xf940478d;         (* arm_LDR X13 X28 (Immediate_Offset (word 136)) *)
  w 0xf9406b84;         (* arm_LDR X4 X28 (Immediate_Offset (word 208)) *)
  w 0x9a0401ad;         (* arm_ADC X13 X13 X4 *)
  w 0xf10801a4;         (* arm_SUBS X4 X13 (rvalue (word 512)) *)
  w 0xda9f33e4;         (* arm_CSETM X4 Condition_CS *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92770084;         (* arm_AND X4 X4 (rvalue (word 512)) *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xda0401ad;         (* arm_SBC X13 X13 X4 *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x940003f4;         (* arm_BL (word 4048) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x91000381;         (* arm_ADD X1 X28 (rvalue (word 0)) *)
  w 0x910123e2;         (* arm_ADD X2 SP (rvalue (word 72)) *)
  w 0x9400014d;         (* arm_BL (word 1332) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x940003ed;         (* arm_BL (word 4020) *)
  w 0xa94d9fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&216))) *)
  w 0xd2800181;         (* arm_MOV X1 (rvalue (word 12)) *)
  w 0x9b067c23;         (* arm_MUL X3 X1 X6 *)
  w 0x9b077c24;         (* arm_MUL X4 X1 X7 *)
  w 0x9bc67c26;         (* arm_UMULH X6 X1 X6 *)
  w 0xab060084;         (* arm_ADDS X4 X4 X6 *)
  w 0x9bc77c27;         (* arm_UMULH X7 X1 X7 *)
  w 0xa94ea7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&232))) *)
  w 0x9b087c25;         (* arm_MUL X5 X1 X8 *)
  w 0x9b097c26;         (* arm_MUL X6 X1 X9 *)
  w 0x9bc87c28;         (* arm_UMULH X8 X1 X8 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9bc97c29;         (* arm_UMULH X9 X1 X9 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xa94fafea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&248))) *)
  w 0x9b0a7c27;         (* arm_MUL X7 X1 X10 *)
  w 0x9b0b7c28;         (* arm_MUL X8 X1 X11 *)
  w 0x9bca7c2a;         (* arm_UMULH X10 X1 X10 *)
  w 0xba0900e7;         (* arm_ADCS X7 X7 X9 *)
  w 0x9bcb7c2b;         (* arm_UMULH X11 X1 X11 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0xa950b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&264))) *)
  w 0x9b0c7c29;         (* arm_MUL X9 X1 X12 *)
  w 0x9b0d7c2a;         (* arm_MUL X10 X1 X13 *)
  w 0x9bcc7c2c;         (* arm_UMULH X12 X1 X12 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x9bcd7c2d;         (* arm_UMULH X13 X1 X13 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xf9408fee;         (* arm_LDR X14 SP (Immediate_Offset (word 280)) *)
  w 0x9b0e7c2b;         (* arm_MUL X11 X1 X14 *)
  w 0x9a0d016b;         (* arm_ADC X11 X11 X13 *)
  w 0xd2800121;         (* arm_MOV X1 (rvalue (word 9)) *)
  w 0xa95b57f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&432))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0x9b147c20;         (* arm_MUL X0 X1 X20 *)
  w 0x9bd47c34;         (* arm_UMULH X20 X1 X20 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x9b157c20;         (* arm_MUL X0 X1 X21 *)
  w 0x9bd57c35;         (* arm_UMULH X21 X1 X21 *)
  w 0xba000084;         (* arm_ADCS X4 X4 X0 *)
  w 0xa95c5ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&448))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x9b167c20;         (* arm_MUL X0 X1 X22 *)
  w 0x9bd67c36;         (* arm_UMULH X22 X1 X22 *)
  w 0xba0000a5;         (* arm_ADCS X5 X5 X0 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x9b177c20;         (* arm_MUL X0 X1 X23 *)
  w 0x9bd77c37;         (* arm_UMULH X23 X1 X23 *)
  w 0xba0000c6;         (* arm_ADCS X6 X6 X0 *)
  w 0xa95d4ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&464))) *)
  w 0xaa3103f1;         (* arm_MVN X17 X17 *)
  w 0x9b117c20;         (* arm_MUL X0 X1 X17 *)
  w 0x9bd17c31;         (* arm_UMULH X17 X1 X17 *)
  w 0xba0000e7;         (* arm_ADCS X7 X7 X0 *)
  w 0xaa3303f3;         (* arm_MVN X19 X19 *)
  w 0x9b137c20;         (* arm_MUL X0 X1 X19 *)
  w 0x9bd37c33;         (* arm_UMULH X19 X1 X19 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0xa95e43e2;         (* arm_LDP X2 X16 SP (Immediate_Offset (iword (&480))) *)
  w 0xaa2203e2;         (* arm_MVN X2 X2 *)
  w 0x9b027c20;         (* arm_MUL X0 X1 X2 *)
  w 0x9bc27c22;         (* arm_UMULH X2 X1 X2 *)
  w 0xba000129;         (* arm_ADCS X9 X9 X0 *)
  w 0xaa3003f0;         (* arm_MVN X16 X16 *)
  w 0x9b107c20;         (* arm_MUL X0 X1 X16 *)
  w 0x9bd07c30;         (* arm_UMULH X16 X1 X16 *)
  w 0xba00014a;         (* arm_ADCS X10 X10 X0 *)
  w 0xf940fbe0;         (* arm_LDR X0 SP (Immediate_Offset (word 496)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x9b007c20;         (* arm_MUL X0 X1 X0 *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xab140084;         (* arm_ADDS X4 X4 X20 *)
  w 0xba1500a5;         (* arm_ADCS X5 X5 X21 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xba1700e7;         (* arm_ADCS X7 X7 X23 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xba130129;         (* arm_ADCS X9 X9 X19 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0x9a10016b;         (* arm_ADC X11 X11 X16 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa91b13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa91e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xf900fbeb;         (* arm_STR X11 SP (Immediate_Offset (word 496)) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9542be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa95533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940b3ed;         (* arm_LDR X13 SP (Immediate_Offset (word 352)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x9400035d;         (* arm_BL (word 3444) *)
  w 0xa9569be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa9448fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&72))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa957a3e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa9458fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&88))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa958abe9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa9468fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&104))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa959b3eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xa9478fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&120))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940d7ed;         (* arm_LDR X13 SP (Immediate_Offset (word 424)) *)
  w 0xf94047e4;         (* arm_LDR X4 SP (Immediate_Offset (word 136)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9091b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&144))) *)
  w 0xa90a2367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&160))) *)
  w 0xa90b2b69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&176))) *)
  w 0xa90c336b;         (* arm_STP X11 X12 X27 (Immediate_Offset (iword (&192))) *)
  w 0xf9006b6d;         (* arm_STR X13 X27 (Immediate_Offset (word 208)) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000094;         (* arm_BL (word 592) *)
  w 0xa94d9fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&216))) *)
  w 0xd37ef4c3;         (* arm_LSL X3 X6 2 *)
  w 0x93c6f8e4;         (* arm_EXTR X4 X7 X6 62 *)
  w 0xa94ea7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&232))) *)
  w 0x93c7f905;         (* arm_EXTR X5 X8 X7 62 *)
  w 0x93c8f926;         (* arm_EXTR X6 X9 X8 62 *)
  w 0xa94fafea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&248))) *)
  w 0x93c9f947;         (* arm_EXTR X7 X10 X9 62 *)
  w 0x93caf968;         (* arm_EXTR X8 X11 X10 62 *)
  w 0xa950b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&264))) *)
  w 0x93cbf989;         (* arm_EXTR X9 X12 X11 62 *)
  w 0x93ccf9aa;         (* arm_EXTR X10 X13 X12 62 *)
  w 0xf9408fee;         (* arm_LDR X14 SP (Immediate_Offset (word 280)) *)
  w 0x93cdf9cb;         (* arm_EXTR X11 X14 X13 62 *)
  w 0xa95b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&432))) *)
  w 0xaa2003e0;         (* arm_MVN X0 X0 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xfa010084;         (* arm_SBCS X4 X4 X1 *)
  w 0xa95c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&448))) *)
  w 0xfa0000a5;         (* arm_SBCS X5 X5 X0 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xfa0100c6;         (* arm_SBCS X6 X6 X1 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xa95d07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0000e7;         (* arm_SBCS X7 X7 X0 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xfa010108;         (* arm_SBCS X8 X8 X1 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xa95e07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&480))) *)
  w 0xfa000129;         (* arm_SBCS X9 X9 X0 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xfa01014a;         (* arm_SBCS X10 X10 X1 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xf940fbe0;         (* arm_LDR X0 SP (Immediate_Offset (word 496)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa9001363;         (* arm_STP X3 X4 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9011b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9022367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&32))) *)
  w 0xa9032b69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&48))) *)
  w 0xf900236b;         (* arm_STR X11 X27 (Immediate_Offset (word 64)) *)
  w 0xa9569fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&360))) *)
  w 0xd37ff8c3;         (* arm_LSL X3 X6 1 *)
  w 0xab060063;         (* arm_ADDS X3 X3 X6 *)
  w 0x93c6fce4;         (* arm_EXTR X4 X7 X6 63 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xa957a7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&376))) *)
  w 0x93c7fd05;         (* arm_EXTR X5 X8 X7 63 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x93c8fd26;         (* arm_EXTR X6 X9 X8 63 *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0xa958afea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&392))) *)
  w 0x93c9fd47;         (* arm_EXTR X7 X10 X9 63 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0x93cafd68;         (* arm_EXTR X8 X11 X10 63 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xa959b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&408))) *)
  w 0x93cbfd89;         (* arm_EXTR X9 X12 X11 63 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x93ccfdaa;         (* arm_EXTR X10 X13 X12 63 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xf940d7ee;         (* arm_LDR X14 SP (Immediate_Offset (word 424)) *)
  w 0x93cdfdcb;         (* arm_EXTR X11 X14 X13 63 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0xa95257f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&288))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0xd37df280;         (* arm_LSL X0 X20 3 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x93d4f6a0;         (* arm_EXTR X0 X21 X20 61 *)
  w 0xba000084;         (* arm_ADCS X4 X4 X0 *)
  w 0xa9535ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&304))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x93d5f6c0;         (* arm_EXTR X0 X22 X21 61 *)
  w 0xba0000a5;         (* arm_ADCS X5 X5 X0 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x93d6f6e0;         (* arm_EXTR X0 X23 X22 61 *)
  w 0xba0000c6;         (* arm_ADCS X6 X6 X0 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xa95457f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&320))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0x93d7f680;         (* arm_EXTR X0 X20 X23 61 *)
  w 0xba0000e7;         (* arm_ADCS X7 X7 X0 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x93d4f6a0;         (* arm_EXTR X0 X21 X20 61 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xa9555ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&336))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x93d5f6c0;         (* arm_EXTR X0 X22 X21 61 *)
  w 0xba000129;         (* arm_ADCS X9 X9 X0 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x93d6f6e0;         (* arm_EXTR X0 X23 X22 61 *)
  w 0xba00014a;         (* arm_ADCS X10 X10 X0 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xf940b3e0;         (* arm_LDR X0 SP (Immediate_Offset (word 352)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x93d7f400;         (* arm_EXTR X0 X0 X23 61 *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa9049363;         (* arm_STP X3 X4 X27 (Immediate_Offset (iword (&72))) *)
  w 0xa9059b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&88))) *)
  w 0xa906a367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&104))) *)
  w 0xa907ab69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&120))) *)
  w 0xf900476b;         (* arm_STR X11 X27 (Immediate_Offset (word 136)) *)
  w 0x910803ff;         (* arm_ADD SP SP (rvalue (word 512)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10143ff;         (* arm_SUB SP SP (rvalue (word 80)) *)
  w 0x3dc00046;         (* arm_LDR Q6 X2 (Immediate_Offset (word 0)) *)
  w 0xa941442a;         (* arm_LDP X10 X17 X1 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x3dc00850;         (* arm_LDR Q16 X2 (Immediate_Offset (word 32)) *)
  w 0xa9415045;         (* arm_LDP X5 X20 X2 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0x6f00e5ff;         (* arm_MOVI Q31 (word 4294967295) *)
  w 0x4e8658d1;         (* arm_UZP2 Q17 Q6 Q6 32 *)
  w 0x4ea008c7;         (* arm_REV64_VEC Q7 Q6 32 *)
  w 0xa940542f;         (* arm_LDP X15 X21 X1 (Immediate_Offset (iword (&0))) *)
  w 0x0ea128d9;         (* arm_XTN Q25 Q6 32 *)
  w 0x0ea12896;         (* arm_XTN Q22 Q4 32 *)
  w 0xeb11014e;         (* arm_SUBS X14 X10 X17 *)
  w 0x4ea49ce7;         (* arm_MUL_VEC Q7 Q7 Q4 32 128 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x4ea00a03;         (* arm_REV64_VEC Q3 Q16 32 *)
  w 0x0ea12a01;         (* arm_XTN Q1 Q16 32 *)
  w 0xa940404d;         (* arm_LDP X13 X16 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0x4e905a10;         (* arm_UZP2 Q16 Q16 Q16 32 *)
  w 0x6ea028fa;         (* arm_UADDLP Q26 Q7 32 *)
  w 0xda8e25c4;         (* arm_CNEG X4 X14 Condition_CC *)
  w 0xeb1501f8;         (* arm_SUBS X24 X15 X21 *)
  w 0x0ea12845;         (* arm_XTN Q5 Q2 32 *)
  w 0x4ea29c7c;         (* arm_MUL_VEC Q28 Q3 Q2 32 128 *)
  w 0x4f60575a;         (* arm_SHL_VEC Q26 Q26 32 64 128 *)
  w 0x9b147e36;         (* arm_MUL X22 X17 X20 *)
  w 0x2eb9c2d4;         (* arm_UMULL_VEC Q20 Q22 Q25 32 *)
  w 0x4e845886;         (* arm_UZP2 Q6 Q4 Q4 32 *)
  w 0x2eb1c2d2;         (* arm_UMULL_VEC Q18 Q22 Q17 32 *)
  w 0x4e825844;         (* arm_UZP2 Q4 Q2 Q2 32 *)
  w 0xda98270e;         (* arm_CNEG X14 X24 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0x9bd47e2b;         (* arm_UMULH X11 X17 X20 *)
  w 0x6f601692;         (* arm_USRA_VEC Q18 Q20 32 64 128 *)
  w 0x6ea02b87;         (* arm_UADDLP Q7 Q28 32 *)
  w 0xeb0d0213;         (* arm_SUBS X19 X16 X13 *)
  w 0x2eb982da;         (* arm_UMLAL_VEC Q26 Q22 Q25 32 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x4f6054fc;         (* arm_SHL_VEC Q28 Q7 32 64 128 *)
  w 0x2ea1c0a7;         (* arm_UMULL_VEC Q7 Q5 Q1 32 *)
  w 0x2eb0c0be;         (* arm_UMULL_VEC Q30 Q5 Q16 32 *)
  w 0xda8720e6;         (* arm_CINV X6 X7 Condition_CC *)
  w 0x9b137dd9;         (* arm_MUL X25 X14 X19 *)
  w 0x2ea180bc;         (* arm_UMLAL_VEC Q28 Q5 Q1 32 *)
  w 0x2eb1c0d5;         (* arm_UMULL_VEC Q21 Q6 Q17 32 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0x6f6014fe;         (* arm_USRA_VEC Q30 Q7 32 64 128 *)
  w 0xeb050289;         (* arm_SUBS X9 X20 X5 *)
  w 0x4e3f1e5d;         (* arm_AND_VEC Q29 Q18 Q31 128 *)
  w 0xda882117;         (* arm_CINV X23 X8 Condition_CC *)
  w 0x4e183f48;         (* arm_UMOV X8 Q26 1 8 *)
  w 0xda89252c;         (* arm_CNEG X12 X9 Condition_CC *)
  w 0x6f601655;         (* arm_USRA_VEC Q21 Q18 32 64 128 *)
  w 0x2eb980dd;         (* arm_UMLAL_VEC Q29 Q6 Q25 32 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x2eb0c092;         (* arm_UMULL_VEC Q18 Q4 Q16 32 *)
  w 0x6f00e5f9;         (* arm_MOVI Q25 (word 4294967295) *)
  w 0xca0601c9;         (* arm_EOR X9 X14 X6 *)
  w 0x4e391fc7;         (* arm_AND_VEC Q7 Q30 Q25 128 *)
  w 0x6f6017b5;         (* arm_USRA_VEC Q21 Q29 32 64 128 *)
  w 0x9bc57d47;         (* arm_UMULH X7 X10 X5 *)
  w 0x6f6017d2;         (* arm_USRA_VEC Q18 Q30 32 64 128 *)
  w 0x2ea18087;         (* arm_UMLAL_VEC Q7 Q4 Q1 32 *)
  w 0x4e083eb3;         (* arm_UMOV X19 Q21 0 8 *)
  w 0x9bcc7c83;         (* arm_UMULH X3 X4 X12 *)
  w 0x4e183eae;         (* arm_UMOV X14 Q21 1 8 *)
  w 0x6f6014f2;         (* arm_USRA_VEC Q18 Q7 32 64 128 *)
  w 0xab130104;         (* arm_ADDS X4 X8 X19 *)
  w 0x4e083f48;         (* arm_UMOV X8 Q26 0 8 *)
  w 0xba0e0353;         (* arm_ADCS X19 X26 X14 *)
  w 0xba0702ce;         (* arm_ADCS X14 X22 X7 *)
  w 0x9a1f016c;         (* arm_ADC X12 X11 XZR *)
  w 0xab08008b;         (* arm_ADDS X11 X4 X8 *)
  w 0xba04027a;         (* arm_ADCS X26 X19 X4 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca170304;         (* arm_EOR X4 X24 X23 *)
  w 0xba0e018e;         (* arm_ADCS X14 X12 X14 *)
  w 0xca060327;         (* arm_EOR X7 X25 X6 *)
  w 0x9a0c03f9;         (* arm_ADC X25 XZR X12 *)
  w 0xca170073;         (* arm_EOR X19 X3 X23 *)
  w 0xab080343;         (* arm_ADDS X3 X26 X8 *)
  w 0xba0b02d8;         (* arm_ADCS X24 X22 X11 *)
  w 0xba1a01cc;         (* arm_ADCS X12 X14 X26 *)
  w 0xba160336;         (* arm_ADCS X22 X25 X22 *)
  w 0xba0e03fa;         (* arm_ADCS X26 XZR X14 *)
  w 0x9a1903ee;         (* arm_ADC X14 XZR X25 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0xba130353;         (* arm_ADCS X19 X26 X19 *)
  w 0x9a1701d9;         (* arm_ADC X25 X14 X23 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25d7;         (* arm_CNEG X23 X14 Condition_CC *)
  w 0xda9f23fa;         (* arm_CSETM X26 Condition_CC *)
  w 0xeb100284;         (* arm_SUBS X4 X20 X16 *)
  w 0xda84248e;         (* arm_CNEG X14 X4 Condition_CC *)
  w 0xda9a2344;         (* arm_CINV X4 X26 Condition_CC *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b0e7ee7;         (* arm_MUL X7 X23 X14 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0xba06031a;         (* arm_ADCS X26 X24 X6 *)
  w 0x9bce7ee3;         (* arm_UMULH X3 X23 X14 *)
  w 0xba06018e;         (* arm_ADCS X14 X12 X6 *)
  w 0xba0602d6;         (* arm_ADCS X22 X22 X6 *)
  w 0xba06026c;         (* arm_ADCS X12 X19 X6 *)
  w 0x93c8dd78;         (* arm_EXTR X24 X11 X8 55 *)
  w 0x9a060326;         (* arm_ADC X6 X25 X6 *)
  w 0xeb1101f3;         (* arm_SUBS X19 X15 X17 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xda932677;         (* arm_CNEG X23 X19 Condition_CC *)
  w 0xeb0d0293;         (* arm_SUBS X19 X20 X13 *)
  w 0xd377d919;         (* arm_LSL X25 X8 9 *)
  w 0xca0400e8;         (* arm_EOR X8 X7 X4 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x9bd47ee7;         (* arm_UMULH X7 X23 X20 *)
  w 0xda912233;         (* arm_CINV X19 X17 Condition_CC *)
  w 0xeb0a01f1;         (* arm_SUBS X17 X15 X10 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xa90263f9;         (* arm_STP X25 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xeb0d00b9;         (* arm_SUBS X25 X5 X13 *)
  w 0xda99272d;         (* arm_CNEG X13 X25 Condition_CC *)
  w 0xda8f21ef;         (* arm_CINV X15 X15 Condition_CC *)
  w 0x9b0d7f19;         (* arm_MUL X25 X24 X13 *)
  w 0xeb0a02b5;         (* arm_SUBS X21 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xeb1000b5;         (* arm_SUBS X21 X5 X16 *)
  w 0x9bcd7f0d;         (* arm_UMULH X13 X24 X13 *)
  w 0xda9722ea;         (* arm_CINV X10 X23 Condition_CC *)
  w 0xda9526b7;         (* arm_CNEG X23 X21 Condition_CC *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba0801ce;         (* arm_ADCS X14 X14 X8 *)
  w 0xca040075;         (* arm_EOR X21 X3 X4 *)
  w 0xba1502d5;         (* arm_ADCS X21 X22 X21 *)
  w 0xca130285;         (* arm_EOR X5 X20 X19 *)
  w 0xba040198;         (* arm_ADCS X24 X12 X4 *)
  w 0x9b177e2c;         (* arm_MUL X12 X17 X23 *)
  w 0xca0f0328;         (* arm_EOR X8 X25 X15 *)
  w 0x9a0400d9;         (* arm_ADC X25 X6 X4 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba080126;         (* arm_ADCS X6 X9 X8 *)
  w 0xa9432054;         (* arm_LDP X20 X8 X2 (Immediate_Offset (iword (&48))) *)
  w 0xca0f01a9;         (* arm_EOR X9 X13 X15 *)
  w 0xba090344;         (* arm_ADCS X4 X26 X9 *)
  w 0x9bd77e3a;         (* arm_UMULH X26 X17 X23 *)
  w 0xa9433431;         (* arm_LDP X17 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba0f01c9;         (* arm_ADCS X9 X14 X15 *)
  w 0xba0f02b0;         (* arm_ADCS X16 X21 X15 *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0xca1300f5;         (* arm_EOR X21 X7 X19 *)
  w 0x9b147e37;         (* arm_MUL X23 X17 X20 *)
  w 0x9a0f0338;         (* arm_ADC X24 X25 X15 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba050087;         (* arm_ADCS X7 X4 X5 *)
  w 0xba150129;         (* arm_ADCS X9 X9 X21 *)
  w 0x9bc87da3;         (* arm_UMULH X3 X13 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca0a0185;         (* arm_EOR X5 X12 X10 *)
  w 0x9a13030c;         (* arm_ADC X12 X24 X19 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xba0500f3;         (* arm_ADCS X19 X7 X5 *)
  w 0xca0a034e;         (* arm_EOR X14 X26 X10 *)
  w 0x4e183f87;         (* arm_UMOV X7 Q28 1 8 *)
  w 0xba0e0138;         (* arm_ADCS X24 X9 X14 *)
  w 0x93c6de64;         (* arm_EXTR X4 X19 X6 55 *)
  w 0x9bd47e2f;         (* arm_UMULH X15 X17 X20 *)
  w 0x4e183e4e;         (* arm_UMOV X14 Q18 1 8 *)
  w 0xd377fe69;         (* arm_LSR X9 X19 55 *)
  w 0xba0a0205;         (* arm_ADCS X5 X16 X10 *)
  w 0x4e083e50;         (* arm_UMOV X16 Q18 0 8 *)
  w 0xba0a02d3;         (* arm_ADCS X19 X22 X10 *)
  w 0xf90023e9;         (* arm_STR X9 SP (Immediate_Offset (word 64)) *)
  w 0x93cbdcd9;         (* arm_EXTR X25 X6 X11 55 *)
  w 0x9a0a0195;         (* arm_ADC X21 X12 X10 *)
  w 0xeb0d023a;         (* arm_SUBS X26 X17 X13 *)
  w 0xa90313f9;         (* arm_STP X25 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90157f3;         (* arm_STP X19 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xda9a2744;         (* arm_CNEG X4 X26 Condition_CC *)
  w 0x9b087db3;         (* arm_MUL X19 X13 X8 *)
  w 0xeb14010b;         (* arm_SUBS X11 X8 X20 *)
  w 0xa90017f8;         (* arm_STP X24 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422835;         (* arm_LDP X21 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xda8620cc;         (* arm_CINV X12 X6 Condition_CC *)
  w 0xda8b2566;         (* arm_CNEG X6 X11 Condition_CC *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0x9bc67c99;         (* arm_UMULH X25 X4 X6 *)
  w 0xab1000f6;         (* arm_ADDS X22 X7 X16 *)
  w 0xa9421450;         (* arm_LDP X16 X5 X2 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba0f026b;         (* arm_ADCS X11 X19 X15 *)
  w 0x9a1f0078;         (* arm_ADC X24 X3 XZR *)
  w 0xab0902c3;         (* arm_ADDS X3 X22 X9 *)
  w 0xba1601cf;         (* arm_ADCS X15 X14 X22 *)
  w 0x9b067c96;         (* arm_MUL X22 X4 X6 *)
  w 0xba0e0166;         (* arm_ADCS X6 X11 X14 *)
  w 0xba0b0304;         (* arm_ADCS X4 X24 X11 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0x9a1803fa;         (* arm_ADC X26 XZR X24 *)
  w 0xeb0a02a7;         (* arm_SUBS X7 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda8724f3;         (* arm_CNEG X19 X7 Condition_CC *)
  w 0xeb1000b8;         (* arm_SUBS X24 X5 X16 *)
  w 0xda98270b;         (* arm_CNEG X11 X24 Condition_CC *)
  w 0xda9722e7;         (* arm_CINV X7 X23 Condition_CC *)
  w 0xab0901f9;         (* arm_ADDS X25 X15 X9 *)
  w 0xca0c02d7;         (* arm_EOR X23 X22 X12 *)
  w 0xba0300d6;         (* arm_ADCS X22 X6 X3 *)
  w 0x9b0b7e78;         (* arm_MUL X24 X19 X11 *)
  w 0xba0f008f;         (* arm_ADCS X15 X4 X15 *)
  w 0xba060346;         (* arm_ADCS X6 X26 X6 *)
  w 0x9bcb7e73;         (* arm_UMULH X19 X19 X11 *)
  w 0xba0403eb;         (* arm_ADCS X11 XZR X4 *)
  w 0x9a1a03fa;         (* arm_ADC X26 XZR X26 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba1700c4;         (* arm_ADCS X4 X6 X23 *)
  w 0xca070306;         (* arm_EOR X6 X24 X7 *)
  w 0xba0e016e;         (* arm_ADCS X14 X11 X14 *)
  w 0x9a0c035a;         (* arm_ADC X26 X26 X12 *)
  w 0xeb0d014b;         (* arm_SUBS X11 X10 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xca070273;         (* arm_EOR X19 X19 X7 *)
  w 0xeb050118;         (* arm_SUBS X24 X8 X5 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0x9b187d97;         (* arm_MUL X23 X12 X24 *)
  w 0xba130339;         (* arm_ADCS X25 X25 X19 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0x9bd87d93;         (* arm_UMULH X19 X12 X24 *)
  w 0xba0701f6;         (* arm_ADCS X22 X15 X7 *)
  w 0xba07008c;         (* arm_ADCS X12 X4 X7 *)
  w 0xca0b02f8;         (* arm_EOR X24 X23 X11 *)
  w 0xba0701c4;         (* arm_ADCS X4 X14 X7 *)
  w 0x9a07035a;         (* arm_ADC X26 X26 X7 *)
  w 0xca0b0273;         (* arm_EOR X19 X19 X11 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c7;         (* arm_CNEG X7 X14 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb100297;         (* arm_SUBS X23 X20 X16 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9b177cf8;         (* arm_MUL X24 X7 X23 *)
  w 0xba13018f;         (* arm_ADCS X15 X12 X19 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a0b0353;         (* arm_ADC X19 X26 X11 *)
  w 0x9bd77cfa;         (* arm_UMULH X26 X7 X23 *)
  w 0xeb0d02a7;         (* arm_SUBS X7 X21 X13 *)
  w 0xca0e030b;         (* arm_EOR X11 X24 X14 *)
  w 0xda8724f7;         (* arm_CNEG X23 X7 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb100107;         (* arm_SUBS X7 X8 X16 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e035a;         (* arm_EOR X26 X26 X14 *)
  w 0xba0b032b;         (* arm_ADCS X11 X25 X11 *)
  w 0x9b077ef9;         (* arm_MUL X25 X23 X7 *)
  w 0xba1a00da;         (* arm_ADCS X26 X6 X26 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0xba0e01f8;         (* arm_ADCS X24 X15 X14 *)
  w 0x9bc77ef7;         (* arm_UMULH X23 X23 X7 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x9a0e0276;         (* arm_ADC X22 X19 X14 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0xca0c02e7;         (* arm_EOR X7 X23 X12 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba0e034e;         (* arm_ADCS X14 X26 X14 *)
  w 0xa9406453;         (* arm_LDP X19 X25 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9415c4f;         (* arm_LDP X15 X23 X2 (Immediate_Offset (iword (&16))) *)
  w 0xba0700da;         (* arm_ADCS X26 X6 X7 *)
  w 0xba0c0318;         (* arm_ADCS X24 X24 X12 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x9a0c02c4;         (* arm_ADC X4 X22 X12 *)
  w 0xeb100273;         (* arm_SUBS X19 X19 X16 *)
  w 0xa9405830;         (* arm_LDP X16 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xfa050326;         (* arm_SBCS X6 X25 X5 *)
  w 0xa941642c;         (* arm_LDP X12 X25 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa1401ef;         (* arm_SBCS X15 X15 X20 *)
  w 0xfa0802e8;         (* arm_SBCS X8 X23 X8 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb1002b5;         (* arm_SUBS X21 X21 X16 *)
  w 0xca170270;         (* arm_EOR X16 X19 X23 *)
  w 0xfa160153;         (* arm_SBCS X19 X10 X22 *)
  w 0xca1700d6;         (* arm_EOR X22 X6 X23 *)
  w 0xca170108;         (* arm_EOR X8 X8 X23 *)
  w 0xfa0c0226;         (* arm_SBCS X6 X17 X12 *)
  w 0xfa1901ad;         (* arm_SBCS X13 X13 X25 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb11014a;         (* arm_SUBS X10 X10 X17 *)
  w 0xda8a2551;         (* arm_CNEG X17 X10 Condition_CC *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xeb050285;         (* arm_SUBS X5 X20 X5 *)
  w 0xca0c026a;         (* arm_EOR X10 X19 X12 *)
  w 0xda8524b3;         (* arm_CNEG X19 X5 Condition_CC *)
  w 0xca1701f4;         (* arm_EOR X20 X15 X23 *)
  w 0xca0c02b5;         (* arm_EOR X21 X21 X12 *)
  w 0xda99232f;         (* arm_CINV X15 X25 Condition_CC *)
  w 0x9b137e39;         (* arm_MUL X25 X17 X19 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa1702c5;         (* arm_SBCS X5 X22 X23 *)
  w 0xca0c00c6;         (* arm_EOR X6 X6 X12 *)
  w 0xfa170294;         (* arm_SBCS X20 X20 X23 *)
  w 0xca0c01b6;         (* arm_EOR X22 X13 X12 *)
  w 0xda170108;         (* arm_SBC X8 X8 X23 *)
  w 0xeb0c02b5;         (* arm_SUBS X21 X21 X12 *)
  w 0x9bd37e33;         (* arm_UMULH X19 X17 X19 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xfa0c00d1;         (* arm_SBCS X17 X6 X12 *)
  w 0xca0f0266;         (* arm_EOR X6 X19 X15 *)
  w 0xca0f0333;         (* arm_EOR X19 X25 X15 *)
  w 0x9bd47e39;         (* arm_UMULH X25 X17 X20 *)
  w 0xda0c02cd;         (* arm_SBC X13 X22 X12 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xba060353;         (* arm_ADCS X19 X26 X6 *)
  w 0xa9406be6;         (* arm_LDP X6 X26 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0x9bd07eb8;         (* arm_UMULH X24 X21 X16 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0x9a0f008f;         (* arm_ADC X15 X4 X15 *)
  w 0xab060124;         (* arm_ADDS X4 X9 X6 *)
  w 0xca0c02e9;         (* arm_EOR X9 X23 X12 *)
  w 0xba1a006c;         (* arm_ADCS X12 X3 X26 *)
  w 0xa90033e4;         (* arm_STP X4 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9416be4;         (* arm_LDP X4 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9bc57d4c;         (* arm_UMULH X12 X10 X5 *)
  w 0xa9425fe6;         (* arm_LDP X6 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040163;         (* arm_ADCS X3 X11 X4 *)
  w 0x9b087da4;         (* arm_MUL X4 X13 X8 *)
  w 0xba1a02da;         (* arm_ADCS X26 X22 X26 *)
  w 0xa9432ff6;         (* arm_LDP X22 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xa9016be3;         (* arm_STP X3 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xa9023be6;         (* arm_STP X6 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023e6;         (* arm_LDR X6 SP (Immediate_Offset (word 64)) *)
  w 0xba1600f6;         (* arm_ADCS X22 X7 X22 *)
  w 0xba0b01ee;         (* arm_ADCS X14 X15 X11 *)
  w 0x9b147e2b;         (* arm_MUL X11 X17 X20 *)
  w 0x9a1f00d3;         (* arm_ADC X19 X6 XZR *)
  w 0xa9033bf6;         (* arm_STP X22 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xab18034e;         (* arm_ADDS X14 X26 X24 *)
  w 0xf90023f3;         (* arm_STR X19 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87db3;         (* arm_UMULH X19 X13 X8 *)
  w 0xba0c0167;         (* arm_ADCS X7 X11 X12 *)
  w 0xba190096;         (* arm_ADCS X22 X4 X25 *)
  w 0x9b107ea6;         (* arm_MUL X6 X21 X16 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb0d022b;         (* arm_SUBS X11 X17 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb140118;         (* arm_SUBS X24 X8 X20 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xab0601c4;         (* arm_ADDS X4 X14 X6 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x9b187d83;         (* arm_MUL X3 X12 X24 *)
  w 0xba0702c7;         (* arm_ADCS X7 X22 X7 *)
  w 0xba160276;         (* arm_ADCS X22 X19 X22 *)
  w 0x9bd87d8c;         (* arm_UMULH X12 X12 X24 *)
  w 0x9a1303f8;         (* arm_ADC X24 XZR X19 *)
  w 0xab0601d3;         (* arm_ADDS X19 X14 X6 *)
  w 0xca0b0063;         (* arm_EOR X3 X3 X11 *)
  w 0xba0400fa;         (* arm_ADCS X26 X7 X4 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0xba070319;         (* arm_ADCS X25 X24 X7 *)
  w 0xba1603f7;         (* arm_ADCS X23 XZR X22 *)
  w 0xca0b0187;         (* arm_EOR X7 X12 X11 *)
  w 0x9a1803ec;         (* arm_ADC X12 XZR X24 *)
  w 0xeb0a02b6;         (* arm_SUBS X22 X21 X10 *)
  w 0xda9626d8;         (* arm_CNEG X24 X22 Condition_CC *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xeb1000af;         (* arm_SUBS X15 X5 X16 *)
  w 0xda9622d6;         (* arm_CINV X22 X22 Condition_CC *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba030323;         (* arm_ADCS X3 X25 X3 *)
  w 0x9b0f7f19;         (* arm_MUL X25 X24 X15 *)
  w 0xba0702f7;         (* arm_ADCS X23 X23 X7 *)
  w 0x9a0b018b;         (* arm_ADC X11 X12 X11 *)
  w 0xeb0d0147;         (* arm_SUBS X7 X10 X13 *)
  w 0x9bcf7f0f;         (* arm_UMULH X15 X24 X15 *)
  w 0xda8724ec;         (* arm_CNEG X12 X7 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xca160338;         (* arm_EOR X24 X25 X22 *)
  w 0xca1601f9;         (* arm_EOR X25 X15 X22 *)
  w 0xb10006df;         (* arm_CMN X22 (rvalue (word 1)) *)
  w 0xba180098;         (* arm_ADCS X24 X4 X24 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0xba16034f;         (* arm_ADCS X15 X26 X22 *)
  w 0xba1601c4;         (* arm_ADCS X4 X14 X22 *)
  w 0xba16007a;         (* arm_ADCS X26 X3 X22 *)
  w 0xba1602f9;         (* arm_ADCS X25 X23 X22 *)
  w 0x9a160177;         (* arm_ADC X23 X11 X22 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c3;         (* arm_CNEG X3 X14 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb05010e;         (* arm_SUBS X14 X8 X5 *)
  w 0xda8e25ce;         (* arm_CNEG X14 X14 Condition_CC *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xeb0d02ad;         (* arm_SUBS X13 X21 X13 *)
  w 0xda8d25b5;         (* arm_CNEG X21 X13 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x9b0e7d96;         (* arm_MUL X22 X12 X14 *)
  w 0xeb100108;         (* arm_SUBS X8 X8 X16 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x9bce7d8e;         (* arm_UMULH X14 X12 X14 *)
  w 0xda88250c;         (* arm_CNEG X12 X8 Condition_CC *)
  w 0xeb100288;         (* arm_SUBS X8 X20 X16 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0xda8b2170;         (* arm_CINV X16 X11 Condition_CC *)
  w 0xca0702d6;         (* arm_EOR X22 X22 X7 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xca0701ce;         (* arm_EOR X14 X14 X7 *)
  w 0xba160084;         (* arm_ADCS X4 X4 X22 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0xba0e0356;         (* arm_ADCS X22 X26 X14 *)
  w 0xba07032e;         (* arm_ADCS X14 X25 X7 *)
  w 0xca090319;         (* arm_EOR X25 X24 X9 *)
  w 0x9a0702fa;         (* arm_ADC X26 X23 X7 *)
  w 0x9bc87c67;         (* arm_UMULH X7 X3 X8 *)
  w 0xeb110151;         (* arm_SUBS X17 X10 X17 *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0xca100163;         (* arm_EOR X3 X11 X16 *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb050294;         (* arm_SUBS X20 X20 X5 *)
  w 0xda942685;         (* arm_CNEG X5 X20 Condition_CC *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0x9b0c7eb1;         (* arm_MUL X17 X21 X12 *)
  w 0xca1000e8;         (* arm_EOR X8 X7 X16 *)
  w 0xba03026a;         (* arm_ADCS X10 X19 X3 *)
  w 0x92402133;         (* arm_AND X19 X9 (rvalue (word 511)) *)
  w 0xba0801f4;         (* arm_ADCS X20 X15 X8 *)
  w 0x9bcc7eaf;         (* arm_UMULH X15 X21 X12 *)
  w 0xca09014c;         (* arm_EOR X12 X10 X9 *)
  w 0xca0900c8;         (* arm_EOR X8 X6 X9 *)
  w 0xba100086;         (* arm_ADCS X6 X4 X16 *)
  w 0xba1002c4;         (* arm_ADCS X4 X22 X16 *)
  w 0xba1001d5;         (* arm_ADCS X21 X14 X16 *)
  w 0x9a100347;         (* arm_ADC X7 X26 X16 *)
  w 0x9b057f0a;         (* arm_MUL X10 X24 X5 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xa9403823;         (* arm_LDP X3 X14 X1 (Immediate_Offset (iword (&0))) *)
  w 0xca0d0231;         (* arm_EOR X17 X17 X13 *)
  w 0x9bc57f05;         (* arm_UMULH X5 X24 X5 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xca0d01f1;         (* arm_EOR X17 X15 X13 *)
  w 0xba1100d0;         (* arm_ADCS X16 X6 X17 *)
  w 0xca0b0156;         (* arm_EOR X22 X10 X11 *)
  w 0xba0d0097;         (* arm_ADCS X23 X4 X13 *)
  w 0x93c3d1ca;         (* arm_EXTR X10 X14 X3 52 *)
  w 0x9240cc7a;         (* arm_AND X26 X3 (rvalue (word 4503599627370495)) *)
  w 0xba0d02b8;         (* arm_ADCS X24 X21 X13 *)
  w 0x9240cd4f;         (* arm_AND X15 X10 (rvalue (word 4503599627370495)) *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba160291;         (* arm_ADCS X17 X20 X22 *)
  w 0xca0b00a4;         (* arm_EOR X4 X5 X11 *)
  w 0xa9402bf5;         (* arm_LDP X21 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xba040207;         (* arm_ADCS X7 X16 X4 *)
  w 0xca090230;         (* arm_EOR X16 X17 X9 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xa94147e3;         (* arm_LDP X3 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0b02e7;         (* arm_ADCS X7 X23 X11 *)
  w 0xca0900f7;         (* arm_EOR X23 X7 X9 *)
  w 0xa9425be5;         (* arm_LDP X5 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0xba0b0307;         (* arm_ADCS X7 X24 X11 *)
  w 0x9a0b00d8;         (* arm_ADC X24 X6 X11 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0xab150114;         (* arm_ADDS X20 X8 X21 *)
  w 0xd377da8b;         (* arm_LSL X11 X20 9 *)
  w 0xca0900e4;         (* arm_EOR X4 X7 X9 *)
  w 0xaa130167;         (* arm_ORR X7 X11 X19 *)
  w 0xca090308;         (* arm_EOR X8 X24 X9 *)
  w 0xba0a032b;         (* arm_ADCS X11 X25 X10 *)
  w 0x9b1a7cda;         (* arm_MUL X26 X6 X26 *)
  w 0xa94363f3;         (* arm_LDP X19 X24 SP (Immediate_Offset (iword (&48))) *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba0501a9;         (* arm_ADCS X9 X13 X5 *)
  w 0xf94023f9;         (* arm_LDR X25 SP (Immediate_Offset (word 64)) *)
  w 0x93d4dd74;         (* arm_EXTR X20 X11 X20 55 *)
  w 0xba1602ed;         (* arm_ADCS X13 X23 X22 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x93cbdd97;         (* arm_EXTR X23 X12 X11 55 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9a1f032b;         (* arm_ADC X11 X25 XZR *)
  w 0xab150135;         (* arm_ADDS X21 X9 X21 *)
  w 0x93ccde09;         (* arm_EXTR X9 X16 X12 55 *)
  w 0xd377fe0c;         (* arm_LSR X12 X16 55 *)
  w 0xba0a01aa;         (* arm_ADCS X10 X13 X10 *)
  w 0x9b0f7ccf;         (* arm_MUL X15 X6 X15 *)
  w 0xba03008d;         (* arm_ADCS X13 X4 X3 *)
  w 0xa9401050;         (* arm_LDP X16 X4 X2 (Immediate_Offset (iword (&0))) *)
  w 0xf9402023;         (* arm_LDR X3 X1 (Immediate_Offset (word 64)) *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba1402d4;         (* arm_ADCS X20 X22 X20 *)
  w 0xba170268;         (* arm_ADCS X8 X19 X23 *)
  w 0x9240ce16;         (* arm_AND X22 X16 (rvalue (word 4503599627370495)) *)
  w 0xa9411c33;         (* arm_LDP X19 X7 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba090309;         (* arm_ADCS X9 X24 X9 *)
  w 0x93d0d098;         (* arm_EXTR X24 X4 X16 52 *)
  w 0x9a190190;         (* arm_ADC X16 X12 X25 *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0x9240cf19;         (* arm_AND X25 X24 (rvalue (word 4503599627370495)) *)
  w 0x93cea26e;         (* arm_EXTR X14 X19 X14 40 *)
  w 0x9240cdcc;         (* arm_AND X12 X14 (rvalue (word 4503599627370495)) *)
  w 0x93d370f7;         (* arm_EXTR X23 X7 X19 28 *)
  w 0xa9416053;         (* arm_LDP X19 X24 X2 (Immediate_Offset (iword (&16))) *)
  w 0x9b197c6e;         (* arm_MUL X14 X3 X25 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x8b160356;         (* arm_ADD X22 X26 X22 *)
  w 0xd3503d6b;         (* arm_LSL X11 X11 48 *)
  w 0xd374feda;         (* arm_LSR X26 X22 52 *)
  w 0xd374ced9;         (* arm_LSL X25 X22 12 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x93c4a26c;         (* arm_EXTR X12 X19 X4 40 *)
  w 0x8b0e01e4;         (* arm_ADD X4 X15 X14 *)
  w 0x9b177ccf;         (* arm_MUL X15 X6 X23 *)
  w 0x8b1a0084;         (* arm_ADD X4 X4 X26 *)
  w 0x93d37317;         (* arm_EXTR X23 X24 X19 28 *)
  w 0xa9424c2e;         (* arm_LDP X14 X19 X1 (Immediate_Offset (iword (&32))) *)
  w 0x9240cd9a;         (* arm_AND X26 X12 (rvalue (word 4503599627370495)) *)
  w 0x93d9308c;         (* arm_EXTR X12 X4 X25 12 *)
  w 0x9240cef9;         (* arm_AND X25 X23 (rvalue (word 4503599627370495)) *)
  w 0xab0c02b5;         (* arm_ADDS X21 X21 X12 *)
  w 0x9b1a7c6c;         (* arm_MUL X12 X3 X26 *)
  w 0x93c741d7;         (* arm_EXTR X23 X14 X7 16 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9b197c67;         (* arm_MUL X7 X3 X25 *)
  w 0xa9426859;         (* arm_LDP X25 X26 X2 (Immediate_Offset (iword (&32))) *)
  w 0x8b0c02cc;         (* arm_ADD X12 X22 X12 *)
  w 0x93cee276;         (* arm_EXTR X22 X19 X14 56 *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xd344fdce;         (* arm_LSR X14 X14 4 *)
  w 0x93d84338;         (* arm_EXTR X24 X25 X24 16 *)
  w 0x8b0701e7;         (* arm_ADD X7 X15 X7 *)
  w 0x9240cf0f;         (* arm_AND X15 X24 (rvalue (word 4503599627370495)) *)
  w 0x9240ced6;         (* arm_AND X22 X22 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b0f7c6f;         (* arm_MUL X15 X3 X15 *)
  w 0x9240cdce;         (* arm_AND X14 X14 (rvalue (word 4503599627370495)) *)
  w 0x8b18018c;         (* arm_ADD X12 X12 X24 *)
  w 0xd374cc98;         (* arm_LSL X24 X4 12 *)
  w 0xd374fd84;         (* arm_LSR X4 X12 52 *)
  w 0x93d86198;         (* arm_EXTR X24 X12 X24 24 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd374cd98;         (* arm_LSL X24 X12 12 *)
  w 0x8b0400ec;         (* arm_ADD X12 X7 X4 *)
  w 0x9b167cd6;         (* arm_MUL X22 X6 X22 *)
  w 0x8b0f02e4;         (* arm_ADD X4 X23 X15 *)
  w 0x93d89187;         (* arm_EXTR X7 X12 X24 36 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0xd374cd8f;         (* arm_LSL X15 X12 12 *)
  w 0x8b0b0087;         (* arm_ADD X7 X4 X11 *)
  w 0xd374fd98;         (* arm_LSR X24 X12 52 *)
  w 0xa9432c57;         (* arm_LDP X23 X11 X2 (Immediate_Offset (iword (&48))) *)
  w 0x8b1800e4;         (* arm_ADD X4 X7 X24 *)
  w 0x9b0e7ccc;         (* arm_MUL X12 X6 X14 *)
  w 0x93d9e347;         (* arm_EXTR X7 X26 X25 56 *)
  w 0x93cfc08e;         (* arm_EXTR X14 X4 X15 48 *)
  w 0x9240cce2;         (* arm_AND X2 X7 (rvalue (word 4503599627370495)) *)
  w 0x93d78178;         (* arm_EXTR X24 X11 X23 32 *)
  w 0xa9431c2f;         (* arm_LDP X15 X7 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9240cf01;         (* arm_AND X1 X24 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b027c62;         (* arm_MUL X2 X3 X2 *)
  w 0x93dab2fa;         (* arm_EXTR X26 X23 X26 44 *)
  w 0xd344ff37;         (* arm_LSR X23 X25 4 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9240cf59;         (* arm_AND X25 X26 (rvalue (word 4503599627370495)) *)
  w 0x93cf80fa;         (* arm_EXTR X26 X7 X15 32 *)
  w 0x93d3b1f3;         (* arm_EXTR X19 X15 X19 44 *)
  w 0x9b177c77;         (* arm_MUL X23 X3 X23 *)
  w 0x9240cf4f;         (* arm_AND X15 X26 (rvalue (word 4503599627370495)) *)
  w 0xd374cc9a;         (* arm_LSL X26 X4 12 *)
  w 0x9240ce64;         (* arm_AND X4 X19 (rvalue (word 4503599627370495)) *)
  w 0xd354fd6b;         (* arm_LSR X11 X11 20 *)
  w 0x9b047cd3;         (* arm_MUL X19 X6 X4 *)
  w 0xba0e0231;         (* arm_ADCS X17 X17 X14 *)
  w 0x8b0202ce;         (* arm_ADD X14 X22 X2 *)
  w 0x8b170196;         (* arm_ADD X22 X12 X23 *)
  w 0xd354fce7;         (* arm_LSR X7 X7 20 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x93daf2c2;         (* arm_EXTR X2 X22 X26 60 *)
  w 0x9b197c78;         (* arm_MUL X24 X3 X25 *)
  w 0xd374fed6;         (* arm_LSR X22 X22 52 *)
  w 0x8b1601ce;         (* arm_ADD X14 X14 X22 *)
  w 0xd378dc56;         (* arm_LSL X22 X2 8 *)
  w 0x93d621d6;         (* arm_EXTR X22 X14 X22 8 *)
  w 0xd374cdc2;         (* arm_LSL X2 X14 12 *)
  w 0x9b017c61;         (* arm_MUL X1 X3 X1 *)
  w 0xba1600ac;         (* arm_ADCS X12 X5 X22 *)
  w 0x9b0f7cc5;         (* arm_MUL X5 X6 X15 *)
  w 0x8a0d015a;         (* arm_AND X26 X10 X13 *)
  w 0x8a110344;         (* arm_AND X4 X26 X17 *)
  w 0x8b180277;         (* arm_ADD X23 X19 X24 *)
  w 0xd374fdce;         (* arm_LSR X14 X14 52 *)
  w 0x9b0b7c76;         (* arm_MUL X22 X3 X11 *)
  w 0x8b0e02eb;         (* arm_ADD X11 X23 X14 *)
  w 0x93c25179;         (* arm_EXTR X25 X11 X2 20 *)
  w 0xd374cd73;         (* arm_LSL X19 X11 12 *)
  w 0xba190299;         (* arm_ADCS X25 X20 X25 *)
  w 0x8a0c008e;         (* arm_AND X14 X4 X12 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x8a1901ce;         (* arm_AND X14 X14 X25 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x8b1601fa;         (* arm_ADD X26 X15 X22 *)
  w 0x9b037cc6;         (* arm_MUL X6 X6 X3 *)
  w 0xd374fd76;         (* arm_LSR X22 X11 52 *)
  w 0x8b160024;         (* arm_ADD X4 X1 X22 *)
  w 0xd374fc81;         (* arm_LSR X1 X4 52 *)
  w 0x93d38083;         (* arm_EXTR X3 X4 X19 32 *)
  w 0xd374cc8f;         (* arm_LSL X15 X4 12 *)
  w 0x8b010347;         (* arm_ADD X7 X26 X1 *)
  w 0xba030117;         (* arm_ADCS X23 X8 X3 *)
  w 0x93cfb0f4;         (* arm_EXTR X20 X7 X15 44 *)
  w 0x8a1701c3;         (* arm_AND X3 X14 X23 *)
  w 0xd36cfcf3;         (* arm_LSR X19 X7 44 *)
  w 0xba140127;         (* arm_ADCS X7 X9 X20 *)
  w 0x8b1300cb;         (* arm_ADD X11 X6 X19 *)
  w 0x9a0b0204;         (* arm_ADC X4 X16 X11 *)
  w 0xd349fc8e;         (* arm_LSR X14 X4 9 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0x8a07006f;         (* arm_AND X15 X3 X7 *)
  w 0xb277d883;         (* arm_ORR X3 X4 (rvalue (word 18446744073709551104)) *)
  w 0xba0e02bf;         (* arm_ADCS XZR X21 X14 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba0e02ab;         (* arm_ADCS X11 X21 X14 *)
  w 0x9240216e;         (* arm_AND X14 X11 (rvalue (word 511)) *)
  w 0xba1f0141;         (* arm_ADCS X1 X10 XZR *)
  w 0x93cb242a;         (* arm_EXTR X10 X1 X11 9 *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xba1f01ae;         (* arm_ADCS X14 X13 XZR *)
  w 0x93c125cb;         (* arm_EXTR X11 X14 X1 9 *)
  w 0xba1f0221;         (* arm_ADCS X1 X17 XZR *)
  w 0x93ce2424;         (* arm_EXTR X4 X1 X14 9 *)
  w 0xa9002c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f018b;         (* arm_ADCS X11 X12 XZR *)
  w 0x93c1256e;         (* arm_EXTR X14 X11 X1 9 *)
  w 0xba1f032a;         (* arm_ADCS X10 X25 XZR *)
  w 0x93cb254b;         (* arm_EXTR X11 X10 X11 9 *)
  w 0xa9013804;         (* arm_STP X4 X14 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f02ee;         (* arm_ADCS X14 X23 XZR *)
  w 0x93ca25ca;         (* arm_EXTR X10 X14 X10 9 *)
  w 0xba1f00e1;         (* arm_ADCS X1 X7 XZR *)
  w 0xa902280b;         (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93ce242e;         (* arm_EXTR X14 X1 X14 9 *)
  w 0x9a1f006a;         (* arm_ADC X10 X3 XZR *)
  w 0x93c1255a;         (* arm_EXTR X26 X10 X1 9 *)
  w 0xa903680e;         (* arm_STP X14 X26 X0 (Immediate_Offset (iword (&48))) *)
  w 0x910143ff;         (* arm_ADD SP SP (rvalue (word 80)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x3dc00837;         (* arm_LDR Q23 X1 (Immediate_Offset (word 32)) *)
  w 0xa9420829;         (* arm_LDP X9 X2 X1 (Immediate_Offset (iword (&32))) *)
  w 0x3dc00830;         (* arm_LDR Q16 X1 (Immediate_Offset (word 32)) *)
  w 0x3dc00c34;         (* arm_LDR Q20 X1 (Immediate_Offset (word 48)) *)
  w 0xa9433426;         (* arm_LDP X6 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0x4ea00ae2;         (* arm_REV64_VEC Q2 Q23 32 *)
  w 0x9b027d2e;         (* arm_MUL X14 X9 X2 *)
  w 0x3dc00c3f;         (* arm_LDR Q31 X1 (Immediate_Offset (word 48)) *)
  w 0xeb020136;         (* arm_SUBS X22 X9 X2 *)
  w 0x4e975afa;         (* arm_UZP2 Q26 Q23 Q23 32 *)
  w 0x4eb09c5e;         (* arm_MUL_VEC Q30 Q2 Q16 32 128 *)
  w 0x0ea12a80;         (* arm_XTN Q0 Q20 32 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x0ea12a15;         (* arm_XTN Q21 Q16 32 *)
  w 0x0ea12af7;         (* arm_XTN Q23 Q23 32 *)
  w 0x9bc67d2a;         (* arm_UMULH X10 X9 X6 *)
  w 0x4ea00bfb;         (* arm_REV64_VEC Q27 Q31 32 *)
  w 0x2ebac2a2;         (* arm_UMULL_VEC Q2 Q21 Q26 32 *)
  w 0xda9626d7;         (* arm_CNEG X23 X22 Condition_CC *)
  w 0x6ea02bd9;         (* arm_UADDLP Q25 Q30 32 *)
  w 0x2eb7c2b2;         (* arm_UMULL_VEC Q18 Q21 Q23 32 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x4eb49f66;         (* arm_MUL_VEC Q6 Q27 Q20 32 128 *)
  w 0x4e945a91;         (* arm_UZP2 Q17 Q20 Q20 32 *)
  w 0x4f605734;         (* arm_SHL_VEC Q20 Q25 32 64 128 *)
  w 0x4e9f5bfb;         (* arm_UZP2 Q27 Q31 Q31 32 *)
  w 0x9b0d7c50;         (* arm_MUL X16 X2 X13 *)
  w 0x2eb782b4;         (* arm_UMLAL_VEC Q20 Q21 Q23 32 *)
  w 0x6f601642;         (* arm_USRA_VEC Q2 Q18 32 64 128 *)
  w 0xab0a02c8;         (* arm_ADDS X8 X22 X10 *)
  w 0x2ebbc239;         (* arm_UMULL_VEC Q25 Q17 Q27 32 *)
  w 0x0ea12bff;         (* arm_XTN Q31 Q31 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0x9a1f0143;         (* arm_ADC X3 X10 XZR *)
  w 0x9bcd7c55;         (* arm_UMULH X21 X2 X13 *)
  w 0x4e905a15;         (* arm_UZP2 Q21 Q16 Q16 32 *)
  w 0x2ebbc012;         (* arm_UMULL_VEC Q18 Q0 Q27 32 *)
  w 0xeb0601b3;         (* arm_SUBS X19 X13 X6 *)
  w 0x4e211c47;         (* arm_AND_VEC Q7 Q2 Q1 128 *)
  w 0x2ebfc01b;         (* arm_UMULL_VEC Q27 Q0 Q31 32 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x6f00e5fe;         (* arm_MOVI Q30 (word 4294967295) *)
  w 0x2ebac2b0;         (* arm_UMULL_VEC Q16 Q21 Q26 32 *)
  w 0x2eb782a7;         (* arm_UMLAL_VEC Q7 Q21 Q23 32 *)
  w 0x9b147ef3;         (* arm_MUL X19 X23 X20 *)
  w 0xda8c2187;         (* arm_CINV X7 X12 Condition_CC *)
  w 0x6ea028c6;         (* arm_UADDLP Q6 Q6 32 *)
  w 0xca07026c;         (* arm_EOR X12 X19 X7 *)
  w 0xab10010b;         (* arm_ADDS X11 X8 X16 *)
  w 0x9bd47eea;         (* arm_UMULH X10 X23 X20 *)
  w 0x3dc00021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
  w 0x6f601450;         (* arm_USRA_VEC Q16 Q2 32 64 128 *)
  w 0xba150073;         (* arm_ADCS X19 X3 X21 *)
  w 0x4f6054c2;         (* arm_SHL_VEC Q2 Q6 32 64 128 *)
  w 0x9a1f02b4;         (* arm_ADC X20 X21 XZR *)
  w 0xab100271;         (* arm_ADDS X17 X19 X16 *)
  w 0x6f601772;         (* arm_USRA_VEC Q18 Q27 32 64 128 *)
  w 0x9a1f0293;         (* arm_ADC X19 X20 XZR *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x2ebf8002;         (* arm_UMLAL_VEC Q2 Q0 Q31 32 *)
  w 0x9bc27d30;         (* arm_UMULH X16 X9 X2 *)
  w 0xba0c0168;         (* arm_ADCS X8 X11 X12 *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xf940202c;         (* arm_LDR X12 X1 (Immediate_Offset (word 64)) *)
  w 0xca070154;         (* arm_EOR X20 X10 X7 *)
  w 0x9bcd7cca;         (* arm_UMULH X10 X6 X13 *)
  w 0x4e083c57;         (* arm_UMOV X23 Q2 0 8 *)
  w 0x4e183c43;         (* arm_UMOV X3 Q2 1 8 *)
  w 0xba140235;         (* arm_ADCS X21 X17 X20 *)
  w 0x6f601659;         (* arm_USRA_VEC Q25 Q18 32 64 128 *)
  w 0x4e3e1e57;         (* arm_AND_VEC Q23 Q18 Q30 128 *)
  w 0x9a070267;         (* arm_ADC X7 X19 X7 *)
  w 0xab1602d6;         (* arm_ADDS X22 X22 X22 *)
  w 0x3dc00427;         (* arm_LDR Q7 X1 (Immediate_Offset (word 16)) *)
  w 0xba080111;         (* arm_ADCS X17 X8 X8 *)
  w 0x2ebf8237;         (* arm_UMLAL_VEC Q23 Q17 Q31 32 *)
  w 0x4e083e13;         (* arm_UMOV X19 Q16 0 8 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x6f6016f9;         (* arm_USRA_VEC Q25 Q23 32 64 128 *)
  w 0x8b0c0185;         (* arm_ADD X5 X12 X12 *)
  w 0xba1502af;         (* arm_ADCS X15 X21 X21 *)
  w 0x3dc0003c;         (* arm_LDR Q28 X1 (Immediate_Offset (word 0)) *)
  w 0x4e183e8c;         (* arm_UMOV X12 Q20 1 8 *)
  w 0xba0700f8;         (* arm_ADCS X24 X7 X7 *)
  w 0x4e183e15;         (* arm_UMOV X21 Q16 1 8 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xab0e0273;         (* arm_ADDS X19 X19 X14 *)
  w 0x3dc00432;         (* arm_LDR Q18 X1 (Immediate_Offset (word 16)) *)
  w 0x0ea1283a;         (* arm_XTN Q26 Q1 32 *)
  w 0xba100188;         (* arm_ADCS X8 X12 X16 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab0e0267;         (* arm_ADDS X7 X19 X14 *)
  w 0x0ea128f7;         (* arm_XTN Q23 Q7 32 *)
  w 0x4ea00b95;         (* arm_REV64_VEC Q21 Q28 32 *)
  w 0xba10010c;         (* arm_ADCS X12 X8 X16 *)
  w 0xa9404c34;         (* arm_LDP X20 X19 X1 (Immediate_Offset (iword (&0))) *)
  w 0x4e183f30;         (* arm_UMOV X16 Q25 1 8 *)
  w 0x0ea12b96;         (* arm_XTN Q22 Q28 32 *)
  w 0x9a1f02ae;         (* arm_ADC X14 X21 XZR *)
  w 0xab0c02c8;         (* arm_ADDS X8 X22 X12 *)
  w 0x4e9c5b98;         (* arm_UZP2 Q24 Q28 Q28 32 *)
  w 0x4ea00a5c;         (* arm_REV64_VEC Q28 Q18 32 *)
  w 0x9b0d7ccc;         (* arm_MUL X12 X6 X13 *)
  w 0x4ea19eb0;         (* arm_MUL_VEC Q16 Q21 Q1 32 128 *)
  w 0x0f2084ff;         (* arm_SHRN Q31 Q7 32 32 *)
  w 0xba0e0236;         (* arm_ADCS X22 X17 X14 *)
  w 0x4e083f2e;         (* arm_UMOV X14 Q25 0 8 *)
  w 0x9240ce95;         (* arm_AND X21 X20 (rvalue (word 4503599627370495)) *)
  w 0x2eb8c351;         (* arm_UMULL_VEC Q17 Q26 Q24 32 *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0xba1f01f1;         (* arm_ADCS X17 X15 XZR *)
  w 0x3dc00c3e;         (* arm_LDR Q30 X1 (Immediate_Offset (word 48)) *)
  w 0x2eb6c347;         (* arm_UMULL_VEC Q7 Q26 Q22 32 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0x3dc00420;         (* arm_LDR Q0 X1 (Immediate_Offset (word 16)) *)
  w 0x6f00e5e6;         (* arm_MOVI Q6 (word 4294967295) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0xab0c01ce;         (* arm_ADDS X14 X14 X12 *)
  w 0x4e841a5b;         (* arm_UZP1 Q27 Q18 Q4 32 *)
  w 0x4e815833;         (* arm_UZP2 Q19 Q1 Q1 32 *)
  w 0xba0a0078;         (* arm_ADCS X24 X3 X10 *)
  w 0x9b157ca3;         (* arm_MUL X3 X5 X21 *)
  w 0x2ebfc2fd;         (* arm_UMULL_VEC Q29 Q23 Q31 32 *)
  w 0x3dc00025;         (* arm_LDR Q5 X1 (Immediate_Offset (word 0)) *)
  w 0x9a1f0215;         (* arm_ADC X21 X16 XZR *)
  w 0xab0c01d0;         (* arm_ADDS X16 X14 X12 *)
  w 0x93d4d26c;         (* arm_EXTR X12 X19 X20 52 *)
  w 0x2eb8c272;         (* arm_UMULL_VEC Q18 Q19 Q24 32 *)
  w 0xba0a0318;         (* arm_ADCS X24 X24 X10 *)
  w 0x9240cd8a;         (* arm_AND X10 X12 (rvalue (word 4503599627370495)) *)
  w 0xa941302e;         (* arm_LDP X14 X12 X1 (Immediate_Offset (iword (&16))) *)
  w 0x6f6014f1;         (* arm_USRA_VEC Q17 Q7 32 64 128 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9b0a7cb1;         (* arm_MUL X17 X5 X10 *)
  w 0x4f6157b5;         (* arm_SHL_VEC Q21 Q29 33 64 128 *)
  w 0xd374cc6a;         (* arm_LSL X10 X3 12 *)
  w 0xd374fc61;         (* arm_LSR X1 X3 52 *)
  w 0x4ea0085d;         (* arm_REV64_VEC Q29 Q2 32 *)
  w 0x6ea02a19;         (* arm_UADDLP Q25 Q16 32 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0xba0f0210;         (* arm_ADCS X16 X16 X15 *)
  w 0x93d3a1c3;         (* arm_EXTR X3 X14 X19 40 *)
  w 0x4e083e8f;         (* arm_UMOV X15 Q20 0 8 *)
  w 0x93ca322a;         (* arm_EXTR X10 X17 X10 12 *)
  w 0x9240cc63;         (* arm_AND X3 X3 (rvalue (word 4503599627370495)) *)
  w 0x4f605723;         (* arm_SHL_VEC Q3 Q25 32 64 128 *)
  w 0x4e261e26;         (* arm_AND_VEC Q6 Q17 Q6 128 *)
  w 0x9b037ca1;         (* arm_MUL X1 X5 X3 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xba040303;         (* arm_ADCS X3 X24 X4 *)
  w 0x93ce7184;         (* arm_EXTR X4 X12 X14 28 *)
  w 0x2eb68266;         (* arm_UMLAL_VEC Q6 Q19 Q22 32 *)
  w 0x0ea12854;         (* arm_XTN Q20 Q2 32 *)
  w 0x2eb68343;         (* arm_UMLAL_VEC Q3 Q26 Q22 32 *)
  w 0x6f00e5fa;         (* arm_MOVI Q26 (word 4294967295) *)
  w 0xd374fe38;         (* arm_LSR X24 X17 52 *)
  w 0x9240cc84;         (* arm_AND X4 X4 (rvalue (word 4503599627370495)) *)
  w 0x4e825853;         (* arm_UZP2 Q19 Q2 Q2 32 *)
  w 0x8b180021;         (* arm_ADD X1 X1 X24 *)
  w 0x9b047cb8;         (* arm_MUL X24 X5 X4 *)
  w 0xd374ce24;         (* arm_LSL X4 X17 12 *)
  w 0x0ea128b8;         (* arm_XTN Q24 Q5 32 *)
  w 0x93c46031;         (* arm_EXTR X17 X1 X4 24 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0x2eb782f5;         (* arm_UMLAL_VEC Q21 Q23 Q23 32 *)
  w 0xab0a01e4;         (* arm_ADDS X4 X15 X10 *)
  w 0xd374cc2a;         (* arm_LSL X10 X1 12 *)
  w 0xba1100ef;         (* arm_ADCS X15 X7 X17 *)
  w 0x4ea49f97;         (* arm_MUL_VEC Q23 Q28 Q4 32 128 *)
  w 0x92402087;         (* arm_AND X7 X4 (rvalue (word 511)) *)
  w 0xd374fc31;         (* arm_LSR X17 X1 52 *)
  w 0x9bcc7e61;         (* arm_UMULH X1 X19 X12 *)
  w 0x4e8558b1;         (* arm_UZP2 Q17 Q5 Q5 32 *)
  w 0x93c425e4;         (* arm_EXTR X4 X15 X4 9 *)
  w 0x8b110318;         (* arm_ADD X24 X24 X17 *)
  w 0x4ea59fbd;         (* arm_MUL_VEC Q29 Q29 Q5 32 128 *)
  w 0x93ca9311;         (* arm_EXTR X17 X24 X10 36 *)
  w 0x93cc412a;         (* arm_EXTR X10 X9 X12 16 *)
  w 0x4e84189c;         (* arm_UZP1 Q28 Q4 Q4 32 *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0x9240cd48;         (* arm_AND X8 X10 (rvalue (word 4503599627370495)) *)
  w 0x2eb4c310;         (* arm_UMULL_VEC Q16 Q24 Q20 32 *)
  w 0x93cf262a;         (* arm_EXTR X10 X17 X15 9 *)
  w 0x9b087caf;         (* arm_MUL X15 X5 X8 *)
  w 0xa9002804;         (* arm_STP X4 X10 X0 (Immediate_Offset (iword (&0))) *)
  w 0xd374cf04;         (* arm_LSL X4 X24 12 *)
  w 0xd344fd28;         (* arm_LSR X8 X9 4 *)
  w 0x6ea02ae4;         (* arm_UADDLP Q4 Q23 32 *)
  w 0x9240cd08;         (* arm_AND X8 X8 (rvalue (word 4503599627370495)) *)
  w 0x2eb3c317;         (* arm_UMULL_VEC Q23 Q24 Q19 32 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0x93c9e04a;         (* arm_EXTR X10 X2 X9 56 *)
  w 0xd374ff18;         (* arm_LSR X24 X24 52 *)
  w 0x9240cd4a;         (* arm_AND X10 X10 (rvalue (word 4503599627370495)) *)
  w 0x8b1801ef;         (* arm_ADD X15 X15 X24 *)
  w 0x93c4c1e4;         (* arm_EXTR X4 X15 X4 48 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0xd374fdea;         (* arm_LSR X10 X15 52 *)
  w 0x6f601617;         (* arm_USRA_VEC Q23 Q16 32 64 128 *)
  w 0x8b0a010a;         (* arm_ADD X10 X8 X10 *)
  w 0x4f605484;         (* arm_SHL_VEC Q4 Q4 32 64 128 *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0x93c2b0c4;         (* arm_EXTR X4 X6 X2 44 *)
  w 0xd374cdef;         (* arm_LSL X15 X15 12 *)
  w 0xd374fd48;         (* arm_LSR X8 X10 52 *)
  w 0x93cff14f;         (* arm_EXTR X15 X10 X15 60 *)
  w 0x9240cc8a;         (* arm_AND X10 X4 (rvalue (word 4503599627370495)) *)
  w 0x2ebb8384;         (* arm_UMLAL_VEC Q4 Q28 Q27 32 *)
  w 0x8b080308;         (* arm_ADD X8 X24 X8 *)
  w 0x93c681a4;         (* arm_EXTR X4 X13 X6 32 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0x4e9e5bd0;         (* arm_UZP2 Q16 Q30 Q30 32 *)
  w 0xd378ddea;         (* arm_LSL X10 X15 8 *)
  w 0x4ea00bdc;         (* arm_REV64_VEC Q28 Q30 32 *)
  w 0x9240cc8f;         (* arm_AND X15 X4 (rvalue (word 4503599627370495)) *)
  w 0x93ca2104;         (* arm_EXTR X4 X8 X10 8 *)
  w 0x9b0f7caa;         (* arm_MUL X10 X5 X15 *)
  w 0xd374cd0f;         (* arm_LSL X15 X8 12 *)
  w 0xba0402f7;         (* arm_ADCS X23 X23 X4 *)
  w 0xd374fd04;         (* arm_LSR X4 X8 52 *)
  w 0xd354fda8;         (* arm_LSR X8 X13 20 *)
  w 0x8b040304;         (* arm_ADD X4 X24 X4 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x93cf508f;         (* arm_EXTR X15 X4 X15 20 *)
  w 0xd374cc84;         (* arm_LSL X4 X4 12 *)
  w 0x8b18014a;         (* arm_ADD X10 X10 X24 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0x93c48144;         (* arm_EXTR X4 X10 X4 32 *)
  w 0x9bce7e85;         (* arm_UMULH X5 X20 X14 *)
  w 0xba040063;         (* arm_ADCS X3 X3 X4 *)
  w 0x6f6014d2;         (* arm_USRA_VEC Q18 Q6 32 64 128 *)
  w 0xd374cd50;         (* arm_LSL X16 X10 12 *)
  w 0x93d725f8;         (* arm_EXTR X24 X15 X23 9 *)
  w 0xd374fd4a;         (* arm_LSR X10 X10 52 *)
  w 0x4e80581b;         (* arm_UZP2 Q27 Q0 Q0 32 *)
  w 0x8b0a0108;         (* arm_ADD X8 X8 X10 *)
  w 0x93cf246a;         (* arm_EXTR X10 X3 X15 9 *)
  w 0x93d126c4;         (* arm_EXTR X4 X22 X17 9 *)
  w 0x4e3a1ef9;         (* arm_AND_VEC Q25 Q23 Q26 128 *)
  w 0xd36cfd11;         (* arm_LSR X17 X8 44 *)
  w 0x93d0b10f;         (* arm_EXTR X15 X8 X16 44 *)
  w 0x93d626f0;         (* arm_EXTR X16 X23 X22 9 *)
  w 0x0ea12bc7;         (* arm_XTN Q7 Q30 32 *)
  w 0x4e083c88;         (* arm_UMOV X8 Q4 0 8 *)
  w 0xa9022818;         (* arm_STP X24 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x6ea02bbe;         (* arm_UADDLP Q30 Q29 32 *)
  w 0xa9014004;         (* arm_STP X4 X16 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9bd37e98;         (* arm_UMULH X24 X20 X19 *)
  w 0xba0f02af;         (* arm_ADCS X15 X21 X15 *)
  w 0x9a110170;         (* arm_ADC X16 X11 X17 *)
  w 0xeb13028b;         (* arm_SUBS X11 X20 X19 *)
  w 0x0ea12805;         (* arm_XTN Q5 Q0 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x93c325e3;         (* arm_EXTR X3 X15 X3 9 *)
  w 0x4e183c96;         (* arm_UMOV X22 Q4 1 8 *)
  w 0xda8b2575;         (* arm_CNEG X21 X11 Condition_CC *)
  w 0xeb0e018a;         (* arm_SUBS X10 X12 X14 *)
  w 0x4ea09f9f;         (* arm_MUL_VEC Q31 Q28 Q0 32 128 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda91222b;         (* arm_CINV X11 X17 Condition_CC *)
  w 0x4f6057c4;         (* arm_SHL_VEC Q4 Q30 32 64 128 *)
  w 0x2eb0c0bc;         (* arm_UMULL_VEC Q28 Q5 Q16 32 *)
  w 0x93cf2617;         (* arm_EXTR X23 X16 X15 9 *)
  w 0xab050104;         (* arm_ADDS X4 X8 X5 *)
  w 0x9b0a7eb1;         (* arm_MUL X17 X21 X10 *)
  w 0x2ea7c0b6;         (* arm_UMULL_VEC Q22 Q5 Q7 32 *)
  w 0x9a1f00af;         (* arm_ADC X15 X5 XZR *)
  w 0xab160084;         (* arm_ADDS X4 X4 X22 *)
  w 0x6ea02be2;         (* arm_UADDLP Q2 Q31 32 *)
  w 0xd349fe05;         (* arm_LSR X5 X16 9 *)
  w 0xba0101f0;         (* arm_ADCS X16 X15 X1 *)
  w 0x4e083e4f;         (* arm_UMOV X15 Q18 0 8 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x9bca7eaa;         (* arm_UMULH X10 X21 X10 *)
  w 0xab160216;         (* arm_ADDS X22 X16 X22 *)
  w 0x2eb48304;         (* arm_UMLAL_VEC Q4 Q24 Q20 32 *)
  w 0x2eb0c37e;         (* arm_UMULL_VEC Q30 Q27 Q16 32 *)
  w 0xa9035c03;         (* arm_STP X3 X23 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b0500e3;         (* arm_ADD X3 X7 X5 *)
  w 0x9a1f0030;         (* arm_ADC X16 X1 XZR *)
  w 0x6f6016dc;         (* arm_USRA_VEC Q28 Q22 32 64 128 *)
  w 0x9b137e97;         (* arm_MUL X23 X20 X19 *)
  w 0xca0b0221;         (* arm_EOR X1 X17 X11 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0x4e183e51;         (* arm_UMOV X17 Q18 1 8 *)
  w 0x2eb3c232;         (* arm_UMULL_VEC Q18 Q17 Q19 32 *)
  w 0xba010087;         (* arm_ADCS X7 X4 X1 *)
  w 0xca0b0141;         (* arm_EOR X1 X10 X11 *)
  w 0x2eb48239;         (* arm_UMLAL_VEC Q25 Q17 Q20 32 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0xba0102d6;         (* arm_ADCS X22 X22 X1 *)
  w 0x6f6016f2;         (* arm_USRA_VEC Q18 Q23 32 64 128 *)
  w 0x9bce7dc4;         (* arm_UMULH X4 X14 X14 *)
  w 0x9a0b0201;         (* arm_ADC X1 X16 X11 *)
  w 0xab08010a;         (* arm_ADDS X10 X8 X8 *)
  w 0x4f605457;         (* arm_SHL_VEC Q23 Q2 32 64 128 *)
  w 0xf9002003;         (* arm_STR X3 X0 (Immediate_Offset (word 64)) *)
  w 0xba0700e5;         (* arm_ADCS X5 X7 X7 *)
  w 0x4e301f90;         (* arm_AND_VEC Q16 Q28 Q16 128 *)
  w 0x6f60179e;         (* arm_USRA_VEC Q30 Q28 32 64 128 *)
  w 0xba1602c7;         (* arm_ADCS X7 X22 X22 *)
  w 0x4e183c75;         (* arm_UMOV X21 Q3 1 8 *)
  w 0xba01002b;         (* arm_ADCS X11 X1 X1 *)
  w 0x2ea78370;         (* arm_UMLAL_VEC Q16 Q27 Q7 32 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab1701f0;         (* arm_ADDS X16 X15 X23 *)
  w 0x9b0c7dc8;         (* arm_MUL X8 X14 X12 *)
  w 0x2ea780b7;         (* arm_UMLAL_VEC Q23 Q5 Q7 32 *)
  w 0x6f601732;         (* arm_USRA_VEC Q18 Q25 32 64 128 *)
  w 0x9bcc7dcf;         (* arm_UMULH X15 X14 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x6f60161e;         (* arm_USRA_VEC Q30 Q16 32 64 128 *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xab170203;         (* arm_ADDS X3 X16 X23 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab150158;         (* arm_ADDS X24 X10 X21 *)
  w 0x9bcc7d95;         (* arm_UMULH X21 X12 X12 *)
  w 0xba0100b0;         (* arm_ADCS X16 X5 X1 *)
  w 0xba1f00ea;         (* arm_ADCS X10 X7 XZR *)
  w 0x4e183eb1;         (* arm_UMOV X17 Q21 1 8 *)
  w 0xba1f0177;         (* arm_ADCS X23 X11 XZR *)
  w 0x9a1f02c5;         (* arm_ADC X5 X22 XZR *)
  w 0xab080081;         (* arm_ADDS X1 X4 X8 *)
  w 0xba0f0236;         (* arm_ADCS X22 X17 X15 *)
  w 0xa9401011;         (* arm_LDP X17 X4 X0 (Immediate_Offset (iword (&0))) *)
  w 0x4e083eab;         (* arm_UMOV X11 Q21 0 8 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9a1f02a8;         (* arm_ADC X8 X21 XZR *)
  w 0xab0a0176;         (* arm_ADDS X22 X11 X10 *)
  w 0x4e083c75;         (* arm_UMOV X21 Q3 0 8 *)
  w 0xba17002b;         (* arm_ADCS X11 X1 X23 *)
  w 0xa9412801;         (* arm_LDP X1 X10 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba0501ef;         (* arm_ADCS X15 X15 X5 *)
  w 0x9a1f0107;         (* arm_ADC X7 X8 XZR *)
  w 0xab150228;         (* arm_ADDS X8 X17 X21 *)
  w 0x4e183c97;         (* arm_UMOV X23 Q4 1 8 *)
  w 0xa9425405;         (* arm_LDP X5 X21 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba030091;         (* arm_ADCS X17 X4 X3 *)
  w 0xf9402004;         (* arm_LDR X4 X0 (Immediate_Offset (word 64)) *)
  w 0x4e083e43;         (* arm_UMOV X3 Q18 0 8 *)
  w 0xba180038;         (* arm_ADCS X24 X1 X24 *)
  w 0xa9004408;         (* arm_STP X8 X17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba100151;         (* arm_ADCS X17 X10 X16 *)
  w 0xa9434001;         (* arm_LDP X1 X16 X0 (Immediate_Offset (iword (&48))) *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba0b02a8;         (* arm_ADCS X8 X21 X11 *)
  w 0xa9022005;         (* arm_STP X5 X8 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x4e183eef;         (* arm_UMOV X15 Q23 1 8 *)
  w 0xba070215;         (* arm_ADCS X21 X16 X7 *)
  w 0xa9035401;         (* arm_STP X1 X21 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f008a;         (* arm_ADC X10 X4 XZR *)
  w 0xeb0c01c7;         (* arm_SUBS X7 X14 X12 *)
  w 0x4e183e50;         (* arm_UMOV X16 Q18 1 8 *)
  w 0xda8724e5;         (* arm_CNEG X5 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0601ab;         (* arm_SUBS X11 X13 X6 *)
  w 0x4e083ee8;         (* arm_UMOV X8 Q23 0 8 *)
  w 0xda8b2567;         (* arm_CNEG X7 X11 Condition_CC *)
  w 0xda842095;         (* arm_CINV X21 X4 Condition_CC *)
  w 0x4e083fcb;         (* arm_UMOV X11 Q30 0 8 *)
  w 0xab0302e4;         (* arm_ADDS X4 X23 X3 *)
  w 0x9b077cb6;         (* arm_MUL X22 X5 X7 *)
  w 0x4e183fd7;         (* arm_UMOV X23 Q30 1 8 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba0b01f0;         (* arm_ADCS X16 X15 X11 *)
  w 0x9a1f02eb;         (* arm_ADC X11 X23 XZR *)
  w 0x9bc77ca3;         (* arm_UMULH X3 X5 X7 *)
  w 0xa9014418;         (* arm_STP X24 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0x4e083c85;         (* arm_UMOV X5 Q4 0 8 *)
  w 0xeb13028f;         (* arm_SUBS X15 X20 X19 *)
  w 0xda8f25e7;         (* arm_CNEG X7 X15 Condition_CC *)
  w 0xf900200a;         (* arm_STR X10 X0 (Immediate_Offset (word 64)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090058;         (* arm_SUBS X24 X2 X9 *)
  w 0xda982711;         (* arm_CNEG X17 X24 Condition_CC *)
  w 0xda81202f;         (* arm_CINV X15 X1 Condition_CC *)
  w 0xab050097;         (* arm_ADDS X23 X4 X5 *)
  w 0x9bd17ce1;         (* arm_UMULH X1 X7 X17 *)
  w 0xba040118;         (* arm_ADCS X24 X8 X4 *)
  w 0xba08020a;         (* arm_ADCS X10 X16 X8 *)
  w 0xca1502c8;         (* arm_EOR X8 X22 X21 *)
  w 0xba100170;         (* arm_ADCS X16 X11 X16 *)
  w 0x9b117cf6;         (* arm_MUL X22 X7 X17 *)
  w 0xca0f0031;         (* arm_EOR X17 X1 X15 *)
  w 0x9a0b03e1;         (* arm_ADC X1 XZR X11 *)
  w 0xab05030b;         (* arm_ADDS X11 X24 X5 *)
  w 0xca150067;         (* arm_EOR X7 X3 X21 *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0xba180218;         (* arm_ADCS X24 X16 X24 *)
  w 0xba0a0024;         (* arm_ADCS X4 X1 X10 *)
  w 0xca0f02ca;         (* arm_EOR X10 X22 X15 *)
  w 0xba1003f0;         (* arm_ADCS X16 XZR X16 *)
  w 0x9a0103e1;         (* arm_ADC X1 XZR X1 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba070216;         (* arm_ADCS X22 X16 X7 *)
  w 0x9a150027;         (* arm_ADC X7 X1 X21 *)
  w 0xeb0c0275;         (* arm_SUBS X21 X19 X12 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xda9526a1;         (* arm_CNEG X1 X21 Condition_CC *)
  w 0xeb0201b5;         (* arm_SUBS X21 X13 X2 *)
  w 0xda842090;         (* arm_CINV X16 X4 Condition_CC *)
  w 0xda9526a4;         (* arm_CNEG X4 X21 Condition_CC *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba0a02f5;         (* arm_ADCS X21 X23 X10 *)
  w 0x9b047c37;         (* arm_MUL X23 X1 X4 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9bc47c21;         (* arm_UMULH X1 X1 X4 *)
  w 0xba0f0318;         (* arm_ADCS X24 X24 X15 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba0f02d6;         (* arm_ADCS X22 X22 X15 *)
  w 0xca1002f1;         (* arm_EOR X17 X23 X16 *)
  w 0x9a0f00ef;         (* arm_ADC X15 X7 X15 *)
  w 0xeb0e0287;         (* arm_SUBS X7 X20 X14 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0c028a;         (* arm_SUBS X10 X20 X12 *)
  w 0xda8a2557;         (* arm_CNEG X23 X10 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xeb0900cc;         (* arm_SUBS X12 X6 X9 *)
  w 0xda842094;         (* arm_CINV X20 X4 Condition_CC *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba110311;         (* arm_ADCS X17 X24 X17 *)
  w 0x9b0c7ce4;         (* arm_MUL X4 X7 X12 *)
  w 0xba010108;         (* arm_ADCS X8 X8 X1 *)
  w 0x9bcc7ce1;         (* arm_UMULH X1 X7 X12 *)
  w 0xba1002d8;         (* arm_ADCS X24 X22 X16 *)
  w 0x9a1001e7;         (* arm_ADC X7 X15 X16 *)
  w 0xeb0901ac;         (* arm_SUBS X12 X13 X9 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xda8a214d;         (* arm_CINV X13 X10 Condition_CC *)
  w 0xeb0e0273;         (* arm_SUBS X19 X19 X14 *)
  w 0x9b0c7ee9;         (* arm_MUL X9 X23 X12 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca140030;         (* arm_EOR X16 X1 X20 *)
  w 0xeb0200d6;         (* arm_SUBS X22 X6 X2 *)
  w 0x9bcc7eec;         (* arm_UMULH X12 X23 X12 *)
  w 0xca140081;         (* arm_EOR X1 X4 X20 *)
  w 0xda8a2144;         (* arm_CINV X4 X10 Condition_CC *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xb100069f;         (* arm_CMN X20 (rvalue (word 1)) *)
  w 0xba01016f;         (* arm_ADCS X15 X11 X1 *)
  w 0xca0d0186;         (* arm_EOR X6 X12 X13 *)
  w 0xba10006a;         (* arm_ADCS X10 X3 X16 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0xca0d0137;         (* arm_EOR X23 X9 X13 *)
  w 0xba140102;         (* arm_ADCS X2 X8 X20 *)
  w 0x9b167e6b;         (* arm_MUL X11 X19 X22 *)
  w 0xba140318;         (* arm_ADCS X24 X24 X20 *)
  w 0x9a1400e7;         (* arm_ADC X7 X7 X20 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0x9bd67e76;         (* arm_UMULH X22 X19 X22 *)
  w 0xba060231;         (* arm_ADCS X17 X17 X6 *)
  w 0xca0402cc;         (* arm_EOR X12 X22 X4 *)
  w 0x93d5fdf6;         (* arm_EXTR X22 X15 X21 63 *)
  w 0xba0d0048;         (* arm_ADCS X8 X2 X13 *)
  w 0x93c5feb5;         (* arm_EXTR X21 X21 X5 63 *)
  w 0xa9405c10;         (* arm_LDP X16 X23 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba0d0314;         (* arm_ADCS X20 X24 X13 *)
  w 0xca040161;         (* arm_EOR X1 X11 X4 *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xa9411c02;         (* arm_LDP X2 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0x93cffc33;         (* arm_EXTR X19 X1 X15 63 *)
  w 0xba0c022e;         (* arm_ADCS X14 X17 X12 *)
  w 0x93c1fdc1;         (* arm_EXTR X1 X14 X1 63 *)
  w 0xd37ff8b1;         (* arm_LSL X17 X5 1 *)
  w 0xba040108;         (* arm_ADCS X8 X8 X4 *)
  w 0x93ce210c;         (* arm_EXTR X12 X8 X14 8 *)
  w 0xa9422c0f;         (* arm_LDP X15 X11 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba040289;         (* arm_ADCS X9 X20 X4 *)
  w 0x9a0400c3;         (* arm_ADC X3 X6 X4 *)
  w 0xab100190;         (* arm_ADDS X16 X12 X16 *)
  w 0x93c82126;         (* arm_EXTR X6 X9 X8 8 *)
  w 0xa943300e;         (* arm_LDP X14 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x93c92068;         (* arm_EXTR X8 X3 X9 8 *)
  w 0xba1700d4;         (* arm_ADCS X20 X6 X23 *)
  w 0xf9402018;         (* arm_LDR X24 X0 (Immediate_Offset (word 64)) *)
  w 0xd348fc66;         (* arm_LSR X6 X3 8 *)
  w 0xba020108;         (* arm_ADCS X8 X8 X2 *)
  w 0x92402022;         (* arm_AND X2 X1 (rvalue (word 511)) *)
  w 0x8a080281;         (* arm_AND X1 X20 X8 *)
  w 0xba0700c4;         (* arm_ADCS X4 X6 X7 *)
  w 0xba0f0223;         (* arm_ADCS X3 X17 X15 *)
  w 0x8a040021;         (* arm_AND X1 X1 X4 *)
  w 0xba0b02a9;         (* arm_ADCS X9 X21 X11 *)
  w 0x8a030021;         (* arm_AND X1 X1 X3 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0x8a090021;         (* arm_AND X1 X1 X9 *)
  w 0x8a060035;         (* arm_AND X21 X1 X6 *)
  w 0xba0c026e;         (* arm_ADCS X14 X19 X12 *)
  w 0x9a020301;         (* arm_ADC X1 X24 X2 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xb277d82c;         (* arm_ORR X12 X1 (rvalue (word 18446744073709551104)) *)
  w 0xd349fc21;         (* arm_LSR X1 X1 9 *)
  w 0xba01021f;         (* arm_ADCS XZR X16 X1 *)
  w 0x8a0e02b5;         (* arm_AND X21 X21 X14 *)
  w 0xba1f02bf;         (* arm_ADCS XZR X21 XZR *)
  w 0xba1f019f;         (* arm_ADCS XZR X12 XZR *)
  w 0xba010215;         (* arm_ADCS X21 X16 X1 *)
  w 0xba1f0281;         (* arm_ADCS X1 X20 XZR *)
  w 0xba1f0113;         (* arm_ADCS X19 X8 XZR *)
  w 0xa9000415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f0081;         (* arm_ADCS X1 X4 XZR *)
  w 0xba1f0075;         (* arm_ADCS X21 X3 XZR *)
  w 0xa9010413;         (* arm_STP X19 X1 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xa9020415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba1f00d5;         (* arm_ADCS X21 X6 XZR *)
  w 0xba1f01c1;         (* arm_ADCS X1 X14 XZR *)
  w 0xa9030415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0x92402021;         (* arm_AND X1 X1 (rvalue (word 511)) *)
  w 0xf9002001;         (* arm_STR X1 X0 (Immediate_Offset (word 64)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xf940202e;         (* arm_LDR X14 X1 (Immediate_Offset (word 64)) *)
  w 0xd349fdcf;         (* arm_LSR X15 X14 9 *)
  w 0x910005ef;         (* arm_ADD X15 X15 (rvalue (word 1)) *)
  w 0xd2937ee2;         (* arm_MOV X2 (rvalue (word 39927)) *)
  w 0xf2add8e2;         (* arm_MOVK X2 (word 28359) 16 *)
  w 0xf2c91c22;         (* arm_MOVK X2 (word 18657) 32 *)
  w 0xf2e89202;         (* arm_MOVK X2 (word 17552) 48 *)
  w 0x9b0f7c46;         (* arm_MUL X6 X2 X15 *)
  w 0xd2970a23;         (* arm_MOV X3 (rvalue (word 47185)) *)
  w 0xf2aecc63;         (* arm_MOVK X3 (word 30307) 16 *)
  w 0xf2c6c8e3;         (* arm_MOVK X3 (word 13895) 32 *)
  w 0xf2f88943;         (* arm_MOVK X3 (word 50250) 48 *)
  w 0x9b0f7c67;         (* arm_MUL X7 X3 X15 *)
  w 0xd28b45e4;         (* arm_MOV X4 (rvalue (word 23087)) *)
  w 0xf2a11ec4;         (* arm_MOVK X4 (word 2294) 16 *)
  w 0xf2dfd6e4;         (* arm_MOVK X4 (word 65207) 32 *)
  w 0xf2f00664;         (* arm_MOVK X4 (word 32819) 48 *)
  w 0x9b0f7c88;         (* arm_MUL X8 X4 X15 *)
  w 0xd28d3285;         (* arm_MOV X5 (rvalue (word 27028)) *)
  w 0xf2a81a05;         (* arm_MOVK X5 (word 16592) 16 *)
  w 0xf2cf0f85;         (* arm_MOVK X5 (word 30844) 32 *)
  w 0xf2f5cf25;         (* arm_MOVK X5 (word 44665) 48 *)
  w 0x9b0f7ca9;         (* arm_MUL X9 X5 X15 *)
  w 0xd37ef5ea;         (* arm_LSL X10 X15 2 *)
  w 0x8b0f014a;         (* arm_ADD X10 X10 X15 *)
  w 0x9bcf7c4d;         (* arm_UMULH X13 X2 X15 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9bcf7c6d;         (* arm_UMULH X13 X3 X15 *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0x9bcf7c8d;         (* arm_UMULH X13 X4 X15 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x9bcf7cad;         (* arm_UMULH X13 X5 X15 *)
  w 0x9a0d014a;         (* arm_ADC X10 X10 X13 *)
  w 0xa940342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&0))) *)
  w 0xab0c00c6;         (* arm_ADDS X6 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0xa941342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xa9422c2d;         (* arm_LDP X13 X11 X1 (Immediate_Offset (iword (&32))) *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xa943342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xb277d9ce;         (* arm_ORR X14 X14 (rvalue (word 18446744073709551104)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0x8a0f0042;         (* arm_AND X2 X2 X15 *)
  w 0xeb0200c6;         (* arm_SUBS X6 X6 X2 *)
  w 0x8a0f0063;         (* arm_AND X3 X3 X15 *)
  w 0xfa0300e7;         (* arm_SBCS X7 X7 X3 *)
  w 0x8a0f0084;         (* arm_AND X4 X4 X15 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x8a0f00a5;         (* arm_AND X5 X5 X15 *)
  w 0xfa050129;         (* arm_SBCS X9 X9 X5 *)
  w 0xd28000a2;         (* arm_MOV X2 (rvalue (word 5)) *)
  w 0x8a0f0042;         (* arm_AND X2 X2 X15 *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f01ce;         (* arm_SBC X14 X14 XZR *)
  w 0x924021ce;         (* arm_AND X14 X14 (rvalue (word 511)) *)
  w 0xa9001c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9012408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa903340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p521_jscalarmulbase_table_data =
  last p521_jscalarmulbase_const_data_list;;

let P521_JSCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmulbase_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the table scan (the local subroutine              *)
(* Lp521_jscalarmulbase_p521_jmixadd_scan) and its three local field         *)
(* operations, read from the object file: they have no relocations.          *)
(* ------------------------------------------------------------------------- *)

let p521_jscalarmulbase_madd_mc,
    p521_jscalarmulbase_mul_scan_mc,
    p521_jscalarmulbase_sqr_mc,
    p521_jscalarmulbase_sub_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/p521/p521_jscalarmulbase.o") in
  let sub name a n = define_word_list name (term_of_bytes (Bytes.sub text a n)) in
  sub "p521_jscalarmulbase_madd_mc" 0x185c 0x1620,
  sub "p521_jscalarmulbase_mul_scan_mc" 0x1b34 0xc48,
  sub "p521_jscalarmulbase_sqr_mc" 0x277c 0x674,
  sub "p521_jscalarmulbase_sub_mc" 0x2df0 0x8c;;

let P521_JSCALARMULBASE_MADD_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmulbase_madd_mc;;

let P521_JSCALARMULBASE_MUL_SCAN_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmulbase_mul_scan_mc;;

let P521_JSCALARMULBASE_SQR_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmulbase_sqr_mc;;

let P521_JSCALARMULBASE_SUB_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmulbase_sub_mc;;

(* ------------------------------------------------------------------------- *)
(* The scan of the multiplication: 8 entries e, ..., e + 7 of the row at     *)
(* x29 = row + 144 * e into v16-v24 (from the selection after e entries),    *)
(* loaded into v0-v7, with the mask in v25, the counter in v26, bf in v27    *)
(* and 1 in v28; x29 is advanced by 1152.                                    *)
(* ------------------------------------------------------------------------- *)

let p521_jsmb_scanregs =
  {scan_acc = 16; scan_mask = 25; scan_cnt = 26; scan_bf = 27;
   scan_one = 28; scan_tmp = 0--7};;

let p521_jsmb_mul_scan =
  let sc = p521_hmb_scan_analyse p521_jsmb_scanregs "X29"
            (Some `e:num`) (Some `e + 8 <= 64`)
            P521_JSCALARMULBASE_MUL_SCAN_EXEC 0 0xc48
            ((map (fun k -> 16 + k,P521_hmb_sel 0) (0--8)) @
             [26,P521_hmb_cnt 0; 27,P521_hmb_bf; 28,P521_hmb_one]) in
  let st,ptr = p521_hmb_scan_final sc in
  if p521_hmb_scan_length sc <> 161 || ptr <> 1152 ||
     map (fun k -> assoc (16 + k) st) (0--8) <> replicate (P521_hmb_sel 8) 9
  then failwith "p521_jsmb_mul_scan: not the expected scan" else sc;;

let p521_jsmb_mul_scan_goal = parse_term(
 "!e z x y a b row bf tt pc stackpointer returnaddress.
        aligned 16 stackpointer /\\ e + 8 <= 64 /\\
        nonoverlapping (word pc,0xc48) (z,8 * 9) /\\
        nonoverlapping (word_add stackpointer (word 432),8 * 9)
                       (word pc,0xc48) /\\
        nonoverlapping (word_add stackpointer (word 432),8 * 9) (x,8 * 9) /\\
        nonoverlapping (word_add stackpointer (word 432),8 * 9) (y,8 * 9) /\\
        nonoverlapping (word_add stackpointer (word 432),8 * 9) (z,8 * 9) /\\
        nonoverlapping (row,9216) (z,8 * 9) /\\
        nonoverlapping (row,9216) (word_add stackpointer (word 432),8 * 9)
        ==> ensures arm
             (\\s. aligned_bytes_loaded s (word pc)
                    p521_jscalarmulbase_mul_scan_mc /\\
                  read PC s = word pc /\\
                  read SP s = stackpointer /\\
                  read X30 s = returnaddress /\\
                  C_ARGUMENTS [z; x; y] s /\\
                  bignum_from_memory (x,9) s = a /\\
                  bignum_from_memory (y,9) s = b /\\
                  " ^ p521_hmb_scan_state p521_jsmb_mul_scan 0 "s" ^ ")
             (\\s. read PC s = returnaddress /\\
                  (a < p_521 /\\ b < p_521
                   ==> bignum_from_memory (z,9) s = (a * b) MOD p_521) /\\
                  " ^ p521_hmb_scan_state p521_jsmb_mul_scan 161 "s" ^ ")
             (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9;
                         X10; X11; X12; X13; X14; X15; X16; X17; X19;
                         X20; X21; X22; X23; X24; X25; X29] ,,
              MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                         Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24;
                         Q25; Q26] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bignum(z,9);
                     memory :> bignum(word_add stackpointer (word 432),9)])");;

let P521_JSCALARMULBASE_LOCAL_SQR_CORRECT = time prove
 (`!z x n pc returnaddress.
        nonoverlapping (word pc,0x674) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p521_jscalarmulbase_sqr_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,9) s = n)
             (\s. read PC s = returnaddress /\
                  (n < p_521
                   ==> bignum_from_memory (z,9) s = (n EXP 2) MOD p_521))
             (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                         X14; X15; X16; X17; X19; X20; X21; X22; X23; X24] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bignum(z,9)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `n:num`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n < p_521 assumption for simplicity's sake ***)

  ASM_CASES_TAC `n < p_521` THENL
   [ASM_REWRITE_TAC[]; ARM_SIM_TAC P521_JSCALARMULBASE_SQR_EXEC (1--413)] THEN

  (*** Digitize, deduce the bound on the top word specifically ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  SUBGOAL_THEN `n DIV 2 EXP 512 < 2 EXP 9` MP_TAC THENL
   [UNDISCH_TAC `n < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (funpow 3 LAND_CONV) [SYM th]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    DISCH_TAC] THEN

  (*** The 4x4 squaring of the top "half" ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [5; 6; 13; 18; 19; 21; 22; 23; 24; 25; 27; 28; 29; 30; 31;
    32; 33; 34; 35; 36; 37; 41; 42; 43; 44; 45; 46; 47; 48; 49;
    50; 51; 52; 53; 54; 58; 59; 60; 61; 62; 63; 64; 65; 66; 67]
   (1--67) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[n_4; n_5; n_6; n_7] EXP 2 =
    bignum_of_wordlist
      [mullo_s35; sum_s44; sum_s47; sum_s48; sum_s64; sum_s65; sum_s66;
       sum_s67]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[lemma1; lemma2] THEN REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64; ADD_CLAUSES; VAL_WORD_BITVAL] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN FIRST_ASSUM
     (MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
      DECARRY_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The complicated augmentation with the little word contribution ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [70; 80; 88; 96; 104; 119; 127; 135; 142; 144]
   (68--144) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[n_4; n_5; n_6; n_7; n_8] EXP 2 +
    2 * val n_8 * bignum_of_wordlist[n_0; n_1; n_2; n_3] =
    bignum_of_wordlist[sum_s80; sum_s88; sum_s96; sum_s104;
                       sum_s119; sum_s127; sum_s135; sum_s142; sum_s144]`
  ASSUME_TAC THENL
   [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,1)] THEN
    ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; ARITH_RULE
     `(l + 2 EXP 256 * h) EXP 2 =
      2 EXP 512 * h EXP 2 + 2 EXP 256 * (2 * h) * l + l EXP 2`] THEN
    REWRITE_TAC[ARITH_RULE
     `(x + 2 EXP 256 * (2 * c) * h + y) + 2 * c * l =
      x + y + 2 * c * (l + 2 EXP 256 * h)`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      MATCH_MP_TAC(ARITH_RULE
       `c2 < 2 EXP 9 EXP 2 /\ x < 2 EXP 512 /\ c * y <= 2 EXP 9 * 2 EXP 512
        ==> 2 EXP 512 * c2 + x + 2 * c * y < 2 EXP 576`) THEN
      ASM_REWRITE_TAC[EXP_MONO_LT; ARITH_EQ] THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC LE_MULT2 THEN ASM_SIMP_TAC[LT_IMP_LE]] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ASM_REWRITE_TAC[ARITH_RULE
     `(x + 2 EXP 256 * (2 * c) * h + y) + 2 * c * l =
      x + y + 2 * c * (l + 2 EXP 256 * h)`] THEN
    REWRITE_TAC[GSYM(BIGNUM_OF_WORDLIST_SPLIT_RULE(4,4))] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64; ADD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 EXP 52 - 1`)) THEN
    REWRITE_TAC[WORD_RULE
     `word(val(word_add (x:int64) x) * val(y:int64)):int64 =
      word(2 * val x * val y)`] THEN
    MAP_EVERY ABBREV_TAC
     [`d0:int64 = word_and n_0 (word (2 EXP 52 - 1))`;
      `d1:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_1 n_0) (52,64))
                           (word (2 EXP 52 - 1))`;
      `d2:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_2 n_1) (40,64))
                           (word (2 EXP 52 - 1))`;
      `d3:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_3 n_2) (28,64))
                           (word (2 EXP 52 - 1))`;
      `d4:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_4 n_3) (16,64))
                           (word (2 EXP 52 - 1))`;
      `d5:int64 = word_and (word_ushr n_4 4) (word (2 EXP 52 - 1))`;
      `d6:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_5 n_4) (56,64))
                           (word (2 EXP 52 - 1))`;
      `d7:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_6 n_5) (44,64))
                           (word (2 EXP 52 - 1))`;
      `d8:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) n_7 n_6) (32,64))
                           (word (2 EXP 52 - 1))`;
      `d9:int64 = word_ushr n_7 20`;
      `e0:int64 = word(2 * val(n_8:int64) * val(d0:int64))`;
      `e1:int64 =
       word_add(word(2 * val(n_8:int64) * val(d1:int64))) (word_ushr e0 52)`;
      `e2:int64 =
       word_add(word(2 * val(n_8:int64) * val(d2:int64))) (word_ushr e1 52)`;
      `e3:int64 =
       word_add(word(2 * val(n_8:int64) * val(d3:int64))) (word_ushr e2 52)`;
      `e4:int64 =
       word_add(word(2 * val(n_8:int64) * val(d4:int64))) (word_ushr e3 52)`;
      `e5:int64 =
       word_add(word(2 * val(n_8:int64) * val(d5:int64))) (word_ushr e4 52)`;
      `e6:int64 =
       word_add(word(2 * val(n_8:int64) * val(d6:int64))) (word_ushr e5 52)`;
      `e7:int64 =
       word_add(word(2 * val(n_8:int64) * val(d7:int64))) (word_ushr e6 52)`;
      `e8:int64 =
       word_add(word(2 * val(n_8:int64) * val(d8:int64))) (word_ushr e7 52)`;
      `e9:int64 =
       word_add(word(2 * val(n_8:int64) * val(d9:int64))) (word_ushr e8 52)`;
      `f0:int64 = word_subword
       ((word_join:int64->int64->int128) e1 (word_shl e0 12)) (12,64)`;
      `f1:int64 = word_subword
       ((word_join:int64->int64->int128) e2 (word_shl e1 12)) (24,64)`;
      `f2:int64 = word_subword
       ((word_join:int64->int64->int128) e3 (word_shl e2 12)) (36,64)`;
      `f3:int64 = word_subword
       ((word_join:int64->int64->int128) e4 (word_shl e3 12)) (48,64)`;
      `f4:int64 = word_subword
        ((word_join:int64->int64->int128) e6
        (word_shl (word_subword ((word_join:int64->int64->int128) e5
              (word_shl e4 12)) (60,64)) 8)) (8,64)`;
      `f5:int64 = word_subword
       ((word_join:int64->int64->int128) e7 (word_shl e6 12)) (20,64)`;
      `f6:int64 = word_subword
        ((word_join:int64->int64->int128) e8 (word_shl e7 12)) (32,64)`;
      `f7:int64 = word_subword
        ((word_join:int64->int64->int128) e9 (word_shl e8 12)) (44,64)`;
      `f8:int64 = word_ushr e9 44`] THEN
    SUBGOAL_THEN
     `2 * val(n_8:int64) *
      bignum_of_wordlist[n_0; n_1; n_2; n_3; n_4; n_5; n_6; n_7] =
      bignum_of_wordlist[f0;f1;f2;f3;f4;f5;f6;f7;f8]`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `bignum_of_wordlist[n_0; n_1; n_2; n_3; n_4; n_5; n_6; n_7] =
        ITLIST (\(h:int64) t. val h + 2 EXP 52 * t)
               [d0;d1;d2;d3;d4;d5;d6;d7;d8;d9] 0 /\
        bignum_of_wordlist[f0; f1; f2; f3; f4; f5; f6; f7; f8] =
        2 EXP 520 * val(e9:int64) DIV 2 EXP 52 +
        ITLIST (\(h:int64) t. val h MOD 2 EXP 52 + 2 EXP 52 * t)
               [e0; e1; e2; e3; e4; e5; e6; e7; e8; e9] 0`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[ITLIST; ADD_CLAUSES; MULT_CLAUSES; bignum_of_wordlist] THEN
        REWRITE_TAC[GSYM VAL_WORD_USHR; GSYM VAL_WORD_AND_MASK_WORD] THEN
        CONJ_TAC THENL
         [MAP_EVERY EXPAND_TAC
           ["d0"; "d1"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"; "d8"; "d9"];
          MAP_EVERY EXPAND_TAC
           ["f0"; "f1"; "f2"; "f3"; "f4"; "f5"; "f6"; "f7"; "f8"]] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
        REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
        REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
        REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                    BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
        ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC NUM_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `2 * val(n_8:int64) * val(d0:int64) = val (e0:int64) /\
        2 * val n_8 * val(d1:int64) + val e0 DIV 2 EXP 52 = val(e1:int64) /\
        2 * val n_8 * val(d2:int64) + val e1 DIV 2 EXP 52 = val(e2:int64) /\
        2 * val n_8 * val(d3:int64) + val e2 DIV 2 EXP 52 = val(e3:int64) /\
        2 * val n_8 * val(d4:int64) + val e3 DIV 2 EXP 52 = val(e4:int64) /\
        2 * val n_8 * val(d5:int64) + val e4 DIV 2 EXP 52 = val(e5:int64) /\
        2 * val n_8 * val(d6:int64) + val e5 DIV 2 EXP 52 = val(e6:int64) /\
        2 * val n_8 * val(d7:int64) + val e6 DIV 2 EXP 52 = val(e7:int64) /\
        2 * val n_8 * val(d8:int64) + val e7 DIV 2 EXP 52 = val(e8:int64) /\
        2 * val n_8 * val(d9:int64) + val e8 DIV 2 EXP 52 = val(e9:int64)`
      MP_TAC THENL [ALL_TAC; REWRITE_TAC[ITLIST] THEN ARITH_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_USHR; DIMINDEX_64] THEN
      CONV_TAC SYM_CONV THEN CONV_TAC MOD_DOWN_CONV THEN
      MATCH_MP_TAC MOD_LT THEN
      (MATCH_MP_TAC(ARITH_RULE
        `n * d <= 2 EXP 9 * 2 EXP 52 /\ e < 2 EXP 64
         ==> 2 * n * d + e DIV 2 EXP 52 < 2 EXP 64`) ORELSE
       MATCH_MP_TAC(ARITH_RULE
        `n * d <= 2 EXP 9 * 2 EXP 52 ==> 2 * n * d < 2 EXP 64`)) THEN
      REWRITE_TAC[VAL_BOUND_64] THEN MATCH_MP_TAC LE_MULT2 THEN
      CONJ_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC
       ["d0"; "d1"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"; "d8"; "d9"] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN TRY ARITH_TAC THEN
      REWRITE_TAC[VAL_WORD_USHR] THEN MATCH_MP_TAC
       (ARITH_RULE `n < 2 EXP 64 ==> n DIV 2 EXP 20 < 2 EXP 52`) THEN
      MATCH_ACCEPT_TAC VAL_BOUND_64;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o rev o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Rotation of the high portion ***)

  ARM_STEPS_TAC P521_JSCALARMULBASE_SQR_EXEC (145--160) THEN
  ABBREV_TAC
   `htop:int64 =
    word_add (word_and sum_s80 (word 511)) (word_ushr sum_s144 9)` THEN
  SUBGOAL_THEN `val(htop:int64) < 2 EXP 56` ASSUME_TAC THENL
   [EXPAND_TAC "htop" THEN REWRITE_TAC[VAL_WORD_ADD] THEN
    W(MP_TAC o PART_MATCH lhand MOD_LE o lhand o snd) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] LET_TRANS) THEN
    REWRITE_TAC[DIMINDEX_64; SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_AND_MASK_WORD] THEN
    MP_TAC(ISPEC `sum_s144:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `h = bignum_of_wordlist
    [word_subword ((word_join:int64->int64->int128) sum_s88 sum_s80) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s96 sum_s88) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s104 sum_s96) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s119 sum_s104) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s127 sum_s119) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s135 sum_s127) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s142 sum_s135) (9,64);
     word_subword ((word_join:int64->int64->int128) sum_s144 sum_s142) (9,64);
     htop]` THEN
  SUBGOAL_THEN
   `n EXP 2 MOD p_521 =
    (2 EXP 257 * bignum_of_wordlist[n_0;n_1;n_2;n_3] *
                 bignum_of_wordlist[n_4;n_5;n_6;n_7] +
     bignum_of_wordlist[n_0;n_1;n_2;n_3] EXP 2 + h) MOD p_521`
  SUBST1_TAC THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,5)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,1)] THEN
    REWRITE_TAC[ARITH_RULE
     `(l + 2 EXP 256 * (h + 2 EXP 256 * c)) EXP 2 =
      2 EXP 257 * l * h + l EXP 2 +
      2 EXP 512 * ((h + 2 EXP 256 * c) EXP 2 + 2 * c * l)`] THEN
    REWRITE_TAC[GSYM(BIGNUM_OF_WORDLIST_SPLIT_RULE(4,1))] THEN
    REWRITE_TAC[GSYM CONG; CONG_ADD_LCANCEL_EQ] THEN
    ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[bignum_of_wordlist] THEN
    SUBGOAL_THEN
    `val(htop:int64) =
     val(word_and sum_s80 (word 511):int64) + val(word_ushr sum_s144 9:int64)`
    SUBST1_TAC THENL
     [EXPAND_TAC "htop" THEN
      REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
      REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_AND_MASK_WORD] THEN
      MP_TAC(ISPEC `sum_s144:int64` VAL_BOUND_64) THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE; p_521; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
    REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Squaring of the lower "half" ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [161; 162; 169; 174; 175; 177; 178; 179; 180; 181; 183; 184; 185; 186; 187;
    188; 189; 190; 191; 192; 193; 197; 198; 199; 200; 201; 202; 203; 204; 205;
    206; 207; 208; 209; 210; 214; 215; 216; 217; 218; 219; 220; 221; 222; 223]
   (161--223) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[n_0; n_1; n_2; n_3] EXP 2 =
    bignum_of_wordlist
     [mullo_s191; sum_s200; sum_s203; sum_s204;
      sum_s220; sum_s221; sum_s222; sum_s223]`
  SUBST1_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[lemma1; lemma2] THEN REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64; ADD_CLAUSES; VAL_WORD_BITVAL] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN FIRST_ASSUM
     (MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
      DECARRY_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Addition of low and rotated high parts ***)

  SUBGOAL_THEN `h < 2 EXP 568` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    MATCH_MP_TAC(ARITH_RULE
     `l < 2 EXP (64 * 8) /\ h < 2 EXP 56
      ==> l + 2 EXP 512 * h < 2 EXP 568`) THEN
    ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
    MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN

  ABBREV_TAC
   `hl = bignum_of_wordlist
         [mullo_s191; sum_s200; sum_s203; sum_s204; sum_s220; sum_s221;
          sum_s222; sum_s223] + h` THEN
  SUBGOAL_THEN `hl < 2 EXP 569` ASSUME_TAC THENL
   [EXPAND_TAC "hl" THEN MATCH_MP_TAC(ARITH_RULE
     `l < 2 EXP (64 * 8) /\ h < 2 EXP 568 ==> l + h < 2 EXP 569`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [225; 226; 229; 230; 233; 234; 237; 238; 241] (224--242) THEN

  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s225;sum_s226;sum_s229;sum_s230;
      sum_s233;sum_s234;sum_s237;sum_s238;sum_s241] = hl`
  MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES; INTEGER_CLOSED; LE_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `hl < 2 EXP 569 ==> hl < 2 EXP 576`] THEN
    MAP_EVERY EXPAND_TAC ["hl"; "h"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(K ALL_TAC o check ((=) `hl:num` o rand o concl)) THEN
    DISCH_TAC] THEN

  (*** The cross-multiplication ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [243; 244; 245; 246; 248; 250; 252; 254; 255; 256; 257; 258;
    259; 260; 261; 262; 263; 264; 265; 271; 276; 278; 279; 285;
    290; 292; 293; 294; 295; 296; 297; 303; 308; 310; 311; 312;
    318; 323; 325; 326; 327; 328; 329; 335; 340; 342; 343; 344;
    345; 351; 356; 358; 359; 360; 361]
   (243--361) THEN

  SUBGOAL_THEN
   `bignum_of_wordlist[n_0;n_1;n_2;n_3] *
    bignum_of_wordlist[n_4;n_5;n_6;n_7] =
    bignum_of_wordlist
     [mullo_s243; sum_s290; sum_s323; sum_s356;
      sum_s358; sum_s359; sum_s360; sum_s361]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[lemma1; lemma2] THEN REWRITE_TAC[WORD_XOR_MASK] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT]) THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN FIRST_ASSUM
     (MP_TAC o end_itlist CONJ o filter (is_ratconst o rand o concl) o
      DECARRY_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Addition of the rotated cross-product to the running total ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC
   [364; 366; 369; 372; 376; 379; 383; 386; 391] (362--391) THEN
  MAP_EVERY ABBREV_TAC
  [`m0:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s359 sum_s358) (8,64)`;
  `m1:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s360 sum_s359) (8,64)`;
  `m2:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s361 sum_s360) (8,64)`;
  `m3:int64 = word_ushr sum_s361 8`;
  `m4:int64 = word_shl mullo_s243 1`;
  `m5:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s290 mullo_s243) (63,64)`;
  `m6:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s323 sum_s290) (63,64)`;
  `m7:int64 = word_subword
    ((word_join:int64->int64->int128) sum_s356 sum_s323) (63,64)`;
  `m8:int64 = word_and
     (word_subword ((word_join:int64->int64->int128) sum_s358 sum_s356)
     (63,64)) (word 511)`] THEN

  SUBGOAL_THEN
   `(2 EXP 257 * bignum_of_wordlist
         [mullo_s243; sum_s290; sum_s323; sum_s356;
          sum_s358; sum_s359; sum_s360; sum_s361] + hl) MOD p_521 =
    (bignum_of_wordlist[m0;m1;m2;m3;m4;m5;m6;m7;m8] + hl) MOD p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CONG; CONG_ADD_RCANCEL_EQ] THEN
    MAP_EVERY EXPAND_TAC
     ["m0"; "m1"; "m2"; "m3"; "m4"; "m5"; "m6"; "m7"; "m8"] THEN
    REWRITE_TAC[REAL_CONGRUENCE; p_521; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
    REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    REAL_INTEGER_TAC;
    ALL_TAC] THEN

  ABBREV_TAC
   `m = bignum_of_wordlist
         [sum_s364; sum_s366; sum_s369; sum_s372; sum_s376;
          sum_s379; sum_s383; sum_s386; sum_s391]` THEN
  SUBGOAL_THEN `m < 2 EXP 576` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [m0; m1; m2; m3; m4; m5; m6; m7; m8] + hl = m`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
      MATCH_MP_TAC(ARITH_RULE
       `l < 2 EXP (64 * 8) /\ hl < 2 EXP 569 /\ h < 2 EXP 56
        ==> (l + 2 EXP 512 * h) + hl < 2 EXP 576`) THEN
      ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
        REWRITE_TAC[LENGTH] THEN ARITH_TAC;
        EXPAND_TAC "m8" THEN
        REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
        REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED; LE_0; REAL_OF_NUM_CLAUSES] THEN
    MAP_EVERY EXPAND_TAC ["hl"; "m"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `m MOD p_521 = (m DIV 2 EXP 521 + m MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `m = 2 EXP 521 * m DIV 2 EXP 521 + m MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m DIV 2 EXP 521 < 2 EXP 64 /\ m MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `m < 2 EXP 576` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  ARM_STEPS_TAC P521_JSCALARMULBASE_SQR_EXEC (392--394) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64;
      NUM_REDUCE_CONV `9 MOD 64`]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `h:num` o concl))) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s391 9`;
    `d:int64 = word_or sum_s391 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s366 (word_and sum_s369 (word_and sum_s372
      (word_and sum_s376 (word_and sum_s379
         (word_and sum_s383 sum_s386)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC (395--397) (395--397) THEN
  SUBGOAL_THEN
   `carry_s397 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s364:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SQR_EXEC (398--406) (398--413) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s413" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s391:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s391:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s364; sum_s366; sum_s369; sum_s372; sum_s376;
      sum_s379; sum_s383; sum_s386] =
    m MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= m MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s397`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s397" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s366; sum_s369; sum_s372; sum_s376; sum_s379; sum_s383; sum_s386] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s364:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < m ==> (a < m - 1 <=> ~(a = m - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s391:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s391:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s364:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = m DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    MATCH_MP_TAC(ARITH_RULE
     `m DIV 2 EXP 512 = x ==> x DIV 2 EXP 9 = m DIV 2 EXP 521`) THEN
    EXPAND_TAC "m" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    ARITH_TAC;
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= m MOD 2 EXP 521 + m DIV 2 EXP 521 + 1 <=>
    p_521 <= m DIV 2 EXP 521 + m MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if m DIV 2 EXP 521 + m MOD 2 EXP 521 < p_521
     then &(m DIV 2 EXP 521 + m MOD 2 EXP 521)
     else &(m DIV 2 EXP 521 + m MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `m < 2 EXP 576` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_JSCALARMULBASE_LOCAL_SUB_CORRECT = time prove
 (`!z x y m n pc returnaddress.
        nonoverlapping (word pc,0x8c) (z,8 * 9)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p521_jscalarmulbase_sub_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,9) s = m /\
                  bignum_from_memory (y,9) s = n)
             (\s. read PC s = returnaddress /\
                  (m < p_521 /\ n < p_521
                  ==> &(bignum_from_memory (z,9) s) = (&m - &n) rem &p_521))
          (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,9)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`;
    `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 9)) s0` THEN

  (*** Initial subtraction x - y, comparison result ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SUB_EXEC [3;4;7;8;11;12;15;16;19] (1--19) THEN

  SUBGOAL_THEN `carry_s19 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Further optional subtraction mod 2^521 ***)

  ARM_ACCSTEPS_TAC P521_JSCALARMULBASE_SUB_EXEC (20--28) (20--35) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  (*** Map things into the reals, doing case analysis over comparison ***)

  TRANS_TAC EQ_TRANS `if m < n then &m - &n + &p_521:int else &m - &n` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
   REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th];
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
   EXISTS_TAC `if m:num < n then --(&1):int else &0` THEN
   MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
   REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521] THEN INT_ARITH_TAC] THEN

  (*** Hence show that we get the right result in 521 bits ***)

  CONV_TAC SYM_CONV THEN
  CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`521`; `&0:real`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> m:num < n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_JSCALARMULBASE_LOCAL_MUL_SCAN_CORRECT = time prove
 (p521_jsmb_mul_scan_goal,
  MAP_EVERY X_GEN_TAC
   [`e:num`; `z:int64`; `x:int64`; `y:int64`; `a:num`; `b:num`;
    `row:int64`; `bf:int64`; `tt:num`;
    `pc:num`; `stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the a < p_521 /\ b < p_521 assumption for simplicity ***)

  ASM_CASES_TAC `a < p_521 /\ b < p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    P521_HMB_SCAN_SIM_TAC p521_jsmb_mul_scan (1--625)] THEN

  (*** Digitize, deduce the bound on the top words ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "x_" o lhand o concl) THEN
  SUBGOAL_THEN
   `a DIV 2 EXP 512 < 2 EXP 9 /\ b DIV 2 EXP 512 < 2 EXP 9`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`a < p_521`; `b < p_521`] THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    STRIP_TAC] THEN

  (*** 4x4 multiplication of the low portions and its rebasing ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [5; 6; 7; 8; 10; 12; 14; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25;
    26; 27; 33; 38; 40; 41; 47; 52; 54; 55; 56; 57; 58; 59; 65; 70;
    72; 73; 74; 80; 85; 87; 88; 89; 90; 91; 97; 102; 104; 105; 106;
    107; 113; 118; 120; 121; 122; 123]
   (1--133) THEN
  ABBREV_TAC
   `l = bignum_of_wordlist
         [sum_s120; sum_s121; sum_s122; sum_s123; word_shl mullo_s5 9;
          word_subword
           ((word_join:int64->int64->int128) sum_s52 mullo_s5) (55,64);
          word_subword
           ((word_join:int64->int64->int128) sum_s85 sum_s52) (55,64);
          word_subword
           ((word_join:int64->int64->int128) sum_s118 sum_s85) (55,64);
          word_ushr sum_s118 55]` THEN
  SUBGOAL_THEN
   `l < 2 EXP 521 /\
    (2 EXP 256 * l ==
     bignum_of_wordlist[x_0;x_1;x_2;x_3] *
     bignum_of_wordlist[y_0;y_1;y_2;y_3]) (mod p_521)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN CONJ_TAC THENL
     [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; VAL_WORD_USHR] THEN
      MATCH_MP_TAC(ARITH_RULE
       `x < 2 EXP (64 * 8) /\ y < 2 EXP 9
        ==> x + 2 EXP 512 * y < 2 EXP 521`) THEN
      SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 55 * 2 EXP 9 = 2 EXP 64`] THEN
      REWRITE_TAC[VAL_BOUND_64] THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist[x_0;x_1;x_2;x_3] *
      bignum_of_wordlist[y_0;y_1;y_2;y_3] =
      bignum_of_wordlist[mullo_s5;sum_s52;sum_s85;sum_s118;
                         sum_s120;sum_s121;sum_s122;sum_s123]`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ADK_48_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE; p_521; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
    REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** 4x4 multiplication of the high portions ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [138; 139; 140; 141; 143; 145; 147; 149; 150; 151; 152; 153;
    154; 155; 156; 157; 158; 159; 160; 166; 171; 173; 174; 180;
    185; 187; 188; 189; 190; 191; 192; 198; 203; 205; 206; 207;
    213; 218; 220; 221; 222; 223; 224; 230; 235; 237; 238; 239;
    240; 246; 251; 253; 254; 255; 256]
   (134--256) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [mullo_s138; sum_s185; sum_s218; sum_s251;
      sum_s253; sum_s254; sum_s255; sum_s256] =
    bignum_of_wordlist[x_4;x_5;x_6;x_7] *
    bignum_of_wordlist[y_4;y_5;y_6;y_7]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ADK_48_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Addition combining high and low parts into hl ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [258; 259; 262; 263; 266; 267; 270; 271; 274]
   (257--275) THEN
  ABBREV_TAC
   `hl = bignum_of_wordlist
          [sum_s258; sum_s259; sum_s262; sum_s263;
           sum_s266; sum_s267; sum_s270; sum_s271; sum_s274]` THEN
  SUBGOAL_THEN
   `hl < 2 EXP 522 /\
    (2 EXP 256 * hl ==
     2 EXP 256 * bignum_of_wordlist[x_4;x_5;x_6;x_7] *
                 bignum_of_wordlist[y_4;y_5;y_6;y_7] +
     bignum_of_wordlist[x_0;x_1;x_2;x_3] *
     bignum_of_wordlist[y_0;y_1;y_2;y_3]) (mod p_521)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!y:num. y < e /\ P y /\ (y < e ==> y = x)
              ==> x < e /\ P x`) THEN
    EXISTS_TAC
     `bignum_of_wordlist
       [mullo_s138; sum_s185; sum_s218; sum_s251; sum_s253; sum_s254;
        sum_s255; sum_s256] + l` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
       `x < 2 EXP (64 * 8) /\ y < 2 EXP 521
        ==> x + y < 2 EXP 522`) THEN
      CONJ_TAC THENL [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_REWRITE_TAC[LEFT_ADD_DISTRIB; CONG_ADD_LCANCEL_EQ];
      DISCH_THEN(fun th ->
        MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP (64 * 9)` THEN
        CONJ_TAC THENL [MP_TAC th THEN ARITH_TAC; ALL_TAC]) THEN
      MAP_EVERY EXPAND_TAC ["hl"; "l"] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
        REWRITE_TAC[LENGTH] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
     ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `l:num` o concl)))] THEN

  (*** The sign-magnitude difference computation ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [277; 278; 280; 281; 284; 285; 287; 288;
    291; 293; 295; 297; 299; 301; 303; 305]
   (276--306) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; WORD_XOR_MASKS]) THEN
  MAP_EVERY ABBREV_TAC
  [`sgn <=> ~(carry_s288 <=> carry_s281)`;
   `xd = bignum_of_wordlist[sum_s291; sum_s293; sum_s295; sum_s297]`;
   `yd = bignum_of_wordlist[sum_s299; sum_s301; sum_s303; sum_s305]`] THEN
  SUBGOAL_THEN
   `(&(bignum_of_wordlist[x_4;x_5;x_6;x_7]) -
     &(bignum_of_wordlist[x_0;x_1;x_2;x_3])) *
    (&(bignum_of_wordlist[y_0;y_1;y_2;y_3]) -
     &(bignum_of_wordlist[y_4;y_5;y_6;y_7])):real =
    --(&1) pow bitval sgn * &xd * &yd`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(--(&1) pow bitval carry_s281 * &xd) *
      (--(&1) pow bitval carry_s288 * &yd):real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "sgn" THEN REWRITE_TAC[BITVAL_NOT; BITVAL_IFF] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REWRITE_TAC[bitval] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(carry_s281 <=>
       bignum_of_wordlist[x_4;x_5;x_6;x_7] <
       bignum_of_wordlist[x_0;x_1;x_2;x_3]) /\
      (carry_s288 <=>
       bignum_of_wordlist[y_0;y_1;y_2;y_3] <
       bignum_of_wordlist[y_4;y_5;y_6;y_7])`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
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
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** One more 4x4 multiplication of the cross-terms ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [307; 308; 309; 310; 312; 314; 316; 318; 319; 320; 321; 322;
    323; 324; 325; 326; 327; 328; 329; 335; 340; 342; 343; 349;
    354; 356; 357; 358; 359; 360; 361; 367; 372; 374; 375; 376;
    382; 387; 389; 390; 391; 392; 393; 399; 404; 406; 407; 408;
    409; 415; 420; 422; 423; 424; 425]
   (307--425) THEN
  SUBGOAL_THEN
   `&xd * &yd:real =
    &(bignum_of_wordlist
      [mullo_s307; sum_s354; sum_s387; sum_s420; sum_s422; sum_s423; sum_s424;
       sum_s425])`
  SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xd"; "yd"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ADK_48_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word a = b`]] THEN
  MP_TAC(ASSUME `hl < 2 EXP 522`) THEN
  REWRITE_TAC[ARITH_RULE
   `n < 2 EXP 522 <=> n DIV 2 EXP 512 < 2 EXP 10`] THEN
  EXPAND_TAC "hl" THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
  DISCH_TAC THEN
  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [429; 431; 433; 435; 440; 442; 444; 446]
   (426--447) THEN
  ABBREV_TAC
   `hlm = bignum_of_wordlist
     [sum_s429; sum_s431; sum_s433; sum_s435;
      sum_s440; sum_s442; sum_s444; sum_s446;
      word_and (word_neg(word(bitval sgn))) (word 511)]` THEN
  SUBGOAL_THEN
   `(&hl +
     --(&1) pow bitval sgn *
     &(bignum_of_wordlist
       [mullo_s307; sum_s354; sum_s387; sum_s420; sum_s422; sum_s423;
        sum_s424; sum_s425]):int ==
     &2 pow 512 * &(val(sum_s274:int64) + bitval carry_s446) + &hlm)
    (mod &p_521)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hl"; "hlm"] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE; p_521; INT_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_pow_th;
                int_neg_th; int_of_num_th; bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[WORD_XOR_MASK] THEN
    BOOL_CASES_TAC `sgn:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    CONV_TAC WORD_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ABBREV_TAC `topcar:int64 = word_add sum_s274 (word(bitval carry_s446))` THEN
  SUBGOAL_THEN
   `val(sum_s274:int64) + bitval carry_s446 = val(topcar:int64) /\
    val(topcar:int64) <= 2 EXP 10`
  (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC(ARITH_RULE
     `c <= 1 /\ s < 2 EXP 10 /\
      (s + c < 2 EXP 64 ==> y = s + c)
      ==> s + c = y /\ y <= 2 EXP 10`) THEN
    ASM_REWRITE_TAC[BITVAL_BOUND] THEN EXPAND_TAC "topcar" THEN
    SIMP_TAC[VAL_WORD_ADD; DIMINDEX_64; VAL_WORD_BITVAL; MOD_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `hlm' = bignum_of_wordlist
     [sum_s440; sum_s442; sum_s444; sum_s446;
      word_or (word_shl sum_s429 9)
              (word_and (word_neg (word (bitval sgn))) (word 511));
      word_subword ((word_join:int64->int64->int128) sum_s431 sum_s429) (55,64);
      word_subword ((word_join:int64->int64->int128) sum_s433 sum_s431) (55,64);
      word_subword ((word_join:int64->int64->int128) sum_s435 sum_s433) (55,64);
      word_ushr sum_s435 55]` THEN
  SUBGOAL_THEN `(2 EXP 256 * hlm' == hlm) (mod p_521)` MP_TAC THENL
   [MAP_EVERY EXPAND_TAC ["hlm"; "hlm'"] THEN
    REWRITE_TAC[REAL_CONGRUENCE; p_521; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
     REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR; BIT_WORD_MASK;
      BIT_WORD_OR; BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    REAL_INTEGER_TAC;
    FIRST_X_ASSUM(MP_TAC o
     check(can (term_match [] `(x:int == y) (mod n)` o concl))) THEN
    REWRITE_TAC[num_congruent; IMP_IMP] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (INTEGER_RULE
     `(x:int == a + y) (mod n) /\ (y' == y) (mod n)
      ==> (x == a + y') (mod n)`))] THEN
  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [448; 449; 450; 451; 455; 457; 459; 461]
   (448--463) THEN
  ABBREV_TAC
   `newtop:int64 =
    word_add (word_add (word_ushr sum_s435 55) sum_s274)
             (word (bitval carry_s461))` THEN
  SUBGOAL_THEN
   `val(word_ushr (sum_s435:int64) 55) +
    val(sum_s274:int64) + bitval carry_s461 =
    val(newtop:int64) /\
    val(newtop:int64) <= 2 EXP 11`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `u < 2 EXP 9 /\ c <= 1 /\ s < 2 EXP 10 /\
      (u + s + c < 2 EXP 64 ==> y = u + s + c)
      ==> u + s + c = y /\ y <= 2 EXP 11`) THEN
    ASM_REWRITE_TAC[BITVAL_BOUND] THEN CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD_USHR] THEN
      MP_TAC(SPEC `sum_s435:int64` VAL_BOUND_64) THEN ARITH_TAC;
      EXPAND_TAC "newtop" THEN
      REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64; VAL_WORD_BITVAL] THEN
      CONV_TAC MOD_DOWN_CONV THEN SIMP_TAC[ADD_ASSOC; MOD_LT]];
    ALL_TAC] THEN
  ABBREV_TAC
   `topsum = bignum_of_wordlist
     [sum_s448; sum_s449; sum_s450; sum_s451;
      sum_s455; sum_s457; sum_s459; sum_s461; newtop]` THEN
  SUBGOAL_THEN
   `(2 EXP 512 * (2 EXP 256 * val(topcar:int64) + topsum) ==
     bignum_of_wordlist [x_0; x_1; x_2; x_3; x_4; x_5; x_6; x_7] *
     bignum_of_wordlist [y_0; y_1; y_2; y_3; y_4; y_5; y_6; y_7])
    (mod p_521)`
  MP_TAC THENL
   [REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(4,4)] THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_ARITH
     `(l + &2 pow 256 * h) * (l' + &2 pow 256 * h'):int =
      (&1 + &2 pow 256) * (&2 pow 256 * h * h' + l * l') +
      &2 pow 256 * (h - l) * (l' - h')`] THEN
    FIRST_X_ASSUM(MP_TAC o
     check(can (term_match [] `x:real = a pow n * y`) o concl)) THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
                GSYM int_sub_th; GSYM int_add_th; GSYM int_neg_th] THEN
    REWRITE_TAC[GSYM int_eq] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_congruent]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN MATCH_MP_TAC(INTEGER_RULE
     `(a:int == b * x' + c) (mod n)
      ==> (x' == x) (mod n)
          ==> (a == b * x + c) (mod n)`) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(hl + m:int == tc + e * hlm) (mod n)
      ==> (x == e * e * hl + e * tc + e * e * hlm) (mod n)
          ==> (x == (&1 + e) * e * hl + e * m) (mod n)`)) THEN
    REWRITE_TAC[INT_ARITH `(&2:int) pow 512 = &2 pow 256 * &2 pow 256`] THEN
    REWRITE_TAC[GSYM INT_MUL_ASSOC; GSYM INT_ADD_LDISTRIB] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `hl + hlm:int = s
      ==> (e * e * (tc + s) == e * e * (hl + tc + hlm)) (mod n)`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN EXPAND_TAC "topsum" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (funpow 3 RAND_CONV) [SYM th]) THEN
    MAP_EVERY EXPAND_TAC ["hl"; "hlm'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS
     [`(a:int == b) (mod n)`; `(a:num == b) (mod n)`; `x:real = y`;
      `a:num = b * c`; `word_add a b = c`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `hl:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `hlm':num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `sgn:bool` o concl))) THEN
    DISCH_TAC] THEN

  (*** The intricate augmentation of the product with top words ***)

  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan
   [484; 498; 510; 527; 551; 566; 579; 590; 595]
   (464--595) THEN
  SUBGOAL_THEN
   `(a * b) MOD p_521 =
    (2 EXP 512 *
     (2 EXP 512 * val(x_8:int64) * val(y_8:int64) +
      val x_8 * bignum_of_wordlist[y_0;y_1;y_2;y_3;y_4;y_5;y_6;y_7] +
      val y_8 * bignum_of_wordlist[x_0;x_1;x_2;x_3;x_4;x_5;x_6;x_7] +
      2 EXP 256 * val(topcar:int64) + topsum)) MOD p_521`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[ARITH_RULE
     `e * (e * h + x + y + z):num = e * (e * h + x + y) + e * z`] THEN
    ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
    FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [CONG]) THEN
    CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [CONG])] THEN
  SUBGOAL_THEN
   `2 EXP 512 * val(x_8:int64) * val(y_8:int64) +
    val x_8 * bignum_of_wordlist[y_0;y_1;y_2;y_3;y_4;y_5;y_6;y_7] +
    val y_8 * bignum_of_wordlist[x_0;x_1;x_2;x_3;x_4;x_5;x_6;x_7] +
    2 EXP 256 * val(topcar:int64) + topsum =
    bignum_of_wordlist
     [sum_s484; sum_s498; sum_s510; sum_s527;
      sum_s551; sum_s566; sum_s579; sum_s590; sum_s595]`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      MATCH_MP_TAC(ARITH_RULE
       `c2 <= 2 EXP 9 * 2 EXP 9 /\
        x <= 2 EXP 9 * 2 EXP 512 /\ y <= 2 EXP 9 * 2 EXP 512 /\
        c <= 2 EXP 256 * 2 EXP 64 /\
        s < 2 EXP 512 * 2 EXP 11 + 2 EXP 512
        ==> 2 EXP 512 * c2 + x + y + c + s < 2 EXP 576`) THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC LE_MULT2 THEN
          ASM_SIMP_TAC[LT_IMP_LE; LE_REFL; VAL_BOUND_64] THEN
          REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
          BOUNDER_TAC[]) THEN
      EXPAND_TAC "topsum" THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
      MATCH_MP_TAC(ARITH_RULE
       `c <= 2 EXP 11 /\ s < 2 EXP 512
        ==> s + 2 EXP 512 * c < 2 EXP 512 * 2 EXP 11 + 2 EXP 512`) THEN
      ASM_REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64; ADD_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    SUBST1_TAC(SYM(NUM_REDUCE_CONV `2 EXP 52 - 1`)) THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word(val(x:int64) * val(d:int64)))
               (word(val(y:int64) * val(e:int64))):int64 =
      word(val x * val d + val y * val e)`] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word x) (word_shl c 48):int64 =
      word(2 EXP 48 * val c + x)`] THEN
    MAP_EVERY ABBREV_TAC
     [`dx0:int64 = word_and x_0 (word (2 EXP 52 - 1))`;
      `dx1:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_1 x_0) (52,64))
                           (word (2 EXP 52 - 1))`;
      `dx2:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_2 x_1) (40,64))
                           (word (2 EXP 52 - 1))`;
      `dx3:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_3 x_2) (28,64))
                           (word (2 EXP 52 - 1))`;
      `dx4:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_4 x_3) (16,64))
                           (word (2 EXP 52 - 1))`;
      `dx5:int64 = word_and (word_ushr x_4 4) (word (2 EXP 52 - 1))`;
      `dx6:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_5 x_4) (56,64))
                           (word (2 EXP 52 - 1))`;
      `dx7:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_6 x_5) (44,64))
                           (word (2 EXP 52 - 1))`;
      `dx8:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) x_7 x_6) (32,64))
                           (word (2 EXP 52 - 1))`;
      `dx9:int64 = word_ushr x_7 20`;
      `dy0:int64 = word_and y_0 (word (2 EXP 52 - 1))`;
      `dy1:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_1 y_0) (52,64))
                           (word (2 EXP 52 - 1))`;
      `dy2:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_2 y_1) (40,64))
                           (word (2 EXP 52 - 1))`;
      `dy3:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_3 y_2) (28,64))
                           (word (2 EXP 52 - 1))`;
      `dy4:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_4 y_3) (16,64))
                           (word (2 EXP 52 - 1))`;
      `dy5:int64 = word_and (word_ushr y_4 4) (word (2 EXP 52 - 1))`;
      `dy6:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_5 y_4) (56,64))
                           (word (2 EXP 52 - 1))`;
      `dy7:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_6 y_5) (44,64))
                           (word (2 EXP 52 - 1))`;
      `dy8:int64 = word_and
        (word_subword ((word_join:int64->int64->int128) y_7 y_6) (32,64))
                           (word (2 EXP 52 - 1))`;
      `dy9:int64 = word_ushr y_7 20`;
      `e0:int64 = word(val(y_8:int64) * val(dx0:int64) +
                       val(x_8:int64) * val(dy0:int64))`;
      `e1:int64 =
       word_add (word(val(y_8:int64) * val(dx1:int64) +
                      val(x_8:int64) * val(dy1:int64)))
                (word_ushr e0 52)`;
      `e2:int64 =
       word_add (word(val(y_8:int64) * val(dx2:int64) +
                      val(x_8:int64) * val(dy2:int64)))
                (word_ushr e1 52)`;
      `e3:int64 =
       word_add (word(val(y_8:int64) * val(dx3:int64) +
                      val(x_8:int64) * val(dy3:int64)))
                (word_ushr e2 52)`;
      `e4:int64 =
       word_add (word(2 EXP 48 * val(topcar:int64) +
                      val(y_8:int64) * val(dx4:int64) +
                      val(x_8:int64) * val(dy4:int64)))
                (word_ushr e3 52)`;
      `e5:int64 =
       word_add (word(val(y_8:int64) * val(dx5:int64) +
                      val(x_8:int64) * val(dy5:int64)))
                (word_ushr e4 52)`;
      `e6:int64 =
       word_add (word(val(y_8:int64) * val(dx6:int64) +
                      val(x_8:int64) * val(dy6:int64)))
                (word_ushr e5 52)`;
      `e7:int64 =
       word_add (word(val(y_8:int64) * val(dx7:int64) +
                      val(x_8:int64) * val(dy7:int64)))
                (word_ushr e6 52)`;
      `e8:int64 =
       word_add (word(val(y_8:int64) * val(dx8:int64) +
                      val(x_8:int64) * val(dy8:int64)))
                (word_ushr e7 52)`;
      `e9:int64 =
       word_add (word(val(y_8:int64) * val(dx9:int64) +
                      val(x_8:int64) * val(dy9:int64)))
                (word_ushr e8 52)`;
      `f0:int64 = word_subword
       ((word_join:int64->int64->int128) e1 (word_shl e0 12)) (12,64)`;
      `f1:int64 = word_subword
       ((word_join:int64->int64->int128) e2 (word_shl e1 12)) (24,64)`;
      `f2:int64 = word_subword
       ((word_join:int64->int64->int128) e3 (word_shl e2 12)) (36,64)`;
      `f3:int64 = word_subword
       ((word_join:int64->int64->int128) e4 (word_shl e3 12)) (48,64)`;
      `f4:int64 = word_subword
        ((word_join:int64->int64->int128) e6
        (word_shl (word_subword ((word_join:int64->int64->int128) e5
              (word_shl e4 12)) (60,64)) 8)) (8,64)`;
      `f5:int64 = word_subword
       ((word_join:int64->int64->int128) e7 (word_shl e6 12)) (20,64)`;
      `f6:int64 = word_subword
        ((word_join:int64->int64->int128) e8 (word_shl e7 12)) (32,64)`;
      `f7:int64 = word_subword
        ((word_join:int64->int64->int128) e9 (word_shl e8 12)) (44,64)`;
      `f8:int64 = word_ushr e9 44`] THEN
    SUBGOAL_THEN
     `val(x_8:int64) * bignum_of_wordlist [y_0;y_1;y_2;y_3;y_4;y_5;y_6;y_7] +
      val(y_8:int64) * bignum_of_wordlist [x_0;x_1;x_2;x_3;x_4;x_5;x_6;x_7] +
      2 EXP 256 * val(topcar:int64) + topsum =
      bignum_of_wordlist[f0;f1;f2;f3;f4;f5;f6;f7;f8] + topsum`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `bignum_of_wordlist[x_0; x_1; x_2; x_3; x_4; x_5; x_6; x_7] =
        ITLIST (\(h:int64) t. val h + 2 EXP 52 * t)
               [dx0;dx1;dx2;dx3;dx4;dx5;dx6;dx7;dx8;dx9] 0 /\
        bignum_of_wordlist[y_0; y_1; y_2; y_3; y_4; y_5; y_6; y_7] =
        ITLIST (\(h:int64) t. val h + 2 EXP 52 * t)
               [dy0;dy1;dy2;dy3;dy4;dy5;dy6;dy7;dy8;dy9] 0 /\
        bignum_of_wordlist[f0; f1; f2; f3; f4; f5; f6; f7; f8] =
        2 EXP 520 * val(e9:int64) DIV 2 EXP 52 +
        ITLIST (\(h:int64) t. val h MOD 2 EXP 52 + 2 EXP 52 * t)
               [e0; e1; e2; e3; e4; e5; e6; e7; e8; e9] 0`
      (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[ITLIST; ADD_CLAUSES; MULT_CLAUSES; bignum_of_wordlist] THEN
        REWRITE_TAC[GSYM VAL_WORD_USHR; GSYM VAL_WORD_AND_MASK_WORD] THEN
        REPEAT CONJ_TAC THENL
         [MAP_EVERY EXPAND_TAC
           ["dx0";"dx1";"dx2";"dx3";"dx4";"dx5";"dx6";"dx7";"dx8";"dx9"];
          MAP_EVERY EXPAND_TAC
           ["dy0";"dy1";"dy2";"dy3";"dy4";"dy5";"dy6";"dy7";"dy8";"dy9"];
          MAP_EVERY EXPAND_TAC
           ["f0";"f1";"f2";"f3";"f4";"f5";"f6";"f7";"f8"]] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
        REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
        REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
        REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                    BIT_WORD_AND; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
        ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
        CONV_TAC NUM_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `val(y_8:int64) * val(dx0:int64) + val(x_8:int64) * val(dy0:int64) =
        val (e0:int64) /\
        val(y_8:int64) * val(dx1:int64) + val(x_8:int64) * val(dy1:int64) +
        val e0 DIV 2 EXP 52 = val(e1:int64) /\
        val(y_8:int64) * val(dx2:int64) + val(x_8:int64) * val(dy2:int64) +
        val e1 DIV 2 EXP 52 = val(e2:int64) /\
        val(y_8:int64) * val(dx3:int64) + val(x_8:int64) * val(dy3:int64) +
        val e2 DIV 2 EXP 52 = val(e3:int64) /\
        2 EXP 48 * val(topcar:int64) +
        val(y_8:int64) * val(dx4:int64) + val(x_8:int64) * val(dy4:int64) +
        val e3 DIV 2 EXP 52 = val(e4:int64) /\
        val(y_8:int64) * val(dx5:int64) + val(x_8:int64) * val(dy5:int64) +
        val e4 DIV 2 EXP 52 = val(e5:int64) /\
        val(y_8:int64) * val(dx6:int64) + val(x_8:int64) * val(dy6:int64) +
        val e5 DIV 2 EXP 52 = val(e6:int64) /\
        val(y_8:int64) * val(dx7:int64) + val(x_8:int64) * val(dy7:int64) +
        val e6 DIV 2 EXP 52 = val(e7:int64) /\
        val(y_8:int64) * val(dx8:int64) + val(x_8:int64) * val(dy8:int64) +
        val e7 DIV 2 EXP 52 = val(e8:int64) /\
        val(y_8:int64) * val(dx9:int64) + val(x_8:int64) * val(dy9:int64) +
        val e8 DIV 2 EXP 52 = val(e9:int64)`
      MP_TAC THENL [ALL_TAC; REWRITE_TAC[ITLIST] THEN ARITH_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_USHR; DIMINDEX_64] THEN
      CONV_TAC SYM_CONV THEN CONV_TAC MOD_DOWN_CONV THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC MOD_LT THEN
      (MATCH_MP_TAC(ARITH_RULE
        `c <= 2 EXP 10 /\ x < 2 EXP 63 ==> 2 EXP 48 * c + x < 2 EXP 64`) ORELSE
       MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 63 ==> x < 2 EXP 64`)) THEN
      ASM_REWRITE_TAC[] THEN
      (MATCH_MP_TAC(ARITH_RULE
        `n * d <= 2 EXP 9 * 2 EXP 52 /\
         m * e <= 2 EXP 9 * 2 EXP 52 /\
         f < 2 EXP 64
         ==> n * d + m * e + f DIV 2 EXP 52 < 2 EXP 63`) ORELSE
       MATCH_MP_TAC(ARITH_RULE
        `n * d <= 2 EXP 9 * 2 EXP 52 /\
         m * e <= 2 EXP 9 * 2 EXP 52
         ==> n * d + m * e < 2 EXP 63`)) THEN
      REWRITE_TAC[VAL_BOUND_64] THEN CONJ_TAC THEN
      MATCH_MP_TAC LE_MULT2 THEN
      CONJ_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC
       ["dx0";"dx1";"dx2";"dx3";"dx4";"dx5";"dx6";"dx7";"dx8";"dx9";
        "dy0";"dy1";"dy2";"dy3";"dy4";"dy5";"dy6";"dy7";"dy8";"dy9"] THEN
      REWRITE_TAC[VAL_WORD_AND_MASK_WORD] THEN TRY ARITH_TAC THEN
      REWRITE_TAC[VAL_WORD_USHR] THEN MATCH_MP_TAC
       (ARITH_RULE `n < 2 EXP 64 ==> n DIV 2 EXP 20 < 2 EXP 52`) THEN
      MATCH_ACCEPT_TAC VAL_BOUND_64;
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "topsum" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE' o rev o CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The final modular reduction ***)

  ABBREV_TAC
   `n = bignum_of_wordlist
         [sum_s484; sum_s498; sum_s510; sum_s527; sum_s551; sum_s566;
          sum_s579; sum_s590; sum_s595]` THEN

  SUBGOAL_THEN `n < 2 EXP 576` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM MOD_MULT_MOD2] THEN
  SUBGOAL_THEN `n MOD p_521 = (n DIV 2 EXP 521 + n MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `n = 2 EXP 521 * n DIV 2 EXP 521 + n MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n DIV 2 EXP 521 < 2 EXP 64 /\ n MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `n < 2 EXP 576` THEN ARITH_TAC;
    ALL_TAC] THEN
  P521_HMB_SCAN_STEPS_TAC p521_jsmb_mul_scan (596--598) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64;
      NUM_REDUCE_CONV `9 MOD 64`]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s595 9`;
    `d:int64 = word_or sum_s595 (word 18446744073709551104)`;
    `dd:int64 =
      word_and sum_s498 (word_and sum_s510 (word_and sum_s527
       (word_and sum_s551 (word_and sum_s566
         (word_and sum_s579 sum_s590)))))`] THEN
  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan (599--601) (599--601) THEN
  SUBGOAL_THEN
   `carry_s601 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s484:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  P521_HMB_SCAN_ACCSTEPS_TAC p521_jsmb_mul_scan (602--610) (602--610) THEN
  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s595:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s595:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s484; sum_s498; sum_s510; sum_s527;
      sum_s551; sum_s566; sum_s579; sum_s590] =
    n MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "n" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 521 <= n MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s601`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s601" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s498; sum_s510; sum_s527; sum_s551; sum_s566; sum_s579; sum_s590] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s484:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN SUBST1_TAC(SYM(ASSUME
     `word_and sum_s498 (word_and sum_s510 (word_and sum_s527
      (word_and sum_s551 (word_and sum_s566 (word_and sum_s579 sum_s590))))) =
      (dd:int64)`)) THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s595:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s595:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s484:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN
  SUBGOAL_THEN `val(h:int64) = n DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `word_ushr sum_s595 9 = (h:int64)`)) THEN
    REWRITE_TAC[VAL_WORD_USHR] THEN
    MATCH_MP_TAC(ARITH_RULE
     `m DIV 2 EXP 512 = x ==> x DIV 2 EXP 9 = m DIV 2 EXP 521`) THEN
    EXPAND_TAC "n" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP 521 <= n MOD 2 EXP 521 + n DIV 2 EXP 521 + 1 <=>
    p_521 <= n DIV 2 EXP 521 + n MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `(n DIV 2 EXP 521 + n MOD 2 EXP 521) MOD p_521 < p_521`
  MP_TAC THENL [REWRITE_TAC[MOD_LT_EQ; p_521] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(n DIV 2 EXP 521 + n MOD 2 EXP 521) MOD p_521 =
    bignum_of_wordlist
     [sum_s602; sum_s603; sum_s604; sum_s605; sum_s606;
      sum_s607; sum_s608; sum_s609; word_and sum_s610 (word(2 EXP 9 - 1))]`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`521`;
      `if n DIV 2 EXP 521 + n MOD 2 EXP 521 < p_521
       then &(n DIV 2 EXP 521 + n MOD 2 EXP 521)
       else &(n DIV 2 EXP 521 + n MOD 2 EXP 521) - &p_521`] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ALL_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `n < 2 EXP 576` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ONCE_REWRITE_TAC[COND_RAND] THEN
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
    ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC] THEN

  (*** The rotation to shift from the 512 position ***)

  P521_HMB_SCAN_STEPS_TAC p521_jsmb_mul_scan (611--625) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC MOD_DOWN_CONV THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[MOD_UNIQUE] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
   UNDISCH_TAC
   `bignum_of_wordlist
     [sum_s602; sum_s603; sum_s604; sum_s605; sum_s606;
      sum_s607; sum_s608; sum_s609; word_and sum_s610 (word(2 EXP 9 - 1))]
    < p_521` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_LT_P521; bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[DIMINDEX_64; BIT_WORD_AND; BIT_WORD] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN (LABEL_TAC "*" o CONV_RULE(RAND_CONV CONJ_CANON_CONV)) THEN
  REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
  REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
  REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_AND; BIT_WORD;
              BIT_WORD_USHR; BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(LAND_CONV(RAND_CONV(RAND_CONV CONJ_CANON_CONV))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_CONGRUENCE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Local variables and field operation instances, as in p521_jmixadd.ml.    *)
(* ------------------------------------------------------------------------- *)

let p521_jsmb_lvs =
 ["x_1",[`X27`;`0`];
  "y_1",[`X27`;`72`];
  "z_1",[`X27`;`144`];
  "x_2",[`X28`;`0`];
  "y_2",[`X28`;`72`];
  "x_3",[`X26`;`0`];
  "y_3",[`X26`;`72`];
  "z_3",[`X26`;`144`];
  "zp2",[`SP`;`0`];
  "ww",[`SP`;`0`];
  "resx",[`SP`;`0`];
  "yd",[`SP`;`72`];
  "y2a",[`SP`;`72`];
  "x2a",[`SP`;`144`];
  "zzx2",[`SP`;`144`];
  "zz",[`SP`;`216`];
  "t1",[`SP`;`216`];
  "t2",[`SP`;`288`];
  "zzx1",[`SP`;`288`];
  "resy",[`SP`;`288`];
  "xd",[`SP`;`360`];
  "resz",[`SP`;`360`]];;

(* The PROLOGUE_SUBROUTINE_SIM_TAC of p521_jmixadd.ml, for a local field
   operation at byte offset off of the mixed addition with the scan whose
   lemma corth is stated for its own code submc. *)

let P521_JSMB_PROLOGUE_TAC (off,submc) corth inargs outarg m inouts =
  let main_tac =
     ARM_SUBROUTINE_SIM_ABBREV_TAC
      (p521_jscalarmulbase_madd_mc,P521_JSCALARMULBASE_MADD_EXEC,
       off,submc,corth)
      inargs outarg
  and k = length inouts + 1 in
  W(fun (asl,w) ->
    let dvar = mk_var(hd inouts,`:num`) in
    let dvar' =
      variant (rev_itlist (union o frees o concl o snd) asl []) dvar in
    let pcs = tryfind
      (find_term (can (term_match [] `read PC s`)) o concl o snd) asl in
    let sname = name_of(rand pcs) in
    let n = int_of_string (String.sub sname 1 (String.length sname - 1)) in
    ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC ((n+1)--(n+m+k)) THEN
    main_tac (name_of dvar') (n+m+k+1));;

let p521_jsmb_pc_plus off =
  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);;

let LOCAL_SQR_SCAN_TAC =
  P521_JSMB_PROLOGUE_TAC (0xf20,p521_jscalarmulbase_sqr_mc)
   P521_JSCALARMULBASE_LOCAL_SQR_CORRECT
   [`read X0 s`; `read X1 s`;
    `read (memory :> bytes(read X1 s,8 * 9)) s`;
    p521_jsmb_pc_plus 0xf20; `read X30 s`]
   `read (memory :> bytes(read X0 s,8 * 9)) s'`;;

let LOCAL_SUB_SCAN_TAC =
  P521_JSMB_PROLOGUE_TAC (0x1594,p521_jscalarmulbase_sub_mc)
   P521_JSCALARMULBASE_LOCAL_SUB_CORRECT
   [`read X0 s`; `read X1 s`; `read X2 s`;
    `read (memory :> bytes(read X1 s,8 * 9)) s`;
    `read (memory :> bytes(read X2 s,8 * 9)) s`;
    p521_jsmb_pc_plus 0x1594; `read X30 s`]
   `read (memory :> bytes(read X0 s,8 * 9)) s'`;;

(* Multiplication number q (q = 0, ..., 7), which scans entries 8q, ...,
   8q + 7. The instance of the lemma for e = 8q has its positions reduced
   to numerals; for q = 0 its precondition is in the form left by the
   setup code (zero selection and counter). *)

let p521_jsmb_mul_inst q =
  let th = REWRITE_RULE[WORD_ADD_0]
    (CONV_RULE NUM_REDUCE_CONV
      (SPEC (mk_small_numeral (8 * q))
            P521_JSCALARMULBASE_LOCAL_MUL_SCAN_CORRECT)) in
  if q = 0 then
    REWRITE_RULE[P521_HMB_SCAN_SEL_0;
                 WORD_REDUCE_CONV `word_duplicate (word 0:int64):int128`] th
  else th;;

let LOCAL_MUL_SCAN_TAC q =
  P521_JSMB_PROLOGUE_TAC (0x2d8,p521_jscalarmulbase_mul_scan_mc)
   (p521_jsmb_mul_inst q)
   [`read X0 s`; `read X1 s`; `read X2 s`;
    `read (memory :> bytes(read X1 s,8 * 9)) s`;
    `read (memory :> bytes(read X2 s,8 * 9)) s`;
    `row:int64`; `bf:int64`; `tt:num`;
    p521_jsmb_pc_plus 0x2d8; `read SP s`; `read X30 s`]
   `read (memory :> bytes(read X0 s,8 * 9)) s'`;;

(* ------------------------------------------------------------------------- *)
(* The mixed addition with the scan, the body (after the register saves).    *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_MADD_SCAN_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,512))
            [(word pc,0x1620); (p1,216); (p2,144); (p3,216); (row,9216)] /\
        nonoverlapping (p3,216) (word pc,0x1620) /\
        nonoverlapping (p3,216) (row,9216) /\
        1 <= val bf /\ val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p521_jscalarmulbase_madd_mc /\
                  read PC s = word(pc + 0x1c) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2; bf] s /\
                  read X29 s = row /\
                  bignum_triple_from_memory (p1,9) s = t1 /\
                  bignum_pair_from_memory (p2,9) s = t2)
             (\s. read PC s = word (pc + 0x2b8) /\
                  (!P1 P2. represents_p521 P1 t1 /\
                           represents2_p521 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_p521(group_mul p521_group P1 P2)
                                (bignum_triple_from_memory(p3,9) s)) /\
                  read Q16 s = p521_hmb_sel_entry row (val bf) 0 s /\
                  read Q17 s = p521_hmb_sel_entry row (val bf) 1 s /\
                  read Q18 s = p521_hmb_sel_entry row (val bf) 2 s /\
                  read Q19 s = p521_hmb_sel_entry row (val bf) 3 s /\
                  read Q20 s = p521_hmb_sel_entry row (val bf) 4 s /\
                  read Q21 s = p521_hmb_sel_entry row (val bf) 5 s /\
                  read Q22 s = p521_hmb_sel_entry row (val bf) 6 s /\
                  read Q23 s = p521_hmb_sel_entry row (val bf) 7 s /\
                  read Q24 s = p521_hmb_sel_entry row (val bf) 8 s)
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28; X29; X30] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                      Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24;
                      Q25; Q26; Q27; Q28] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,216);
                      memory :> bytes(stackpointer,512)])`,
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
  ABBREV_TAC `tt = read (memory :> bytes(row,9216)) s0` THEN

  ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC (1--16) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_SCAN_JOIN_DUP; P521_HMB_DUP1_NUM]) THEN
  LOCAL_SQR_SCAN_TAC 0 ["zp2";"z_1"] THEN
  LOCAL_MUL_SCAN_TAC 0 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MUL_SCAN_TAC 1 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MUL_SCAN_TAC 2 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_SQR_SCAN_TAC 0 ["zz";"xd"] THEN
  LOCAL_SQR_SCAN_TAC 0 ["ww";"yd"] THEN
  LOCAL_MUL_SCAN_TAC 3 0 ["zzx1";"zz";"x_1"] THEN
  LOCAL_MUL_SCAN_TAC 4 0 ["zzx2";"zz";"x2a"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"ww";"zzx1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t1";"zzx2";"zzx1"] THEN
  LOCAL_MUL_SCAN_TAC 5 0 ["resz";"xd";"z_1"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resx";"resx";"zzx2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["t2";"zzx1";"resx"] THEN
  LOCAL_MUL_SCAN_TAC 6 0 ["t1";"t1";"y_1"] THEN
  LOCAL_MUL_SCAN_TAC 7 0 ["t2";"yd";"t2"] THEN
  LOCAL_SUB_SCAN_TAC 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 144),8 * 9)) s103` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 9)) s103` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 72),8 * 9)) s103` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (stackpointer,8 * 9)) s103` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 288),8 * 9)) s103` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 360),8 * 9)) s103` THEN

  ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC (104--185) THEN
  P521_HMB_SCAN_SEL_TO_ENTRY_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s185" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`1 <= val(b:int64)`; `val(b:int64) <= 64`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p521; represents2_p521; tripled; paired] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_521] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_521]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5;z1_6;z1_7;z1_8]`
    BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p521] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P521_GROUP; weierstrass_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&z1 rem &p_521 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p521]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p521_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp521;
                  INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_521] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* The mixed addition with the scan as a subroutine. (Named ..._LEMMA, not
   ..._SUBROUTINE_CORRECT, since it is not a specification of the function:
   tools/collect-specs.sh looks for the latter.) *)

let P521_JSCALARMULBASE_MADD_SCAN_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 608),608))
          [(word pc,0x1620); (p1,216); (p2,144); (p3,216); (row,9216)] /\
      nonoverlapping (p3,216) (word pc,0x1620) /\
      nonoverlapping (p3,216) (row,9216) /\
      1 <= val bf /\ val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p521_jscalarmulbase_madd_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [p3; p1; p2; bf] s /\
                read X29 s = row /\
                bignum_triple_from_memory (p1,9) s = t1 /\
                bignum_pair_from_memory (p2,9) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_p521 P1 t1 /\
                         represents2_p521 P2 t2 /\ ~(P1 = P2)
                         ==> represents_p521 (group_mul p521_group P1 P2)
                               (bignum_triple_from_memory(p3,9) s)) /\
                read Q16 s = p521_hmb_sel_entry row (val bf) 0 s /\
                read Q17 s = p521_hmb_sel_entry row (val bf) 1 s /\
                read Q18 s = p521_hmb_sel_entry row (val bf) 2 s /\
                read Q19 s = p521_hmb_sel_entry row (val bf) 3 s /\
                read Q20 s = p521_hmb_sel_entry row (val bf) 4 s /\
                read Q21 s = p521_hmb_sel_entry row (val bf) 5 s /\
                read Q22 s = p521_hmb_sel_entry row (val bf) 6 s /\
                read Q23 s = p521_hmb_sel_entry row (val bf) 7 s /\
                read Q24 s = p521_hmb_sel_entry row (val bf) 8 s)
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,216);
                       memory :> bytes(word_sub stackpointer (word 608),608)])`,
  REWRITE_TAC[p521_hmb_sel_entry] THEN
  P521_JSMB_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_MADD_EXEC
   (REWRITE_RULE[p521_hmb_sel_entry] P521_JSCALARMULBASE_MADD_SCAN_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 608);;

(* ------------------------------------------------------------------------- *)
(* The main-code lemmas of mainlemmas.ml instantiated for the code of        *)
(* p521_jscalarmulbase (load after mc.ml). Offsets are byte offsets in the  *)
(* code; "stackpointer" in each lemma is the value of SP at that point,     *)
(* i.e. the stack pointer of the main body.                                  *)
(* ------------------------------------------------------------------------- *)

(* 0x3c -> 0x128: k = n MOD n_521 in X1..X9 to u, X24 = even, X25 = fold. *)

let P521_JSCALARMULBASE_PREP_B =
  P521_HMB_PREP_B_PROVE P521_JSCALARMULBASE_EXEC 0x3c 0x128;;

(* 0x128 -> 0x1080: the 76 digit pairs at stackpointer + 592. *)

let P521_JSCALARMULBASE_DIGITS =
  P521_HMB_DIGITS_PROVE P521_JSCALARMULBASE_EXEC 0x128 592;;

(* The two scan loops (scanloop4 at 0x10cc, scanloop3 at 0x11d0). *)

let P521_JSCALARMULBASE_SCANLOOP4 =
  P521_HMB_SEL_PROVE P521_JSCALARMULBASE_EXEC 0x10cc;;

let P521_JSCALARMULBASE_SCANLOOP3 =
  P521_HMB_SEL_PROVE P521_JSCALARMULBASE_EXEC 0x11d0;;

(* The ten storeentry blocks: to acc (stackpointer + 0) at 0x1118, to tabent *)
(* (stackpointer + 224) at the others. P521_JSCALARMULBASE_STOREENTRY off   *)
(* is the one at byte offset off.                                            *)

let p521_jscalarmulbase_storeentry_thms =
  map (fun (off,pofs) ->
         off,P521_HMB_STOREENTRY_PROVE P521_JSCALARMULBASE_EXEC off pofs)
      [0x1118,0; 0x121c,224; 0x129c,224; 0x131c,224; 0x1398,224;
       0x1418,224; 0x14a4,224; 0x1524,224; 0x15a4,224; 0x1620,224];;

let P521_JSCALARMULBASE_STOREENTRY off =
  assoc off p521_jscalarmulbase_storeentry_thms;;

(* The precomputed table. *)

let P521_JSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p521_jscalarmulbase_table_data <=>
   read (memory :> bytes(tab,46224)) s =
   num_of_bytelist p521_jscalarmulbase_table_data`,
  P521_HMB_BYTES_LOADED_TAC p521_jscalarmulbase_table_data);;

let P521_JSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,46224)) s =
   num_of_bytelist p521_jscalarmulbase_table_data
   ==> (!m. m < 5
            ==> !idx. idx < 64
                ==> represents2_p521
                     (group_zpow p521_group G_521 (p521_hmb_entry m idx))
                     (bignum_from_memory
                       (word_add wpc (word(9216 * (4 - m) + 144 * idx)),9) s,
                      bignum_from_memory
                       (word_add wpc
                         (word(9216 * (4 - m) + 144 * idx + 72)),9) s) /\
                    ~(bignum_from_memory
                       (word_add wpc
                         (word(9216 * (4 - m) + 144 * idx + 72)),9) s =
                      0)) /\
       represents2_p521 (group_inv p521_group G_521)
        (bignum_from_memory (word_add wpc (word 46080),9) s,
         bignum_from_memory (word_add wpc (word 46152),9) s)`,
  P521_HMB_TABLE_TAC P521_JSCALARMULBASE_BYTES_LOADED_DATA
   p521_jscalarmulbase_table_data);;

(* ------------------------------------------------------------------------- *)
(* The three local subroutines of the main code.                             *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_madd_offset = 0x185c
and p521_hmb_jdouble_offset = 0x2e7c
and p521_hmb_mod_offset = 0x48a8;;

let p521_hmb_mc = SPECL [`pc:num`; `tables:num`] p521_jscalarmulbase_mc;;

let LOCAL_MOD_N521_TAC =
  let th = REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
             BIGNUM_MOD_N521_9_SUBROUTINE_CORRECT in
  ARM_SUBROUTINE_SIM_TAC
   (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_mod_offset,
    bignum_mod_n521_9_mc,th)
   [`read X0 s`; `read X1 s`;
    `read (memory :> bytes(read X1 s,8 * 9)) s`;
    p521_hmb_pc_plus p521_hmb_mod_offset; `read X30 s`];;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory; fst P521_JDOUBLE_EXEC]
        P521_JDOUBLE_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_jdouble_offset,
    p521_jdouble_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 9)) s,
    read(memory :> bytes(word_add (read X1 s) (word 72),8 * 9)) s,
    read(memory :> bytes(word_add (read X1 s) (word 144),8 * 9)) s`;
   p521_hmb_pc_plus p521_hmb_jdouble_offset;
   `read SP s`; `read X30 s`];;

(* The mixed addition with the scan; bf is the scan index, a term without s. *)

let LOCAL_MADD_SCAN_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[p521_hmb_sel_entry; bignum_triple_from_memory;
                    bignum_pair_from_memory]
       P521_JSCALARMULBASE_MADD_SCAN_SUBROUTINE_LEMMA) in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_madd_offset,
      p521_jscalarmulbase_madd_mc,th)
    [`read X0 s`; `read X1 s`;
     `read(memory :> bytes(read X1 s,8 * 9)) s,
      read(memory :> bytes(word_add (read X1 s) (word 72),8 * 9)) s,
      read(memory :> bytes(word_add (read X1 s) (word 144),8 * 9)) s`;
     `read X2 s`;
     `read(memory :> bytes(read X2 s,8 * 9)) s,
      read(memory :> bytes(word_add (read X2 s) (word 72),8 * 9)) s`;
     `read X29 s`; bf;
     p521_hmb_pc_plus p521_hmb_madd_offset;
     `read SP s`; `read X30 s`];;

let P521_HMB_NSTEPS_TAC k =
  W(fun g -> let n = p521_hmb_state_num g in
             ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC ((n+1)--(n+k)));;

let P521_HMB_BIGSTEP_TAC =
  W(fun g -> ARM_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC
               ("s" ^ string_of_int(p521_hmb_state_num g + 1)));;

(* A storeentry block of the main proof. At state sname the entry
   p521_hmb_idx u m i of block m (the table row at tables + 9216 * (4 - m))
   is in v16, ..., v24 and the storeentry lemma th stores it, negated if
   p521_hmb_neg u m i, to the frame, stepping to the next state. Its
   coordinates are abbreviated as xe and ye (primed if these are taken),
   with the represents2 fact from the table lemma. *)

let P521_HMB_STORE_TAC th sname u (m,i) =
  let sv = mk_var(sname,`:armstate`) in
  let next = "s" ^ string_of_int
    (int_of_string(String.sub sname 1 (String.length sname - 1)) + 1) in
  let idx = list_mk_comb(`p521_hmb_idx`,[u; m; i])
  and neg = list_mk_comb(`p521_hmb_neg`,[u; m; i]) in
  let rowofs = dest_small_numeral(rhs(concl(NUM_REDUCE_CONV
                 (mk_binary "*" (`9216`,mk_binary "-" (`4`,m)))))) in
  let rowptr =
    if rowofs = 0 then `word tables:int64` else
    mk_comb(`word_add (word tables):int64->int64`,
            mk_comb(`word:num->int64`,mk_small_numeral rowofs)) in
  let abbrev_tac (asl,w as gl) =
    let eth = snd(find (fun (_,th) ->
      p521_hmb_is_entry_fact th && is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "represents2_p521"
       with Failure _ -> false)) asl) in
    let x,y = dest_pair(rand(concl eth)) in
    let avoid = itlist (union o frees o concl o snd) asl (frees w) in
    let xv = variant avoid `xe:num` in
    let yv = variant (xv::avoid) `ye:num` in
    (ABBREV_TAC(mk_eq(xv,x)) THEN ABBREV_TAC(mk_eq(yv,y)) THEN
     MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
             (REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
               (SPECL [`pc:num`; `tables:num`;
                       `word_add stackpointer (word 752):int64`;
                       rowptr; idx; xv; yv; neg] th)))) gl in
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_JSCALARMULBASE_TABLE_LEMMA o
              check (fun th -> free_in sv (concl th) &&
                               free_in `p521_jscalarmulbase_table_data`
                                       (concl th))) THEN
  DISCH_THEN(MP_TAC o SPEC m o CONJUNCT1) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC idx) THEN
  ANTS_TAC THENL [REWRITE_TAC[P521_HMB_IDX_BOUND]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  REWRITE_TAC[ADD_CLAUSES; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  STRIP_TAC THEN abbrev_tac THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ALIGNED_WORD_TAC; NONOVERLAPPING_TAC;
      FIRST_X_ASSUM(MP_TAC o check p521_hmb_is_entry_fact) THEN
      SIMP_TAC[P521_HMB_REPRESENTS2_ALT]];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC next;;

(* ------------------------------------------------------------------------- *)
(* The invariant of the main loop over the rounds 13, ..., 0: iteration j    *)
(* starts with acc = d(14 - j) and the entry for block 4 of round 13 - j,    *)
(* from pair 5 * j + 5, in v16-v24 with its mask in x28.                     *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_main_inv =
 `\j s. (read SP s = word_add stackpointer (word 752) /\
         read X19 s = word tables /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(1344 + 16 * (5 * j + 6))) /\
         read X23 s = word(14 - j) /\
         read X24 s = word(bitval(p521_hmb_even n)) /\
         read X25 s = word(bitval(p521_hmb_fold n)) /\
         read X29 s = word tables /\
         read X28 s = p521_hmb_pmask (p521_hmb_u n) (5 * j + 5) /\
         read Q16 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 0 s /\
         read Q17 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 1 s /\
         read Q18 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 2 s /\
         read Q19 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 3 s /\
         read Q20 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 4 s /\
         read Q21 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 5 s /\
         read Q22 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 6 s /\
         read Q23 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 7 s /\
         read Q24 s = p521_hmb_sel_entry (word tables)
                       (val(p521_hmb_pbf (p521_hmb_u n) (5 * j + 5))) 8 s /\
         read (memory :> bytes(word_add stackpointer (word 1344),1216)) s =
         p521_hmb_digits (p521_hmb_u n) /\
         read (memory :> bytes(word tables,46224)) s =
         num_of_bytelist p521_jscalarmulbase_table_data /\
         represents_p521
          (group_zpow p521_group G_521
             (p521_hmb_acc (p521_hmb_u n) (14 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 752),8 * 9)) s,
           read (memory :> bytes(word_add stackpointer (word 824),8 * 9)) s,
           read (memory :> bytes(word_add stackpointer (word 896),8 * 9)) s)) /\
        (read ZF s <=> j = 14)`;;

(* ------------------------------------------------------------------------- *)
(* The pieces of the correctness proof of the main body.                     *)
(* ------------------------------------------------------------------------- *)

(* After a scan loop: v_(16+k) = p521_hmb_scan_sel tt bf 64 k becomes
   p521_hmb_sel_entry row (val bf) k s, from the assumption
   read (memory :> bytes(row,9216)) s = tt for this tt. *)

let P521_HMB_MAIN_SEL_TO_ENTRY_TAC : tactic =
  fun (asl,w) ->
    let s = rand w in
    let is_row tt th =
      let c = concl th in
      is_eq c && rhs c = tt &&
      (match lhs c with
         Comb(Comb(Const("read",_),
                   Comb(Comb(Const(":>",_),Const("memory",_)),
                        Comb(Const("bytes",_),pr))),s') ->
           s' = s && rand pr = `9216`
       | _ -> false) in
    let find_th tm = snd(find (fun (_,th) -> concl th = tm) asl) in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if is_eq c && is_comb(lhs c) && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Comb(Const("p521_hmb_scan_sel",_),tt),bf),e),k)
            when e = `64` ->
             let rowth = snd(find (fun (_,th) -> is_row tt th) asl) in
             let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
             let vbf = mk_comb(`val:int64->num`,bf) in
             let kth = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (k,`9`))) in
             TRANS th (MP (SPECL [row; tt; s; bf; k] P521_HMB_SCAN_SEL_64)
               (CONJ rowth (CONJ (find_th (mk_binary "<=" (`1`,vbf)))
                  (CONJ (find_th (mk_binary "<=" (vbf,`64`))) kth))))
        | _ -> th
      else th) (asl,w);;

(* A scan loop (lemma selth) over the row at row, bf the scan index (a
   variable with the range assumptions), ttv a fresh name for the row
   contents, at the current state. *)

let P521_HMB_SEL_TAC selth row bfv ttv =
  W(fun g ->
    let n = p521_hmb_state_num g in
    let sv = mk_var("s" ^ string_of_int n,`:armstate`) in
    let tt = mk_var(ttv,`:num`) in
    ABBREV_TAC (mk_eq(tt,
      subst [row,`row:int64`; sv,`s:armstate`]
        `read (memory :> bytes(row,9216)) s`)) THEN
    MP_TAC(SPECL [`pc:num`; `tables:num`; row; tt; bfv] selth) THEN
    ARM_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC
      ("s" ^ string_of_int(n + 1)) THEN
    P521_HMB_MAIN_SEL_TO_ENTRY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the main proof that depend on its frame and on the            *)
(* representation of the accumulator. The stack pointer of the main body is  *)
(* stackpointer + 752: acc (x, y, z) at 0, tabent (x, y) at 224, fixup       *)
(* (x, y, z) at 368 and the 76 digit pairs at 592, so at stackpointer + 752, *)
(* 976, 1120 and 1344.                                                       *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_ABBREV_ACC_TAC sname suffix =
  P521_HMB_ABBREV_STACK_TAC sname
   (map (fun (v,ofs) -> v ^ suffix,ofs)
        [("XA",752); ("YA",824); ("ZA",896)]);;

let P521_HMB_DIGITS_READ_SP = SPEC `1344` P521_HMB_DIGITS_READ_OFFSET;;

(* Before a call: discard the equations giving the accumulator words at     *)
(* the current state and abbreviate them (XA, YA and ZA with suffix).       *)

let P521_HMB_PRECALL_TAC suffix =
  W(fun g ->
    let sname = "s" ^ string_of_int (p521_hmb_state_num g) in
    let accs = map (fun d -> subst [mk_small_numeral d,`d:num`]
                 `read (memory :> bytes (word_add stackpointer (word d),8 * 9))`)
                [752; 824; 896] in
    DISCARD_ASSUMPTIONS_TAC (fun th ->
      let c = concl th in
      is_eq c && is_comb(lhs c) && mem (rator(lhs c)) accs) THEN
    P521_HMB_ABBREV_ACC_TAC sname suffix);;

(* After a call: tm (the represents fact of the new accumulator in read     *)
(* form) by tac, then discard the call result and the represents facts that *)
(* do not mention a state (those of the old accumulator and entry).         *)

let P521_HMB_POSTCALL_TAC tm tac =
  SUBGOAL_THEN tm ASSUME_TAC THENL [tac; ALL_TAC] THEN
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    p521_hmb_is_madd_result th ||
    (is_forall c &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "group_mul"))
         c) ||
    (not(p521_hmb_has_state c) &&
     (match strip_comb c with
        Const(f,_),_ -> f = "represents_p521" || f = "represents2_p521"
      | _ -> false)));;

(* The digit pair r = 0, ..., 4 of round 14 at the current state. *)

let P521_HMB_PAIR14_TAC r =
  W(fun g ->
    let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),`:armstate`) in
    MP_TAC(SPECL [`stackpointer:int64`; `p521_hmb_u n`; sv; mk_small_numeral r]
                 P521_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[el r P521_HMB_PAIR_ROUND14] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN STRIP_TAC);;

(* The represents fact of acc u i m in read form at the current state, from *)
(* the mixed-addition result (P1 = acc u i (m + 1), P2 = comb u m i).        *)

let p521_hmb_acc_read_tm i m sv =
   subst [i,`i:num`; m,`m:num`; sv,`s:armstate`]
   `represents_p521
     (group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u n) i m))
     (read (memory :> bytes(word_add stackpointer (word 752),8 * 9)) s,
      read (memory :> bytes(word_add stackpointer (word 824),8 * 9)) s,
      read (memory :> bytes(word_add stackpointer (word 896),8 * 9)) s)`;;

let P521_HMB_STEP_ACC_TAC i m arith =
  W(fun g ->
    let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),`:armstate`) in
    let m1 = mk_binary "+" (m,`1`) in
    let m1' = try rhs(concl(NUM_REDUCE_CONV m1)) with Failure _ -> m1 in
    P521_HMB_POSTCALL_TAC (p521_hmb_acc_read_tm i m sv)
     (P521_HMB_MADD_RESULT_TAC
       (list_mk_comb(`group_zpow p521_group G_521`,
          [list_mk_comb(`p521_hmb_acc`,[`p521_hmb_u n`; i; m1'])]))
       (list_mk_comb(`group_zpow p521_group G_521`,
          [list_mk_comb(`p521_hmb_comb`,[`p521_hmb_u n`; m; i])]))
       (SPECL [`p521_hmb_u n`; i; m] P521_HMB_NO_DOUBLING_STEP_GROUP)
       (SPECL [`p521_hmb_u n`; i; m] P521_HMB_ACC_STEP_GROUP) arith));;

(* ------------------------------------------------------------------------- *)
(* The main loop body, iteration j (round 13 - j).                           *)
(* ------------------------------------------------------------------------- *)

(* The digit pointer X22 in the current state as tm. *)

let P521_HMB_X22_TAC tm =
  W(fun (asl,w) ->
    let sv = rand w in
    let x22 = mk_comb(`read X22`,sv) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && lhs c = x22 then
        ASSUME_TAC(TRANS th (prove(mk_eq(rhs c,tm),P521_HMB_PTR_EQ_TAC)))
      else failwith "P521_HMB_X22_TAC"));;

let p521_hmb_x22_tm c =
  subst [mk_small_numeral c,`c:num`]
   `word_add stackpointer (word (1344 + 16 * (5 * j + c))):int64`;;

(* The digit pair 5 * j + 5 + r (r = 1, ..., 4) for block 4 - r of round     *)
(* 13 - j, with the scan index abbreviated as bfv.                           *)

let P521_HMB_LOOP_PAIR_TAC r bfv =
  let c = 5 + r and mm = mk_small_numeral (4 - r) in
  W(fun g ->
    let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),`:armstate`) in
    let jt = mk_binary "+" (`5 * j`,mk_small_numeral c) in
    let bf = mk_var(bfv,`:int64`) in
    (if r = 1 then ALL_TAC else P521_HMB_X22_TAC (p521_hmb_x22_tm c)) THEN
    MP_TAC(SPECL [`stackpointer:int64`; `p521_hmb_u n`; sv; jt]
                 P521_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`p521_hmb_u n`; `j:num`] (el r P521_HMB_PAIR_LOOPS)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ABBREV_TAC (mk_eq(bf,
      subst [mm,`m:num`] `word(p521_hmb_idx (p521_hmb_u n) m (13 - j) + 1):int64`)) THEN
    MP_TAC(SPECL [`p521_hmb_u n`; mm; `13 - j`] P521_HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* After the doubling: the represents fact of the doubled accumulator. *)

let P521_HMB_POSTDOUBLE_TAC =
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u n) (14 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     p521_hmb_has_state (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCARD_ASSUMPTIONS_TAC (fun th ->
    let c = concl th in
    not(p521_hmb_has_state c) &&
    (match strip_comb c with
       Const(f,_),_ -> f = "represents_p521"
     | _ -> false));;

(* After the first addition of the loop body: acc u (13 - j) 4. *)

let P521_HMB_DOUBLE_ACC_TAC =
  W(fun g ->
    let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),`:armstate`) in
    P521_HMB_POSTCALL_TAC (p521_hmb_acc_read_tm `13 - j` `4` sv)
     (MP_TAC(SPECL [`p521_hmb_u n`; `13 - j`] P521_HMB_ACC_DOUBLE_GROUP) THEN
      MP_TAC(SPECL [`p521_hmb_u n`; `13 - j`]
                   P521_HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
      REWRITE_TAC[GSYM P521_HMB_ZPOW_DOUBLE] THEN
      SUBGOAL_THEN `13 - j < 14 /\ 13 - j + 1 = 14 - j`
       (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check p521_hmb_is_madd_result) THEN
      ASM_REWRITE_TAC[]));;

(* The output, plain or with y negated; for the latter, yv is the value of
   y and pre_0, ..., pre_8 are its words. *)

let P521_HMB_POST_PLAIN_TAC =
  REWRITE_TAC[WORD_XOR_0] THEN ASM_REWRITE_TAC[];;

let P521_HMB_POST_NEG_TAC yv pre =
  let ys = map (fun i -> mk_var(pre ^ "_" ^ string_of_int i,`:int64`)) (0--8) in
  let bn = mk_comb(`bignum_of_wordlist`,mk_list(ys,`:int64`)) in
  let lt = mk_binary "<" (yv,`p_521`) in
  SUBGOAL_THEN lt ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && free_in yv (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "represents_p521"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[represents_p521] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_HMB_POST_NEG o
    REWRITE_RULE[GSYM(ASSUME (mk_eq(bn,yv)))] o
    check (fun th -> concl th = lt)) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] P521_HMB_REPRESENTS_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521];;

(* ------------------------------------------------------------------------- *)
(* The main correctness goal.                                                *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_correct_goal =
 `!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x1080)) /\
        ALL (nonoverlapping (stackpointer,2560))
            [(word pc,0x49c0); (word tables,46224); (res,216); (scalar,72)] /\
        nonoverlapping (res,216) (word pc,0x49c0)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmulbase_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p521_jscalarmulbase_table_data /\
                  read SP s = word_add stackpointer (word 752) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,9) s = n)
             (\s. read PC s = word (pc + 0x183c) /\
                  represents_p521 (group_pow p521_group G_521 n)
                       (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,216);
                      memory :> bytes(stackpointer,2560)])`;;

let P521_HMB_MAIN_START_TAC =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P521_JSCALARMULBASE_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` P521_HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `14` `pc + 0x1418` `pc + 0x16a0` p521_hmb_main_inv THEN
  REPEAT CONJ_TAC;;

(* The storeentry lemma at byte offset off with the selection unfolded and
   the chunk offsets reduced, the form the mixed addition leaves. *)

let P521_HMB_STOREENTRY_UNFOLDED off =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[p521_hmb_sel_entry] (P521_JSCALARMULBASE_STOREENTRY off));;

(* A mixed addition with the scan at the current state: the steps up to and
   including the bl (k of them, the digit pair ldp after kpre of them, with
   the pair facts from pairtac), with the scan index bf. *)

let P521_HMB_MADD_CALL_TAC kpre pairtac k bf =
  P521_HMB_NSTEPS_TAC kpre THEN pairtac THEN
  P521_HMB_NSTEPS_TAC (k - kpre) THEN
  P521_HMB_CALL_TAC (LOCAL_MADD_SCAN_TAC bf);;

(* Round 14 madds: block m = 3, 2, 1 entry and the scan of block m - 1 for
   pair 4 - (m - 1), with the scan index abbreviated as bfv. *)

let P521_HMB_ROUND14_MADD_TAC m bfv kpre k =
  let mm = mk_small_numeral (m - 1) in
  let bf = mk_var(bfv,`:int64`) in
  P521_HMB_MADD_CALL_TAC kpre
   (P521_HMB_PAIR14_TAC (5 - m) THEN
    ABBREV_TAC (mk_eq(bf,
      subst [mm,`m:num`] `word(p521_hmb_idx (p521_hmb_u n) m 14 + 1):int64`)) THEN
    MP_TAC(SPECL [`p521_hmb_u n`; mm; `14`] P521_HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   k bf THEN
  P521_HMB_STEP_ACC_TAC `14` (mk_small_numeral m) [];;

let P521_HMB_STORE_AFTER_MADD_TAC off u (m,i) =
  W(fun g ->
    let sname = "s" ^ string_of_int (p521_hmb_state_num g) in
    P521_HMB_STORE_TAC (P521_HMB_STOREENTRY_UNFOLDED off) sname u (m,i) THEN
    P521_HMB_COMB_FACT_TAC THEN P521_HMB_CLEAN_TAC);;

(* ------------------------------------------------------------------------- *)
(* The initialization: the reduction mod n_521, the scalar preparation and   *)
(* the digits, then round 14 up to the main loop.                            *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_MAIN_INIT_TAC =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (1--3) THEN
  LOCAL_MOD_N521_TAC 4 THEN
  BIGNUM_LDIGITIZE_TAC "k_"
   `read (memory :> bytes (word_add stackpointer (word 752),8 * 9)) s4` THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (5--9) THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
   (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`]
          P521_JSCALARMULBASE_PREP_B)) THEN
  ARM_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC "s10" THEN
  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X1 s10`); ("h1",`read X2 s10`); ("h2",`read X3 s10`);
    ("h3",`read X4 s10`); ("h4",`read X5 s10`); ("h5",`read X6 s10`);
    ("h6",`read X7 s10`); ("h7",`read X8 s10`); ("h8",`read X9 s10`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 752):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`; `h4:int64`;
            `h5:int64`; `h6:int64`; `h7:int64`; `h8:int64`]
           P521_JSCALARMULBASE_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P521_JSCALARMULBASE_EXEC "s11" THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] =
            p521_hmb_u n`]) THEN
  DISCARD_MATCHING_ASSUMPTIONS
   [`read (memory :> bytes64 a) s = x`;
    `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] = x`;
    `bignum_of_wordlist [h0; h1; h2; h3; h4; h5; h6; h7; h8] = x`;
    `read X1 s = h0`; `read X2 s = h1`; `read X3 s = h2`;
    `read X4 s = h3`; `read X5 s = h4`; `read X6 s = h5`;
    `read X7 s = h6`; `read X8 s = h7`; `read X9 s = h8`] THEN

  (*** The first lookup: block 4 of round 14 into the accumulator ***)

  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (12--13) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (14--16) THEN
  P521_HMB_PAIR14_TAC 0 THEN
  ABBREV_TAC `bf0:int64 = word(p521_hmb_idx (p521_hmb_u n) 4 14 + 1)` THEN
  MP_TAC(SPECL [`p521_hmb_u n`; `4`; `14`] P521_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (17--30) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_SCAN_JOIN_DUP; P521_HMB_DUP1_NUM]) THEN
  P521_HMB_SEL_TAC P521_JSCALARMULBASE_SCANLOOP4 `word tables:int64`
    `bf0:int64` "tt0" THEN
  P521_HMB_STATE_ASM_REWRITE_TAC "s31"
   [ASSUME `val(bf0:int64) = p521_hmb_idx (p521_hmb_u n) 4 14 + 1`] THEN
  P521_HMB_STORE_TAC (P521_JSCALARMULBASE_STOREENTRY 0x1118) "s31"
   `p521_hmb_u n` (`4`,`14`) THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (33--38) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 896),8 * 9)) s38 = 1`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (p521_hmb_acc_read_tm `14` `4` `s38:armstate`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[P521_HMB_ACC_FIRST_GROUP] THEN
    MATCH_MP_TAC P521_HMB_REPRESENTS_AFFINE THEN
    MATCH_MP_TAC P521_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  P521_HMB_CLEAN_TAC THEN

  (*** The second lookup: block 3 of round 14 into tabent ***)

  P521_HMB_PAIR14_TAC 1 THEN
  ABBREV_TAC `bf1:int64 = word(p521_hmb_idx (p521_hmb_u n) 3 14 + 1)` THEN
  MP_TAC(SPECL [`p521_hmb_u n`; `3`; `14`] P521_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (39--53) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_SCAN_JOIN_DUP; P521_HMB_DUP1_NUM]) THEN
  P521_HMB_SEL_TAC P521_JSCALARMULBASE_SCANLOOP3
    `word_add (word tables) (word 9216):int64` `bf1:int64` "tt1" THEN
  P521_HMB_STATE_ASM_REWRITE_TAC "s54"
   [ASSUME `val(bf1:int64) = p521_hmb_idx (p521_hmb_u n) 3 14 + 1`] THEN
  P521_HMB_STORE_TAC (P521_JSCALARMULBASE_STOREENTRY 0x121c) "s54"
   `p521_hmb_u n` (`3`,`14`) THEN
  P521_HMB_COMB_FACT_TAC THEN P521_HMB_CLEAN_TAC THEN

  (*** Three additions with the scans of blocks 2, 1, 0 ***)

  P521_HMB_PRECALL_TAC "1" THEN
  P521_HMB_ROUND14_MADD_TAC 3 "bf2" 2 7 THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x129c `p521_hmb_u n` (`2`,`14`) THEN
  P521_HMB_PRECALL_TAC "2" THEN
  P521_HMB_ROUND14_MADD_TAC 2 "bf3" 2 7 THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x131c `p521_hmb_u n` (`1`,`14`) THEN
  P521_HMB_PRECALL_TAC "3" THEN
  P521_HMB_ROUND14_MADD_TAC 1 "bf4" 1 6 THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x1398 `p521_hmb_u n` (`0`,`14`) THEN

  (*** The addition of block 0 with the scan for block 4 of round 13 ***)

  P521_HMB_PRECALL_TAC "4" THEN
  P521_HMB_MADD_CALL_TAC 1
   (W(fun g ->
      let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),
                      `:armstate`) in
      MP_TAC(SPECL [`stackpointer:int64`; `p521_hmb_u n`; sv; `5`]
                   P521_HMB_DIGITS_READ_SP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN STRIP_TAC THEN
      MP_TAC(SPECL [`p521_hmb_u n`; `5`] P521_HMB_PBF_RANGE) THEN
      STRIP_TAC))
   6 `p521_hmb_pbf (p521_hmb_u n) 5` THEN
  P521_HMB_STEP_ACC_TAC `14` `0` [] THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (89--89) THEN

  (*** The invariant for j = 0 ***)

  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[ARITH_RULE `5 * 0 + 5 = 5 /\ 14 - 0 = 14 /\
                          1344 + 16 * (5 * 0 + 6) = 1440`] THEN
  REWRITE_TAC[p521_hmb_sel_entry] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

let P521_HMB_MAIN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p521_hmb_u n`; `j:num`] (el 0 P521_HMB_PAIR_LOOPS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[P521_HMB_VAL_BF] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Store block 4 of round 13 - j, double ***)

  P521_HMB_STORE_TAC (P521_JSCALARMULBASE_STOREENTRY 0x1418) "s0"
   `p521_hmb_u n` (`4`,`13 - j`) THEN
  P521_HMB_COMB_FACT_TAC THEN P521_HMB_CLEAN_TAC THEN
  P521_HMB_PRECALL_TAC "" THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  P521_HMB_POSTDOUBLE_TAC THEN
  P521_HMB_PRECALL_TAC "D" THEN

  (*** Add block 4, scan block 3 ***)

  P521_HMB_MADD_CALL_TAC 2 (P521_HMB_LOOP_PAIR_TAC 1 "bf1") 7 `bf1:int64` THEN
  P521_HMB_DOUBLE_ACC_TAC THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x14a4 `p521_hmb_u n` (`3`,`13 - j`) THEN

  (*** Add blocks 3, 2, 1, scanning blocks 2, 1, 0 ***)

  P521_HMB_PRECALL_TAC "3" THEN
  P521_HMB_MADD_CALL_TAC 2 (P521_HMB_LOOP_PAIR_TAC 2 "bf2") 7 `bf2:int64` THEN
  P521_HMB_STEP_ACC_TAC `13 - j` `3` [ARITH_RULE `13 - j < 15`] THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x1524 `p521_hmb_u n` (`2`,`13 - j`) THEN
  P521_HMB_PRECALL_TAC "2" THEN
  P521_HMB_MADD_CALL_TAC 2 (P521_HMB_LOOP_PAIR_TAC 3 "bf3") 7 `bf3:int64` THEN
  P521_HMB_STEP_ACC_TAC `13 - j` `2` [ARITH_RULE `13 - j < 15`] THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x15a4 `p521_hmb_u n` (`1`,`13 - j`) THEN
  P521_HMB_PRECALL_TAC "1" THEN
  P521_HMB_MADD_CALL_TAC 1 (P521_HMB_LOOP_PAIR_TAC 4 "bf4") 6 `bf4:int64` THEN
  P521_HMB_STEP_ACC_TAC `13 - j` `1` [ARITH_RULE `13 - j < 15`] THEN
  P521_HMB_STORE_AFTER_MADD_TAC 0x1620 `p521_hmb_u n` (`0`,`13 - j`) THEN

  (*** Add block 0, scan block 4 of the next round ***)

  P521_HMB_PRECALL_TAC "0" THEN
  P521_HMB_MADD_CALL_TAC 1
   (P521_HMB_X22_TAC (p521_hmb_x22_tm 10) THEN
    W(fun g ->
      let sv = mk_var("s" ^ string_of_int (p521_hmb_state_num g),
                      `:armstate`) in
      MP_TAC(SPECL [`stackpointer:int64`; `p521_hmb_u n`; sv; `5 * j + 10`]
                   P521_HMB_DIGITS_READ_SP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`p521_hmb_u n`; `5 * j + 10`] P521_HMB_PBF_RANGE) THEN
      STRIP_TAC))
   6 `p521_hmb_pbf (p521_hmb_u n) (5 * j + 10)` THEN
  P521_HMB_STEP_ACC_TAC `13 - j` `0` [ARITH_RULE `13 - j < 15`] THEN
  P521_HMB_X22_TAC
   `word_add stackpointer (word (1344 + 16 * (5 * (j + 1) + 6))):int64` THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (48--48) THEN

  (*** The invariant for j + 1 ***)

  ENSURES_FINAL_STATE_TAC THEN
  SUBGOAL_THEN `word_sub (word (14 - j)) (word 1):int64 = word(13 - j)`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `14 - j = (13 - j) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `5 * (j + 1) + 5 = 5 * j + 10`;
              MP (ARITH_RULE `j < 14 ==> 14 - (j + 1) = 13 - j`)
                 (ASSUME `j < 14`)] THEN
  REWRITE_TAC[p521_hmb_sel_entry] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `13 - j < 2 EXP 64`] THEN
  ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The back edge of the main loop.                                           *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_MAIN_BACK_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[p521_hmb_sel_entry] THEN
  SUBGOAL_THEN `~(j = 14)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The postlude up to the final state, in each of the four cases of the
   parity and the fold. *)

let P521_HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN P521_HMB_PRECALL_TAC "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_JSCALARMULBASE_TABLE_LEMMA o
              check (fun th -> free_in `s0:armstate` (concl th) &&
                               free_in `p521_jscalarmulbase_table_data`
                                       (concl th))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; GSYM P521_HMB_ZPOW_MINUS1] THEN
  DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 46080),8 * 9)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 46152),8 * 9)) s0` THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (1--7) THEN
  SUBGOAL_THEN `1 <= val(word 1:int64) /\ val(word 1:int64) <= 64`
   STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD_1] THEN ARITH_TAC; ALL_TAC] THEN
  LOCAL_MADD_SCAN_TAC `word 1:int64` 8 THEN
  SUBGOAL_THEN
   `represents_p521
     (group_mul p521_group
       (group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u n) 0 0))
       (group_zpow p521_group G_521 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 1120),8 * 9)) s8,
      read (memory :> bytes(word_add stackpointer (word 1192),8 * 9)) s8,
      read (memory :> bytes(word_add stackpointer (word 1264),8 * 9)) s8)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check p521_hmb_is_madd_result) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P521_HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  P521_HMB_ABBREV_STACK_TAC "s8" [("XB",1120); ("YB",1192); ("ZB",1264)] THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 752),8 * 9)) s8` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 824),8 * 9)) s8` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 896),8 * 9)) s8` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 1120),8 * 9)) s8` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 1192),8 * 9)) s8` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 1264),8 * 9)) s8` THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (9--104) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let P521_HMB_MAIN_POST_TAC =
  REWRITE_TAC[ARITH_RULE `14 - 14 = 0`; P521_HMB_TRIPLE_BYTES] THEN
  REWRITE_TAC[GSYM(SPEC `n:num` P521_HMB_FINAL_GROUP)] THEN
  ASM_CASES_TAC `p521_hmb_even n` THEN ASM_CASES_TAC `p521_hmb_fold n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  P521_HMB_POST_COMMON_TAC THENL
   [P521_HMB_POST_NEG_TAC `YB:num` "yb"; P521_HMB_POST_PLAIN_TAC;
    P521_HMB_POST_NEG_TAC `YA:num` "ya"; P521_HMB_POST_PLAIN_TAC];;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main body.                                             *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_CORRECT = time prove
 (p521_hmb_correct_goal,
  P521_HMB_MAIN_START_TAC THENL
   [ARITH_TAC; P521_HMB_MAIN_INIT_TAC; P521_HMB_MAIN_BODY_TAC;
    P521_HMB_MAIN_BACK_TAC; P521_HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x1080)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 2656),2656))
            [(word pc,0x49c0); (word tables,46224); (res,216); (scalar,72)] /\
        nonoverlapping (res,216) (word pc,0x49c0)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmulbase_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p521_jscalarmulbase_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,9) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p521 (group_pow p521_group G_521 n)
                       (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,216);
                      memory :> bytes(word_sub stackpointer (word 2656),2656)])`,
  REWRITE_TAC[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P521_JSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P521_JSCALARMULBASE_EXEC]
      P521_JSCALARMULBASE_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 2656);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. First the mixed addition with the scan   *)
(* and its local field operations (whose memory accesses depend only on the  *)
(* pointers, the scan reading whole rows), then the main function.           *)
(* (..._SAFE_SUBROUTINE_LEMMA, not ..._SUBROUTINE_SAFE, for the internal     *)
(* subroutine, as tools/collect-specs.sh looks for the latter.)              *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the mixed addition with the scan and   *)
(* of its three local field operations. The scan reads [x29, #144e+16k] for  *)
(* fixed e and k and the multiplication advances x29 by 1152, so all the     *)
(* addresses depend only on the pointers.                                    *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULBASE_LOCAL_SQR_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,0x674) (z,8 * 9)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jscalarmulbase_sqr_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc returnaddress /\
                         memaccess_inbounds e2 [x,72; z,72] [z,72]))
               (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                           X12; X13; X14; X15; X16; X17; X19; X20; X21;
                           X22; X23; X24] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JSCALARMULBASE_SQR_EXEC));;

let P521_JSCALARMULBASE_LOCAL_SUB_SAFE = time prove
 (`exists f_events.
       forall e z x y pc returnaddress.
           nonoverlapping (word pc,0x8c) (z,8 * 9)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jscalarmulbase_sub_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc returnaddress /\
                         memaccess_inbounds e2 [x,72; y,72; z,72] [z,72]))
               (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                           X13] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JSCALARMULBASE_SUB_EXEC));;

(* The multiplication with the scan: also the new value of x29, which the
   caller needs for the next multiplication. *)

let P521_JSCALARMULBASE_LOCAL_MUL_SCAN_SAFE = time prove
 (`exists f_events.
       forall e z x y rowp pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,0xc48) (z,8 * 9) /\
           nonoverlapping (word_add stackpointer (word 432),8 * 9)
                          (word pc,0xc48)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jscalarmulbase_mul_scan_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read X29 s = rowp /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    read X29 s = word_add rowp (word 1152) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z rowp pc stackpointer
                                       returnaddress /\
                         memaccess_inbounds e2
                          [x,72; y,72; z,72; rowp,1152;
                           word_add stackpointer (word 432),72]
                          [z,72; word_add stackpointer (word 432),72]))
               (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17; X19;
                           X20; X21; X22; X23; X24; X25; X29] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7;
                           Q16; Q17; Q18; Q19; Q20; Q21; Q22; Q23; Q24;
                           Q25; Q26] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9);
                       memory :> bignum(word_add stackpointer (word 432),9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JSCALARMULBASE_MUL_SCAN_EXEC));;

(* One local call of the mixed addition in the safety proof: k instructions
   (argument setup and the bl), then the subroutine. *)

let P521_JSMB_SAFE_CALL_TAC (off,submc) asmname args k =
  W(fun (asl,w) ->
    let sname = name_of(rand w) in
    let n = int_of_string (String.sub sname 1 (String.length sname - 1)) in
    ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC ((n+1)--(n+k)) THEN
    REMOVE_THEN asmname (fun th ->
      ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (p521_jscalarmulbase_madd_mc,P521_JSCALARMULBASE_MADD_EXEC,
         off,submc,th)
        (`e:(uarch_event)list` :: args) (n+k+1) THENL
       [EXISTS_E2_TAC(ref
         [`p1:int64`; `p2:int64`; `p3:int64`; `row:int64`; `pc:num`;
          `stackpointer:int64`]);
        LABEL_TAC asmname th]));;

let LOCAL_SQR_SCAN_SAFE_TAC =
  P521_JSMB_SAFE_CALL_TAC (0xf20,p521_jscalarmulbase_sqr_mc) "H_SQR_SAFE"
   [`read X0 s`; `read X1 s`; p521_jsmb_pc_plus 0xf20; `read X30 s`] 3;;

let LOCAL_SUB_SCAN_SAFE_TAC =
  P521_JSMB_SAFE_CALL_TAC (0x1594,p521_jscalarmulbase_sub_mc) "H_SUB_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; p521_jsmb_pc_plus 0x1594;
    `read X30 s`] 4;;

let LOCAL_MUL_SCAN_SAFE_TAC =
  P521_JSMB_SAFE_CALL_TAC (0x2d8,p521_jscalarmulbase_mul_scan_mc)
   "H_MUL_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; `read X29 s`;
    p521_jsmb_pc_plus 0x2d8; `read SP s`; `read X30 s`] 4;;

let P521_JSCALARMULBASE_MADD_SCAN_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,512))
               [(word pc,0x1620); (p1,216); (p2,144); (p3,216); (row,9216)] /\
           nonoverlapping (p3,216) (word pc,0x1620) /\
           nonoverlapping (p3,216) (row,9216)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jscalarmulbase_madd_mc /\
                    read PC s = word (pc + 0x1c) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X29 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x2b8) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,216; p2,144; p3,216; row,9216; stackpointer,512]
                          [p3,216; stackpointer,512]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20;
                           X21; X22; X23; X24; X25; X26; X27; X28; X29;
                           X30] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,216);
                           memory :> bytes(stackpointer,512)])`,
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JSCALARMULBASE_LOCAL_SQR_SAFE
    "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JSCALARMULBASE_LOCAL_SUB_SAFE
    "H_SUB_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JSCALARMULBASE_LOCAL_MUL_SCAN_SAFE
    "H_MUL_SAFE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `p2:int64`; `row:int64`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; MODIFIABLE_SIMD_REGS] THEN
  ENSURES_INIT_TAC "s0" THEN

  ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC (1--16) THEN
  LOCAL_SQR_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_SQR_SCAN_SAFE_TAC THEN
  LOCAL_SQR_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_MUL_SCAN_SAFE_TAC THEN
  LOCAL_SUB_SCAN_SAFE_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_MADD_EXEC (104--185) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JSCALARMULBASE_MADD_SCAN_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 608),608))
              [(word pc,0x1620); (p1,216); (p2,144); (p3,216); (row,9216)] /\
          nonoverlapping (p3,216) (word pc,0x1620) /\
          nonoverlapping (p3,216) (row,9216)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jscalarmulbase_madd_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X29 s = row /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 row pc
                                (word_sub stackpointer (word 608))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,216; p2,144; p3,216; row,9216;
                           word_sub stackpointer (word 608),608]
                          [p3,216; word_sub stackpointer (word 608),608]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,216);
                  memory :> bytes(word_sub stackpointer (word 608),608)])`,
  P521_JSMB_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_MADD_EXEC
   P521_JSCALARMULBASE_MADD_SCAN_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 608 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the main function.                     *)
(* The event trace is split along the control flow: f_ev_i1 up to the first  *)
(* scan loop (the reduction call, the scalar preparation, the digit          *)
(* recoding), the 64 iterations of the first scan loop, f_ev_i2 between the  *)
(* scan loops, the 64 iterations of the second one, f_ev_i3 for round 14     *)
(* (four mixed additions), the 14 iterations of the main loop (a doubling    *)
(* and five mixed additions each) and f_ev_post (the fixup and the output).  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MADD_SCAN_SAFE_TAC n =
  REMOVE_THEN "H_MADD_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_madd_offset,
       p521_jscalarmulbase_madd_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
       `read X29 s`; p521_hmb_pc_plus p521_hmb_madd_offset;
       `read SP s`; `read X30 s`] n THENL
     [P521_HMB_EXISTS_E2_TAC; LABEL_TAC "H_MADD_SAFE" th]);;

let LOCAL_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_jdouble_offset,
       p521_jdouble_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       p521_hmb_pc_plus p521_hmb_jdouble_offset;
       `read SP s`; `read X30 s`] n THENL
     [P521_HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

let LOCAL_MOD_N521_SAFE_TAC n =
  REMOVE_THEN "H_MOD_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p521_hmb_mc,P521_JSCALARMULBASE_EXEC,p521_hmb_mod_offset,
       bignum_mod_n521_9_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       p521_hmb_pc_plus p521_hmb_mod_offset; `read X30 s`] n THENL
     [P521_HMB_EXISTS_E2_TAC; LABEL_TAC "H_MOD_SAFE" th]);;

let p521_hmb_safe_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
  APPEND (f_ev_post scalar res tables pc stackpointer)
   (APPEND
     (ENUMERATEL 14 (\i. f_ev_body scalar res tables pc stackpointer i))
     (APPEND (f_ev_i3 scalar res tables pc stackpointer)
      (APPEND
        (ENUMERATEL 64 (\j. f_ev_s3 scalar res tables pc stackpointer j))
       (APPEND (f_ev_i2 scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 64 (\j. f_ev_s4 scalar res tables pc stackpointer j))
          (f_ev_i1 scalar res tables pc stackpointer))))))
  :(uarch_event)list`;;

let p521_hmb_safe_main_inv =
 `\i s. read SP s = word_add stackpointer (word 752) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(1344 + 16 * (5 * i + 6))) /\
        read X23 s = word(14 - i) /\
        read X29 s = word tables`;;

let p521_hmb_safe_s4_inv =
 `\j s. read SP s = word_add stackpointer (word 752) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 1360) /\
        read X0 s = word_add (word tables) (word(144 * j)) /\
        read X3 s = word(64 - j)`;;

let p521_hmb_safe_s3_inv =
 `\j s. read SP s = word_add stackpointer (word 752) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 1376) /\
        read X0 s = word_add (word tables) (word(9216 + 144 * j)) /\
        read X3 s = word(64 - j)`;;

(* Stepping up to and including the instruction at byte offset off, from
   the current state; a call is stepped as its bl, then the callee by the
   tactic for the next state number. *)

let P521_HMB_SAFE_TO_TAC off =
  W(fun g ->
    let n = p521_hmb_state_num g and cur = p521_hmb_scan_pc_offset g in
    let k = (off - cur) / 4 + 1 in
    if k <= 0 then ALL_TAC
    else ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC ((n+1)--(n+k)));;

let P521_HMB_SAFE_CALL_TAC bloff tac =
  P521_HMB_SAFE_TO_TAC bloff THEN P521_HMB_CALL_TAC tac;;

(* The scalar reduction and preparation, the digit recoding and the setup
   of the first scan loop: straight-line code with the reduction call. *)

let P521_HMB_SAFE_I1_TAC =
  ENSURES_INIT_TAC "s0" THEN
  P521_HMB_SAFE_CALL_TAC 0x24 LOCAL_MOD_N521_SAFE_TAC THEN
  P521_HMB_SAFE_TO_TAC 0x1084 THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  P521_HMB_SAFE_TO_TAC 0x10c8 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  P521_HMB_SAFE_REGS_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* One iteration of a scan loop of 64 iterations (19 instructions). *)

let P521_HMB_SAFE_SCAN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P521_JSCALARMULBASE_EXEC (1--19) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [P521_HMB_LOOP_PC_TAC `64` `j:num`; ALL_TAC] THEN
  P521_HMB_SAFE_REGS_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Straight-line code from the current PC up to byte offset stop, with the
   calls (bl offset, tactic) in order. *)

let P521_HMB_SAFE_STRAIGHT_TAC calls stop =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  MAP_EVERY (fun (off,tac) -> P521_HMB_SAFE_CALL_TAC off tac) calls THEN
  P521_HMB_SAFE_TO_TAC (stop - 4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD_0] THEN
  P521_HMB_SAFE_REGS_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* Between the scan loops; round 14 (four mixed additions). *)

let P521_HMB_SAFE_I2_TAC = P521_HMB_SAFE_STRAIGHT_TAC [] 0x11d0;;

let P521_HMB_SAFE_I3_TAC =
  P521_HMB_SAFE_STRAIGHT_TAC
   (map (fun off -> off,LOCAL_MADD_SCAN_SAFE_TAC)
        [0x1298; 0x1318; 0x1394; 0x1410])
   0x1418;;

(* The initialization: up to the main loop, with the two scan loops. *)

let P521_HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0x11d0` `pc + 0x121c`
    p521_hmb_safe_s3_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0x10cc` `pc + 0x1118`
      p521_hmb_safe_s4_inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
      P521_HMB_SAFE_I1_TAC;
      P521_HMB_SAFE_SCAN_BODY_TAC;
      P521_HMB_SAFE_I2_TAC];
    P521_HMB_SAFE_SCAN_BODY_TAC;
    P521_HMB_SAFE_I3_TAC];;

(* One iteration of the main loop: the storeentry, the doubling and five
   mixed additions with the scan (163 instructions). *)

let P521_HMB_SAFE_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  P521_HMB_SAFE_CALL_TAC 0x1484 LOCAL_JDOUBLE_SAFE_TAC THEN
  MAP_EVERY (fun off -> P521_HMB_SAFE_CALL_TAC off LOCAL_MADD_SCAN_SAFE_TAC)
   [0x14a0; 0x1520; 0x15a0; 0x161c; 0x1698] THEN
  P521_HMB_SAFE_TO_TAC 0x16a0 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [P521_HMB_LOOP_PC_TAC `14` `i:num`; ALL_TAC] THEN
  P521_HMB_SAFE_REGS_TAC THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* After the main loop: the fixup and the output. *)

let P521_HMB_SAFE_POST_TAC =
  P521_HMB_SAFE_STRAIGHT_TAC [0x16b8,LOCAL_MADD_SCAN_SAFE_TAC] 0x183c;;

let p521_hmb_full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46224`]
    ~keep_maychanges:true
    (assoc "p521_jscalarmulbase" subroutine_signatures)
    P521_JSCALARMULBASE_CORRECT
    P521_JSCALARMULBASE_EXEC;;

let P521_JSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x1080)) /\
           ALL (nonoverlapping (stackpointer,2560))
               [(word pc,0x49c0); (word tables,46224); (res,216);
                (scalar,72)] /\
           nonoverlapping (res,216) (word pc,0x49c0)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p521_jscalarmulbase_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p521_jscalarmulbase_table_data /\
                    read SP s = word_add stackpointer (word 752) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0x183c) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,72; res,216; stackpointer,2560;
                           word tables,46224]
                          [res,216; stackpointer,2560]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,216);
                           memory :> bytes(stackpointer,2560)])`,
  ASSERT_CONCL_TAC p521_hmb_full_spec THEN

  (* The safety theorems of the three subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC BIGNUM_MOD_N521_9_SUBROUTINE_SAFE
    "H_MOD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JDOUBLE_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P521_JSCALARMULBASE_MADD_SCAN_SAFE_SUBROUTINE_LEMMA
    "H_MADD_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC p521_hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P521_JSCALARMULBASE_BYTES_LOADED_DATA] THEN

  (*** The main loop over the rounds 13, ..., 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `14` `pc + 0x1418` `pc + 0x16a4`
    p521_hmb_safe_main_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; P521_HMB_SAFE_INIT_TAC; P521_HMB_SAFE_BODY_TAC;
    P521_HMB_SAFE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the subroutine, including the stack frame.                      *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_full_subr_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`46224`]
    ~keep_maychanges:true
    (assoc "p521_jscalarmulbase" subroutine_signatures)
    P521_JSCALARMULBASE_SUBROUTINE_CORRECT
    P521_JSCALARMULBASE_EXEC;;

let P521_JSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x1080)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 2656),2656))
               [(word pc,0x49c0); (word tables,46224); (res,216);
                (scalar,72)] /\
           nonoverlapping (res,216) (word pc,0x49c0)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p521_jscalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p521_jscalarmulbase_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 2656))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,72; res,216;
                           word_sub stackpointer (word 2656),2656;
                           word tables,46224]
                          [res,216; word_sub stackpointer (word 2656),2656]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,216);
                  memory :> bytes(word_sub stackpointer (word 2656),2656)])`,
  ASSERT_CONCL_TAC p521_hmb_full_subr_spec THEN
  REWRITE_TAC[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
              fst P521_JSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P521_JSCALARMULBASE_EXEC
   (REWRITE_RULE[P521_JSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P521_JSCALARMULBASE_EXEC]
    P521_JSCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 2656 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
