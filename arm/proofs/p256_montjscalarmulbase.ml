(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Scalar multiplication of the NIST P-256 generator by a folded signed      *)
(* multi-comb ("Hamburg comb") with a 41024-byte table of affine multiples,  *)
(* using Jacobian doublings and mixed additions in Montgomery coordinates.   *)
(* The mathematics of the comb is in common/p256_signed_comb.ml.             *)
(*                                                                           *)
(* The code reduces the scalar mod n_256, folds it, and writes the 37        *)
(* (bf, mask) pairs (bf = index + 1) of the comb digits to the stack, the    *)
(* last one a dummy. Then for rounds i = 3 downto 0 the accumulator is       *)
(* doubled (if i < 3) and the comb digits d(8,i), d(7,i), ..., d(0,i) are    *)
(* added by mixed additions, d(8,3) being the initial accumulator. Each      *)
(* table lookup is a constant-time scan of a whole table row: the first two  *)
(* by separate loops, the others interleaved with the preceding mixed        *)
(* addition (the local subroutines p256_montjmixadd_scan64, scanning a       *)
(* 64-entry row, and p256_montjmixadd_scan128, scanning the 128-entry top    *)
(* row, which write the sum over their first input). The doubling is a       *)
(* local copy of p256_montjdouble. Finally -G is added to a copy of the      *)
(* accumulator, the sum being used if the folded scalar is even, and the     *)
(* result is negated if the scalar was folded.                               *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p256_montjdouble.ml";;

(* p256_montjdouble.ml adds the splitting of 128-bit memory reads into two   *)
(* 64-bit ones to the early rewrites of every step tactic. The proofs below  *)
(* about the 128-bit loads and stores of table entries need these reads      *)
(* whole, so take that rule out again.                                       *)

extra_early_rewrite_rules :=
  let th = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT) in
  filter (fun th' -> not(aconv (concl th') (concl th)))
         !extra_early_rewrite_rules;;

needs "common/p256_signed_comb.ml";;
needs "arm/proofs/utils/p256_scalarmulbase_common.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, with the local subroutines: the mixed additions with the table  *)
(* scan for 64-entry rows (at 0xbf4) and for the 128-entry top row (at       *)
(* 0x3458), and the doubling (at 0x66bc). The table is the .rodata data,     *)
(* checked against the comb definitions below.                               *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_mc,p256_montjscalarmulbase_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p256_montjscalarmulbase_table"
      | "_p256_montjscalarmulbase_table"
        -> "p256_montjscalarmulbase_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p256_montjscalarmulbase_mc"
    "arm/p256/p256_montjscalarmulbase.o"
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
  w 0xd284aa2a;         (* arm_MOV X10 (rvalue (word 9553)) *)
  w 0xf2bf8c6a;         (* arm_MOVK X10 (word 64611) 16 *)
  w 0xf2d9584a;         (* arm_MOVK X10 (word 51906) 32 *)
  w 0xf2fe772a;         (* arm_MOVK X10 (word 62393) 48 *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xd293d08b;         (* arm_MOV X11 (rvalue (word 40580)) *)
  w 0xf2b4e2eb;         (* arm_MOVK X11 (word 42775) 16 *)
  w 0xf2df55ab;         (* arm_MOVK X11 (word 64173) 32 *)
  w 0xf2f79ccb;         (* arm_MOVK X11 (word 48358) 48 *)
  w 0xb2607fed;         (* arm_MOV X13 (rvalue (word 18446744069414584320)) *)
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
  w 0xd292550a;         (* arm_MOV X10 (rvalue (word 37544)) *)
  w 0xf2afc62a;         (* arm_MOVK X10 (word 32305) 16 *)
  w 0xf2dcac2a;         (* arm_MOVK X10 (word 58721) 32 *)
  w 0xf2ef3b8a;         (* arm_MOVK X10 (word 31196) 48 *)
  w 0xd299e84b;         (* arm_MOV X11 (rvalue (word 53058)) *)
  w 0xf2ba716b;         (* arm_MOVK X11 (word 54155) 16 *)
  w 0xf2cfaacb;         (* arm_MOVK X11 (word 32086) 32 *)
  w 0xf2fbce6b;         (* arm_MOVK X11 (word 56947) 48 *)
  w 0x92f0000c;         (* arm_MOVN X12 (word 32768) 48 *)
  w 0xb2617fed;         (* arm_MOV X13 (rvalue (word 9223372034707292160)) *)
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
  ADRP (mk_var("p256_montjscalarmulbase_table_data",`:num`),0,2116,19);
  ADD_rri64 (mk_var("p256_montjscalarmulbase_table_data",`:num`),0,19,19);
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
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xfa0803e3;         (* arm_NGCS X3 X8 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f005f;         (* arm_CMP X2 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9021fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90327e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0xb2607fe1;         (* arm_MOV X1 (rvalue (word 18446744069414584320)) *)
  w 0xa90407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xb27f7be1;         (* arm_MOV X1 (rvalue (word 4294967294)) *)
  w 0xa90507e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&80))) *)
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
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xfa0803e3;         (* arm_NGCS X3 X8 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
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
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xfa0803e3;         (* arm_NGCS X3 X8 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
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
  w 0x94001730;         (* arm_BL (word 23744) *)
  w 0xd2800020;         (* arm_MOV X0 (rvalue (word 1)) *)
  w 0x4e080c19;         (* arm_DUP_GEN Q25 X0 64 128 *)
  w 0x91400a7c;         (* arm_ADD X28 X19 (rvalue (word 8192)) *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910183e2;         (* arm_ADD X2 SP (rvalue (word 96)) *)
  w 0x94000074;         (* arm_BL (word 464) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xfa0803e3;         (* arm_NGCS X3 X8 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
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
  w 0x94000059;         (* arm_BL (word 356) *)
  w 0xad0307e0;         (* arm_STP Q0 Q1 SP (Immediate_Offset (iword (&96))) *)
  w 0xad040fe2;         (* arm_STP Q2 Q3 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9481fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa94927e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xeb060000;         (* arm_SUBS X0 X0 X6 *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xfa070021;         (* arm_SBCS X1 X1 X7 *)
  w 0xfa0803e3;         (* arm_NGCS X3 X8 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0xda090084;         (* arm_SBC X4 X4 X9 *)
  w 0xeb1f03bf;         (* arm_CMP X29 XZR *)
  w 0x9a861006;         (* arm_CSEL X6 X0 X6 Condition_NE *)
  w 0x9a871027;         (* arm_CSEL X7 X1 X7 Condition_NE *)
  w 0x9a881068;         (* arm_CSEL X8 X3 X8 Condition_NE *)
  w 0x9a891089;         (* arm_CSEL X9 X4 X9 Condition_NE *)
  w 0xa9081fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90927e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xf10006f7;         (* arm_SUBS X23 X23 (rvalue (word 1)) *)
  w 0x54fffca1;         (* arm_BNE (word 2097044) *)
  w 0xaa1303fc;         (* arm_MOV X28 X19 *)
  w 0xa8c176c1;         (* arm_LDP X1 X29 X22 (Postimmediate_Offset (iword (&16))) *)
  w 0x4e080c38;         (* arm_DUP_GEN Q24 X1 64 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910183e2;         (* arm_ADD X2 SP (rvalue (word 96)) *)
  w 0x94000a56;         (* arm_BL (word 10584) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fff521;         (* arm_BNE (word 2096804) *)
  w 0x4eb91f38;         (* arm_MOV_VEC Q24 Q25 128 *)
  w 0x4eb91f37;         (* arm_MOV_VEC Q23 Q25 128 *)
  w 0xaa1303fc;         (* arm_MOV X28 X19 *)
  w 0x910283e0;         (* arm_ADD X0 SP (rvalue (word 160)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91402a62;         (* arm_ADD X2 X19 (rvalue (word 40960)) *)
  w 0x94000034;         (* arm_BL (word 208) *)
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
  w 0xb2407fe9;         (* arm_MOV X9 (rvalue (word 4294967295)) *)
  w 0xfa050129;         (* arm_SBCS X9 X9 X5 *)
  w 0xfa0603ea;         (* arm_NGCS X10 X6 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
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
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10303ff;         (* arm_SUB SP SP (rvalue (word 192)) *)
  w 0xaa0003f1;         (* arm_MOV X17 X0 *)
  w 0xaa0103f3;         (* arm_MOV X19 X1 *)
  w 0xaa0203f4;         (* arm_MOV X20 X2 *)
  w 0xa9440e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&64))) *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0xa9451664;         (* arm_LDP X4 X5 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x3dc01390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 64)) *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0x3dc01791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 80)) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0x3dc01b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 96)) *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x3dc01f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 112)) *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0x3dc02390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 128)) *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x3dc02791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 144)) *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0x3dc02b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 160)) *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0x3dc02f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 176)) *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0x3dc04390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 256)) *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x3dc04791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 272)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc04b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 288)) *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0x3dc04f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 304)) *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9011bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9441263;         (* arm_LDP X3 X4 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9451a65;         (* arm_LDP X5 X6 X19 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9422287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&32))) *)
  w 0xa9432a89;         (* arm_LDP X9 X10 X20 (Immediate_Offset (iword (&48))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc05390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 320)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc05791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 336)) *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc05b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 352)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc05f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 368)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0xa90333eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x3dc07390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 448)) *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc07791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 464)) *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x3dc07b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 480)) *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc07f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 496)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94207ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94327e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc08390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 512)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x3dc08791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 528)) *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc08b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 544)) *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x3dc08f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 560)) *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc0a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 640)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc0a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 656)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x3dc0ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 672)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc0af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 688)) *)
  w 0xa90313e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9402287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&0))) *)
  w 0xa9412a89;         (* arm_LDP X9 X10 X20 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x3dc0b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 704)) *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x3dc0b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 720)) *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc0bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 736)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc0bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 752)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc0d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 832)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x3dc0d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 848)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94407ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc0db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 864)) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94527e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc0df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 880)) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x3dc0e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 896)) *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x3dc0e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 912)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x3dc0eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 928)) *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x3dc0ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 944)) *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x3dc10390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1024)) *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc10791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1040)) *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc10b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1056)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc10f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1072)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc11390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1088)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc11791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1104)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc11b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1120)) *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x3dc11f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1136)) *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90333eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94207ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x3dc13390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1216)) *)
  w 0xa94327e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x3dc13791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1232)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x3dc13b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1248)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc13f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1264)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x3dc14390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1280)) *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x3dc14791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1296)) *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x3dc14b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1312)) *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc14f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1328)) *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90313e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9400e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9410e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc16390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1408)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc16791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1424)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc16b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1440)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x3dc16f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1456)) *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9420e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&32))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9430e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc17390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1472)) *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0x3dc17791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1488)) *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0x3dc17b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1504)) *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x3dc17f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1520)) *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x3dc19390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1600)) *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x3dc19791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1616)) *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x3dc19b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1632)) *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0x3dc19f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1648)) *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x3dc1a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1664)) *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x3dc1a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1680)) *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x3dc1ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1696)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x3dc1af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1712)) *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0xa90627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0xa9071bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x3dc1c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1792)) *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0x3dc1c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1808)) *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0x3dc1cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1824)) *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc1cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1840)) *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x3dc1d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1856)) *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0x3dc1d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1872)) *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0x3dc1db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1888)) *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x3dc1df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1904)) *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x3dc1f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1984)) *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9011bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc1f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2000)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9402267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&0))) *)
  w 0x3dc1fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2016)) *)
  w 0xa9412a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc1ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2032)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc20390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2048)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc20791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2064)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc20b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2080)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc20f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2096)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94807ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x3dc22390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2176)) *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94927e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x3dc22791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2192)) *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc22b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2208)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc22f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2224)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0x3dc23390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2240)) *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x3dc23791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2256)) *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x3dc23b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2272)) *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x3dc23f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2288)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc25390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2368)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc25791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2384)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc25b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2400)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x3dc25f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2416)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc26390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2432)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc26791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2448)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc26b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2464)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc26f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2480)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94407ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94527e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc28390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2560)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc28791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2576)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc28b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2592)) *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x3dc28f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2608)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x3dc29390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2624)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc29791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2640)) *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x3dc29b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2656)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc29f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2672)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x3dc2b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2752)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc2b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2768)) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc2bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2784)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc2bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2800)) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9442267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9452a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc2c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2816)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc2c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2832)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc2cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2848)) *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc2cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2864)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0xa90a3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc2e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2944)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x3dc2e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2960)) *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x3dc2eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2976)) *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x3dc2ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2992)) *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94a07ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94b27e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&176))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc2f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3008)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc2f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3024)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x3dc2fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3040)) *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc2ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3056)) *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x3dc31390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3136)) *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x3dc31791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3152)) *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x3dc31b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3168)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc31f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3184)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90a3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc32390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3200)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc32791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3216)) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc32b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3232)) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc32f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3248)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9422267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9432a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc34390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3328)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc34791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3344)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9063bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90733eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc34b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3360)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x3dc34f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3376)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc35390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3392)) *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x3dc35791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3408)) *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x3dc35b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3424)) *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x3dc35f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3440)) *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94607ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94727e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc37390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3520)) *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x3dc37791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3536)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc37b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3552)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc37f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3568)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x3dc38390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3584)) *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc38791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3600)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc38b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3616)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc38f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3632)) *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9063bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90713e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9492be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x3dc3a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3712)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc3a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3728)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc3ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3744)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc3af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3760)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x3dc3b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3776)) *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc3b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3792)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x3dc3bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3808)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94807ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc3bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3824)) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94927e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc3d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3904)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc3d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3920)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc3db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3936)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc3df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3952)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x3dc3e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3968)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc3e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3984)) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc3eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4000)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc3ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4016)) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9440660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9450e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0xaa030045;         (* arm_ORR X5 X2 X3 *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb1f009f;         (* arm_CMP X4 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa940368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&0))) *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0xa941368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0xa94817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa942368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&32))) *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa9491fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0xa943368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&48))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd280002c;         (* arm_MOV X12 (rvalue (word 1)) *)
  w 0xb2607fed;         (* arm_MOV X13 (rvalue (word 18446744069414584320)) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa94b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb27f7bed;         (* arm_MOV X13 (rvalue (word 4294967294)) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9000620;         (* arm_STP X0 X1 X17 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e22;         (* arm_STP X2 X3 X17 (Immediate_Offset (iword (&16))) *)
  w 0xa9021624;         (* arm_STP X4 X5 X17 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9031e26;         (* arm_STP X6 X7 X17 (Immediate_Offset (iword (&48))) *)
  w 0xa9042628;         (* arm_STP X8 X9 X17 (Immediate_Offset (iword (&64))) *)
  w 0xa9052e2a;         (* arm_STP X10 X11 X17 (Immediate_Offset (iword (&80))) *)
  w 0x910303ff;         (* arm_ADD SP SP (rvalue (word 192)) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10303ff;         (* arm_SUB SP SP (rvalue (word 192)) *)
  w 0xaa0003f1;         (* arm_MOV X17 X0 *)
  w 0xaa0103f3;         (* arm_MOV X19 X1 *)
  w 0xaa0203f4;         (* arm_MOV X20 X2 *)
  w 0xa9440e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&64))) *)
  w 0x3dc00380;         (* arm_LDR Q0 X28 (Immediate_Offset (word 0)) *)
  w 0xa9451664;         (* arm_LDP X4 X5 X19 (Immediate_Offset (iword (&80))) *)
  w 0x3dc00781;         (* arm_LDR Q1 X28 (Immediate_Offset (word 16)) *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x3dc00b82;         (* arm_LDR Q2 X28 (Immediate_Offset (word 32)) *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x3dc00f83;         (* arm_LDR Q3 X28 (Immediate_Offset (word 48)) *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0x3dc01390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 64)) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x3dc01791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 80)) *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0x3dc01b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 96)) *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x3dc01f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 112)) *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x3dc02390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 128)) *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x3dc02791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 144)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0x3dc02b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 160)) *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0x3dc02f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 176)) *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0x3dc03390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 192)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x3dc03791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 208)) *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x3dc03b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 224)) *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x3dc03f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 240)) *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0x3dc04390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 256)) *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x3dc04791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 272)) *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x3dc04b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 288)) *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x3dc04f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 304)) *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0x3dc05390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 320)) *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x3dc05791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 336)) *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x3dc05b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 352)) *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0x3dc05f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 368)) *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x3dc06390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 384)) *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0x3dc06791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 400)) *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0x3dc06b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 416)) *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0x3dc06f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 432)) *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x3dc07390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 448)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0x3dc07791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 464)) *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x3dc07b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 480)) *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x3dc07f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 496)) *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0x3dc08390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 512)) *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0x3dc08791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 528)) *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0x3dc08b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 544)) *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x3dc08f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 560)) *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9011bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9441263;         (* arm_LDP X3 X4 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9451a65;         (* arm_LDP X5 X6 X19 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9422287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9432a89;         (* arm_LDP X9 X10 X20 (Immediate_Offset (iword (&48))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc09390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 576)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc09791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 592)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc09b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 608)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc09f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 624)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x3dc0a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 640)) *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc0a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 656)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x3dc0ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 672)) *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc0af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 688)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc0b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 704)) *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc0b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 720)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x3dc0bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 736)) *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc0bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 752)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90333eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc0c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 768)) *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc0c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 784)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc0cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 800)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc0cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 816)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc0d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 832)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x3dc0d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 848)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc0db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 864)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc0df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 880)) *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x3dc0e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 896)) *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc0e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 912)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc0eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 928)) *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x3dc0ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 944)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94207ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94327e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc0f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 960)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc0f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 976)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x3dc0fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 992)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc0ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1008)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0x3dc10390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1024)) *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x3dc10791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1040)) *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x3dc10b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1056)) *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc10f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1072)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x3dc11390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1088)) *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0x3dc11791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1104)) *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc11b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1120)) *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x3dc11f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1136)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc12390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1152)) *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc12791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1168)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x3dc12b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1184)) *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc12f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1200)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x3dc13390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1216)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x3dc13791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1232)) *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0x3dc13b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1248)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x3dc13f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1264)) *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc14390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1280)) *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc14791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1296)) *)
  w 0xa90313e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc14b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1312)) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc14f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1328)) *)
  w 0xa9402287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&0))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9412a89;         (* arm_LDP X9 X10 X20 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc15390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1344)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc15791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1360)) *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc15b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1376)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc15f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1392)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc16390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1408)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc16791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1424)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc16b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1440)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc16f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1456)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc17390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1472)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc17791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1488)) *)
  w 0xa90533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc17b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1504)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x3dc17f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1520)) *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc18390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1536)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x3dc18791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1552)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc18b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1568)) *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc18f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1584)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x3dc19390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1600)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x3dc19791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1616)) *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x3dc19b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1632)) *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x3dc19f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1648)) *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94407ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x3dc1a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1664)) *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x3dc1a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1680)) *)
  w 0xa94527e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x3dc1ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1696)) *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x3dc1af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1712)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc1b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1728)) *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x3dc1b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1744)) *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x3dc1bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1760)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc1bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1776)) *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x3dc1c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1792)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x3dc1c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1808)) *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x3dc1cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1824)) *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x3dc1cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1840)) *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x3dc1d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1856)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc1d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1872)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc1db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1888)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc1df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1904)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc1e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1920)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc1e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 1936)) *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x3dc1eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 1952)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc1ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 1968)) *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc1f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 1984)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x3dc1f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2000)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc1fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2016)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc1ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2032)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90513e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0xa94013e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9411be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94223e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9432be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc20390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2048)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x3dc20791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2064)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc20b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2080)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc20f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2096)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc21390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2112)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x3dc21791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2128)) *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc21b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2144)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x3dc21f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2160)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc22390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2176)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc22791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2192)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc22b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2208)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc22f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2224)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90333eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x3dc23390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2240)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc23791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2256)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc23b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2272)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc23f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2288)) *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc24390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2304)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc24791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2320)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc24b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2336)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x3dc24f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2352)) *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc25390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2368)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x3dc25791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2384)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x3dc25b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2400)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x3dc25f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2416)) *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94207ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94327e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x3dc26390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2432)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc26791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2448)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc26b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2464)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc26f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2480)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x3dc27390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2496)) *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x3dc27791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2512)) *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x3dc27b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2528)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc27f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2544)) *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x3dc28390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2560)) *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x3dc28791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2576)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc28b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2592)) *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc28f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2608)) *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc29390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2624)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc29791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2640)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc29b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2656)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc29f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2672)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc2a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2688)) *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x3dc2a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2704)) *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x3dc2ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2720)) *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x3dc2af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2736)) *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x3dc2b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2752)) *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90313e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0x3dc2b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2768)) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc2bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2784)) *)
  w 0xa9400e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc2bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2800)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0xa9410e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&16))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc2c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2816)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x3dc2c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2832)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc2cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2848)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa90a1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc2cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2864)) *)
  w 0xa90b23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9421be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9420e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9430e64;         (* arm_LDP X4 X3 X19 (Immediate_Offset (iword (&48))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x3dc2d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2880)) *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x3dc2d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2896)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc2db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2912)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc2df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2928)) *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9021be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94a0fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa94b17e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&176))) *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0x3dc2e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 2944)) *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0x3dc2e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 2960)) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x3dc2eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 2976)) *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0x3dc2ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 2992)) *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc2f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3008)) *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x3dc2f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3024)) *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc2fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3040)) *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0x3dc2ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3056)) *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0x3dc30390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3072)) *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0x3dc30791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3088)) *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x3dc30b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3104)) *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x3dc30f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3120)) *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0x3dc31390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3136)) *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0x3dc31791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3152)) *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x3dc31b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3168)) *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0x3dc31f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3184)) *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0x3dc32390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3200)) *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0x3dc32791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3216)) *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0x3dc32b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3232)) *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x3dc32f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3248)) *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x3dc33390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3264)) *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0x3dc33791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3280)) *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0x3dc33b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3296)) *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0x3dc33f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3312)) *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0x3dc34390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3328)) *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x3dc34791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3344)) *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0x3dc34b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3360)) *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x3dc34f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3376)) *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0x3dc35390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3392)) *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0x3dc35791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3408)) *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0x3dc35b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3424)) *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0x3dc35f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3440)) *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa90627e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9071bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9420fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94317e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9ba27c4f;         (* arm_UMULL X15 W2 W2 *)
  w 0xd360fc4b;         (* arm_LSR X11 X2 32 *)
  w 0x3dc36390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3456)) *)
  w 0x9bab7d70;         (* arm_UMULL X16 W11 W11 *)
  w 0x3dc36791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3472)) *)
  w 0x9bab7c4b;         (* arm_UMULL X11 W2 W11 *)
  w 0xab0b85ef;         (* arm_ADDS X15 X15 (Shiftedreg X11 LSL 33) *)
  w 0x3dc36b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3488)) *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x3dc36f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3504)) *)
  w 0x9a0b0210;         (* arm_ADC X16 X16 X11 *)
  w 0x9ba37c60;         (* arm_UMULL X0 W3 W3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fc6b;         (* arm_LSR X11 X3 32 *)
  w 0x9bab7d61;         (* arm_UMULL X1 W11 W11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bab7c6b;         (* arm_UMULL X11 W3 W11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b037c4c;         (* arm_MUL X12 X2 X3 *)
  w 0x9bc37c4d;         (* arm_UMULH X13 X2 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0b8400;         (* arm_ADDS X0 X0 (Shiftedreg X11 LSL 33) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd35ffd6b;         (* arm_LSR X11 X11 31 *)
  w 0x9a0b0021;         (* arm_ADC X1 X1 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0x3dc37390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3520)) *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc37791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3536)) *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0x3dc37b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3552)) *)
  w 0xba0d0000;         (* arm_ADCS X0 X0 X13 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x3dc37f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3568)) *)
  w 0xd3607dec;         (* arm_LSL X12 X15 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0c01ed;         (* arm_SUBS X13 X15 X12 *)
  w 0xd360fdeb;         (* arm_LSR X11 X15 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda0b01ef;         (* arm_SBC X15 X15 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0c0210;         (* arm_ADDS X16 X16 X12 *)
  w 0xba0b0000;         (* arm_ADCS X0 X0 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0d0021;         (* arm_ADCS X1 X1 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xd3607e0c;         (* arm_LSL X12 X16 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0c020d;         (* arm_SUBS X13 X16 X12 *)
  w 0x3dc38390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3584)) *)
  w 0xd360fe0b;         (* arm_LSR X11 X16 32 *)
  w 0xda0b0210;         (* arm_SBC X16 X16 X11 *)
  w 0x3dc38791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3600)) *)
  w 0xab0c0000;         (* arm_ADDS X0 X0 X12 *)
  w 0x3dc38b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3616)) *)
  w 0xba0b0021;         (* arm_ADCS X1 X1 X11 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x3dc38f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3632)) *)
  w 0x9a1f0210;         (* arm_ADC X16 X16 XZR *)
  w 0x9b047c46;         (* arm_MUL X6 X2 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057c6e;         (* arm_MUL X14 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc47c48;         (* arm_UMULH X8 X2 X4 *)
  w 0xeb03004a;         (* arm_SUBS X10 X2 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0xeb0400ac;         (* arm_SUBS X12 X5 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b0c7d4b;         (* arm_MUL X11 X10 X12 *)
  w 0x9bcc7d4c;         (* arm_UMULH X12 X10 X12 *)
  w 0x3dc39390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3648)) *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x3dc39791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3664)) *)
  w 0xca0d016b;         (* arm_EOR X11 X11 X13 *)
  w 0xca0d018c;         (* arm_EOR X12 X12 X13 *)
  w 0x3dc39b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3680)) *)
  w 0xab0800c7;         (* arm_ADDS X7 X6 X8 *)
  w 0x3dc39f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3696)) *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x9bc57c69;         (* arm_UMULH X9 X3 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0e00e7;         (* arm_ADDS X7 X7 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba090108;         (* arm_ADCS X8 X8 X9 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0e0108;         (* arm_ADDS X8 X8 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f0129;         (* arm_ADC X9 X9 XZR *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0x9a0d0129;         (* arm_ADC X9 X9 X13 *)
  w 0x3dc3a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3712)) *)
  w 0xab0600c6;         (* arm_ADDS X6 X6 X6 *)
  w 0x3dc3a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3728)) *)
  w 0xba0700e7;         (* arm_ADCS X7 X7 X7 *)
  w 0xba080108;         (* arm_ADCS X8 X8 X8 *)
  w 0x3dc3ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3744)) *)
  w 0xba090129;         (* arm_ADCS X9 X9 X9 *)
  w 0x3dc3af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3760)) *)
  w 0x9a1f03ea;         (* arm_ADC X10 XZR XZR *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0100e7;         (* arm_ADCS X7 X7 X1 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba100129;         (* arm_ADCS X9 X9 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xd3607ccc;         (* arm_LSL X12 X6 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb0c00cd;         (* arm_SUBS X13 X6 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fccb;         (* arm_LSR X11 X6 32 *)
  w 0xda0b00c6;         (* arm_SBC X6 X6 X11 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0c00e7;         (* arm_ADDS X7 X7 X12 *)
  w 0x3dc3b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3776)) *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x3dc3b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3792)) *)
  w 0xba06014a;         (* arm_ADCS X10 X10 X6 *)
  w 0x3dc3bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3808)) *)
  w 0x9a1f03e6;         (* arm_ADC X6 XZR XZR *)
  w 0xd3607cec;         (* arm_LSL X12 X7 32 *)
  w 0x3dc3bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3824)) *)
  w 0xeb0c00ed;         (* arm_SUBS X13 X7 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fceb;         (* arm_LSR X11 X7 32 *)
  w 0xda0b00e7;         (* arm_SBC X7 X7 X11 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0c0108;         (* arm_ADDS X8 X8 X12 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0700c6;         (* arm_ADCS X6 X6 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f03e7;         (* arm_ADC X7 XZR XZR *)
  w 0x9b047c8b;         (* arm_MUL X11 X4 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0b0108;         (* arm_ADDS X8 X8 X11 *)
  w 0x3dc3c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3840)) *)
  w 0x9b057cac;         (* arm_MUL X12 X5 X5 *)
  w 0x9bc47c8b;         (* arm_UMULH X11 X4 X4 *)
  w 0x3dc3c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3856)) *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x3dc3cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3872)) *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x9bc57cac;         (* arm_UMULH X12 X5 X5 *)
  w 0x3dc3cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3888)) *)
  w 0xba0c00c6;         (* arm_ADCS X6 X6 X12 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b057c8b;         (* arm_MUL X11 X4 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc57c8c;         (* arm_UMULH X12 X4 X5 *)
  w 0xab0b016b;         (* arm_ADDS X11 X11 X11 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f03ed;         (* arm_ADC X13 XZR XZR *)
  w 0xab0b0129;         (* arm_ADDS X9 X9 X11 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0d00c6;         (* arm_ADCS X6 X6 X13 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc3d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3904)) *)
  w 0xb2407feb;         (* arm_MOV X11 (rvalue (word 4294967295)) *)
  w 0x3dc3d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3920)) *)
  w 0xb1000505;         (* arm_ADDS X5 X8 (rvalue (word 1)) *)
  w 0xfa0b012b;         (* arm_SBCS X11 X9 X11 *)
  w 0x3dc3db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 3936)) *)
  w 0xb26083ed;         (* arm_MOV X13 (rvalue (word 18446744069414584321)) *)
  w 0x3dc3df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 3952)) *)
  w 0xfa1f014c;         (* arm_SBCS X12 X10 XZR *)
  w 0xfa0d00cd;         (* arm_SBCS X13 X6 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f00ff;         (* arm_SBCS XZR X7 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8820a8;         (* arm_CSEL X8 X5 X8 Condition_CS *)
  w 0x9a892169;         (* arm_CSEL X9 X11 X9 Condition_CS *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8a218a;         (* arm_CSEL X10 X12 X10 Condition_CS *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a8621a6;         (* arm_CSEL X6 X13 X6 Condition_CS *)
  w 0xa90027e8;         (* arm_STP X8 X9 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9011bea;         (* arm_STP X10 X6 SP (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc3e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 3968)) *)
  w 0xa9402267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&0))) *)
  w 0x3dc3e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 3984)) *)
  w 0xa9412a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc3eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4000)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc3ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4016)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc3f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4032)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc3f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4048)) *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x3dc3fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4064)) *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x3dc3ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4080)) *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc40390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4096)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc40791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4112)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc40b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4128)) *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc40f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4144)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x3dc41390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4160)) *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x3dc41791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4176)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x3dc41b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4192)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc41f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4208)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc42390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4224)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x3dc42791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4240)) *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc42b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4256)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc42f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4272)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x3dc43390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4288)) *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x3dc43791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4304)) *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x3dc43b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4320)) *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x3dc43f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4336)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa94807ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa94927e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x3dc44390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4352)) *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc44791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4368)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x3dc44b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4384)) *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc44f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4400)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc45390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4416)) *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x3dc45791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4432)) *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x3dc45b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4448)) *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x3dc45f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4464)) *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x3dc46390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4480)) *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x3dc46791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4496)) *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x3dc46b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4512)) *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x3dc46f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4528)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x3dc47390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4544)) *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc47791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4560)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc47b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4576)) *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc47f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4592)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc48390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4608)) *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x3dc48791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4624)) *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x3dc48b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4640)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x3dc48f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4656)) *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc49390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4672)) *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x3dc49791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4688)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x3dc49b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4704)) *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc49f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4720)) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94423e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9452be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc4a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4736)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc4a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4752)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc4ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4768)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x3dc4af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4784)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x3dc4b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4800)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc4b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4816)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc4bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4832)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x3dc4bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4848)) *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc4c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4864)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc4c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4880)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc4cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4896)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc4cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4912)) *)
  w 0xa90533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&80))) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc4d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4928)) *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x3dc4d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 4944)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc4db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 4960)) *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x3dc4df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 4976)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x3dc4e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 4992)) *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x3dc4e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5008)) *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x3dc4eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5024)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc4ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5040)) *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x3dc4f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5056)) *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94407ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc4f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5072)) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x3dc4fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5088)) *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94527e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc4ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5104)) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc50390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5120)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc50791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5136)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc50b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5152)) *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x3dc50f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5168)) *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc51390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5184)) *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x3dc51791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5200)) *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0x3dc51b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5216)) *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x3dc51f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5232)) *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc52390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5248)) *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x3dc52791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5264)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x3dc52b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5280)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x3dc52f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5296)) *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x3dc53390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5312)) *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc53791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5328)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc53b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5344)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x3dc53f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5360)) *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x3dc54390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5376)) *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x3dc54791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5392)) *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc54b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5408)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x3dc54f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5424)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9043bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90513e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc55390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5440)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc55791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5456)) *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc55b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5472)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x3dc55f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5488)) *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc56390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5504)) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc56791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5520)) *)
  w 0xa9441be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9480fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc56b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5536)) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc56f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5552)) *)
  w 0xa94523e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9490fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&144))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x3dc57390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5568)) *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc57791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5584)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x3dc57b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5600)) *)
  w 0xa9061be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90723e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc57f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5616)) *)
  w 0xa94a13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&160))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94b1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&176))) *)
  w 0xa9442267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&64))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9452a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc58390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5632)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc58791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5648)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc58b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5664)) *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0x3dc58f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5680)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc59390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5696)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc59791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5712)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc59b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5728)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x3dc59f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5744)) *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x3dc5a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5760)) *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc5a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5776)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc5ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5792)) *)
  w 0xa90a3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc5af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5808)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc5b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5824)) *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc5b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5840)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x3dc5bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5856)) *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc5bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5872)) *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x3dc5c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5888)) *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x3dc5c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5904)) *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x3dc5cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5920)) *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x3dc5cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 5936)) *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x3dc5d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 5952)) *)
  w 0xa94a07ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc5d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 5968)) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x3dc5db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 5984)) *)
  w 0xa94b27e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc5df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6000)) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc5e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6016)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc5e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6032)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0x3dc5eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6048)) *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x3dc5ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6064)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc5f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6080)) *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x3dc5f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6096)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0x3dc5fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6112)) *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x3dc5ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6128)) *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x3dc60390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6144)) *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x3dc60791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6160)) *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc60b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6176)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x3dc60f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6192)) *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x3dc61390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6208)) *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x3dc61791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6224)) *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc61b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6240)) *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x3dc61f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6256)) *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x3dc62390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6272)) *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x3dc62791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6288)) *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0x3dc62b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6304)) *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc62f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6320)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0xa90a3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&160))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90b13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&176))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9401be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9440fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc63390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6336)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa94123e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc63791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6352)) *)
  w 0xa9450fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc63b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6368)) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0x3dc63f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6384)) *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9001be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&0))) *)
  w 0x3dc64390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6400)) *)
  w 0xa90123e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc64791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6416)) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x3dc64b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6432)) *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x3dc64f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6448)) *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x3dc65390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6464)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc65791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6480)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc65b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6496)) *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc65f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6512)) *)
  w 0xa94613e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9471be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&112))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa9422267;         (* arm_LDP X7 X8 X19 (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9432a69;         (* arm_LDP X9 X10 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc66390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6528)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc66791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6544)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc66b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6560)) *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc66f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6576)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc67390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6592)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x3dc67791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6608)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc67b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6624)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc67f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6640)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x3dc68390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6656)) *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc68791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6672)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9063bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&96))) *)
  w 0x3dc68b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6688)) *)
  w 0xa90733eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&112))) *)
  w 0x3dc68f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6704)) *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x3dc69390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6720)) *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x3dc69791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6736)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x3dc69b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6752)) *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc69f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6768)) *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x3dc6a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6784)) *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0x3dc6a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6800)) *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x3dc6ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6816)) *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x3dc6af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6832)) *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0x3dc6b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6848)) *)
  w 0xa94607ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x3dc6b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6864)) *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0x3dc6bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6880)) *)
  w 0xa94727e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&112))) *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x3dc6bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6896)) *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc6c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6912)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc6c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6928)) *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x3dc6cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 6944)) *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x3dc6cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 6960)) *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x3dc6d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 6976)) *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0x3dc6d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 6992)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x3dc6db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7008)) *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0x3dc6df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7024)) *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x3dc6e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7040)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x3dc6e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7056)) *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x3dc6eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7072)) *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x3dc6ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7088)) *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0x3dc6f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7104)) *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x3dc6f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7120)) *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0x3dc6fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7136)) *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x3dc6ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7152)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x3dc70390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7168)) *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x3dc70791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7184)) *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x3dc70b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7200)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x3dc70f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7216)) *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9063bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&96))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90713e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&112))) *)
  w 0xa94213e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9431be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94823e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&128))) *)
  w 0xa9492be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc71390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7232)) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc71791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7248)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x3dc71b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7264)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc71f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7280)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb04006f;         (* arm_SUBS X15 X3 X4 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x3dc72390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7296)) *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x3dc72791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7312)) *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0x3dc72b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7328)) *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc72f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7344)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc73390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7360)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc73791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7376)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc73b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7392)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc73f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7408)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa90933eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9b097cab;         (* arm_MUL X11 X5 X9 *)
  w 0x9b0a7ccd;         (* arm_MUL X13 X6 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9bc97cac;         (* arm_UMULH X12 X5 X9 *)
  w 0x3dc74390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7424)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x9bca7cce;         (* arm_UMULH X14 X6 X10 *)
  w 0x3dc74791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7440)) *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x3dc74b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7456)) *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0x3dc74f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7472)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xeb0600af;         (* arm_SUBS X15 X5 X6 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb090140;         (* arm_SUBS X0 X10 X9 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x9b007df0;         (* arm_MUL X16 X15 X0 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9bc07de0;         (* arm_UMULH X0 X15 X0 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xda812021;         (* arm_CINV X1 X1 Condition_CC *)
  w 0xca010210;         (* arm_EOR X16 X16 X1 *)
  w 0x3dc75390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7488)) *)
  w 0xca010000;         (* arm_EOR X0 X0 X1 *)
  w 0x3dc75791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7504)) *)
  w 0xb100043f;         (* arm_CMN X1 (rvalue (word 1)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0x3dc75b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7520)) *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x3dc75f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7536)) *)
  w 0x9a0101ce;         (* arm_ADC X14 X14 X1 *)
  w 0xeb0300a3;         (* arm_SUBS X3 X5 X3 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0400c4;         (* arm_SBCS X4 X6 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xda1f03e5;         (* arm_NGC X5 XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xca050063;         (* arm_EOR X3 X3 X5 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xca050084;         (* arm_EOR X4 X4 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xeb0900e7;         (* arm_SUBS X7 X7 X9 *)
  w 0xfa0a0108;         (* arm_SBCS X8 X8 X10 *)
  w 0x3dc76390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7552)) *)
  w 0xda1f03e9;         (* arm_NGC X9 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0x3dc76791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7568)) *)
  w 0xca0900e7;         (* arm_EOR X7 X7 X9 *)
  w 0x3dc76b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7584)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xca090108;         (* arm_EOR X8 X8 X9 *)
  w 0x3dc76f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7600)) *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xca0900aa;         (* arm_EOR X10 X5 X9 *)
  w 0xa94807ef;         (* arm_LDP X15 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xab0f016f;         (* arm_ADDS X15 X11 X15 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba010181;         (* arm_ADCS X1 X12 X1 *)
  w 0xa94927e5;         (* arm_LDP X5 X9 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0501a5;         (* arm_ADCS X5 X13 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0901c9;         (* arm_ADCS X9 X14 X9 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x3dc77390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7616)) *)
  w 0x9b087c8d;         (* arm_MUL X13 X4 X8 *)
  w 0x9bc77c6c;         (* arm_UMULH X12 X3 X7 *)
  w 0x3dc77791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7632)) *)
  w 0xab0d0170;         (* arm_ADDS X16 X11 X13 *)
  w 0x3dc77b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7648)) *)
  w 0x9bc87c8e;         (* arm_UMULH X14 X4 X8 *)
  w 0xba0e0180;         (* arm_ADCS X0 X12 X14 *)
  w 0x3dc77f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7664)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xeb040063;         (* arm_SUBS X3 X3 X4 *)
  w 0xda832463;         (* arm_CNEG X3 X3 Condition_CC *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb070100;         (* arm_SUBS X0 X8 X7 *)
  w 0xda802400;         (* arm_CNEG X0 X0 Condition_CC *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0x9b007c70;         (* arm_MUL X16 X3 X0 *)
  w 0x3dc78390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7680)) *)
  w 0x9bc07c60;         (* arm_UMULH X0 X3 X0 *)
  w 0xda842084;         (* arm_CINV X4 X4 Condition_CC *)
  w 0x3dc78791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7696)) *)
  w 0xca040210;         (* arm_EOR X16 X16 X4 *)
  w 0xca040000;         (* arm_EOR X0 X0 X4 *)
  w 0x3dc78b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7712)) *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x3dc78f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7728)) *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0001ad;         (* arm_ADCS X13 X13 X0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0x9a0401ce;         (* arm_ADC X14 X14 X4 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xca0a016b;         (* arm_EOR X11 X11 X10 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xba0f016b;         (* arm_ADCS X11 X11 X15 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xca0a018c;         (* arm_EOR X12 X12 X10 *)
  w 0xba01018c;         (* arm_ADCS X12 X12 X1 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xca0a01ad;         (* arm_EOR X13 X13 X10 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca0a01ce;         (* arm_EOR X14 X14 X10 *)
  w 0x3dc79390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7744)) *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0x3dc79791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7760)) *)
  w 0xba0a0043;         (* arm_ADCS X3 X2 X10 *)
  w 0xba1f0144;         (* arm_ADCS X4 X10 XZR *)
  w 0x3dc79b92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7776)) *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc79f93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7792)) *)
  w 0xab0f01ad;         (* arm_ADDS X13 X13 X15 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xba050063;         (* arm_ADCS X3 X3 X5 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0x9a02014a;         (* arm_ADC X10 X10 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xd3607d60;         (* arm_LSL X0 X11 32 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xeb000161;         (* arm_SUBS X1 X11 X0 *)
  w 0xd360fd70;         (* arm_LSR X16 X11 32 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xda10016b;         (* arm_SBC X11 X11 X16 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xab00018c;         (* arm_ADDS X12 X12 X0 *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0x3dc7a390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7808)) *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x3dc7a791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7824)) *)
  w 0xd3607d80;         (* arm_LSL X0 X12 32 *)
  w 0x3dc7ab92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7840)) *)
  w 0xeb000181;         (* arm_SUBS X1 X12 X0 *)
  w 0xd360fd90;         (* arm_LSR X16 X12 32 *)
  w 0x3dc7af93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7856)) *)
  w 0xda10018c;         (* arm_SBC X12 X12 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xab0001ad;         (* arm_ADDS X13 X13 X0 *)
  w 0xba1001ce;         (* arm_ADCS X14 X14 X16 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xba01016b;         (* arm_ADCS X11 X11 X1 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a1f018c;         (* arm_ADC X12 X12 XZR *)
  w 0xab0b0063;         (* arm_ADDS X3 X3 X11 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xba0c0084;         (* arm_ADCS X4 X4 X12 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x91000542;         (* arm_ADD X2 X10 (rvalue (word 1)) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xd3607c50;         (* arm_LSL X16 X2 32 *)
  w 0x3dc7b390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7872)) *)
  w 0xab100084;         (* arm_ADDS X4 X4 X16 *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x3dc7b791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7888)) *)
  w 0xcb0203ef;         (* arm_NEG X15 X2 *)
  w 0x3dc7bb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7904)) *)
  w 0xd1000610;         (* arm_SUB X16 X16 (rvalue (word 1)) *)
  w 0xeb0f01ad;         (* arm_SUBS X13 X13 X15 *)
  w 0x3dc7bf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7920)) *)
  w 0xfa1001ce;         (* arm_SBCS X14 X14 X16 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0xfa020084;         (* arm_SBCS X4 X4 X2 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xfa020147;         (* arm_SBCS X7 X10 X2 *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xab0701ad;         (* arm_ADDS X13 X13 X7 *)
  w 0xb2407fea;         (* arm_MOV X10 (rvalue (word 4294967295)) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xba0a01ce;         (* arm_ADCS X14 X14 X10 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb26083ea;         (* arm_MOV X10 (rvalue (word 18446744069414584321)) *)
  w 0x3dc7c390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 7936)) *)
  w 0x8a07014a;         (* arm_AND X10 X10 X7 *)
  w 0x9a0a0084;         (* arm_ADC X4 X4 X10 *)
  w 0x3dc7c791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 7952)) *)
  w 0xa9083bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90913e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc7cb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 7968)) *)
  w 0xa9481be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x3dc7cf93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 7984)) *)
  w 0xa9460fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&96))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa94923e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0xa9470fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&112))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xb2407fe4;         (* arm_MOV X4 (rvalue (word 4294967295)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc7d390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8000)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0x3dc7d791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8016)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xb26083e4;         (* arm_MOV X4 (rvalue (word 18446744069414584321)) *)
  w 0x3dc7db92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8032)) *)
  w 0x8a030084;         (* arm_AND X4 X4 X3 *)
  w 0x3dc7df93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8048)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9081be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&128))) *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa90923e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&144))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0xa9440660;         (* arm_LDP X0 X1 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9450e62;         (* arm_LDP X2 X3 X19 (Immediate_Offset (iword (&80))) *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xaa030045;         (* arm_ORR X5 X2 X3 *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xeb1f009f;         (* arm_CMP X4 XZR *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa940368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&0))) *)
  w 0x3dc7e390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8064)) *)
  w 0x9a8c1000;         (* arm_CSEL X0 X0 X12 Condition_NE *)
  w 0x9a8d1021;         (* arm_CSEL X1 X1 X13 Condition_NE *)
  w 0x3dc7e791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8080)) *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x3dc7eb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8096)) *)
  w 0xa941368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&16))) *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x3dc7ef93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8112)) *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xa94817e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&128))) *)
  w 0xa942368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&32))) *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8c1084;         (* arm_CSEL X4 X4 X12 Condition_NE *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0x9a8d10a5;         (* arm_CSEL X5 X5 X13 Condition_NE *)
  w 0xa9491fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&144))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa943368c;         (* arm_LDP X12 X13 X20 (Immediate_Offset (iword (&48))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0x9a8c10c6;         (* arm_CSEL X6 X6 X12 Condition_NE *)
  w 0x9a8d10e7;         (* arm_CSEL X7 X7 X13 Condition_NE *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa94a27e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&160))) *)
  w 0x3dc7f390;         (* arm_LDR Q16 X28 (Immediate_Offset (word 8128)) *)
  w 0xd280002c;         (* arm_MOV X12 (rvalue (word 1)) *)
  w 0xb2607fed;         (* arm_MOV X13 (rvalue (word 18446744069414584320)) *)
  w 0x3dc7f791;         (* arm_LDR Q17 X28 (Immediate_Offset (word 8144)) *)
  w 0x9a8c1108;         (* arm_CSEL X8 X8 X12 Condition_NE *)
  w 0x3dc7fb92;         (* arm_LDR Q18 X28 (Immediate_Offset (word 8160)) *)
  w 0x9a8d1129;         (* arm_CSEL X9 X9 X13 Condition_NE *)
  w 0xa94b2fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&176))) *)
  w 0x3dc7ff93;         (* arm_LDR Q19 X28 (Immediate_Offset (word 8176)) *)
  w 0x9280000c;         (* arm_MOVN X12 (word 0) 0 *)
  w 0x6ef73716;         (* arm_CMHI_VEC Q22 Q24 Q23 64 128 *)
  w 0xb27f7bed;         (* arm_MOV X13 (rvalue (word 4294967294)) *)
  w 0x9a8c114a;         (* arm_CSEL X10 X10 X12 Condition_NE *)
  w 0x4ef986f7;         (* arm_ADD_VEC Q23 Q23 Q25 64 128 *)
  w 0x9a8d116b;         (* arm_CSEL X11 X11 X13 Condition_NE *)
  w 0x6eb61e00;         (* arm_BIT Q0 Q16 Q22 128 *)
  w 0xa9000620;         (* arm_STP X0 X1 X17 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e22;         (* arm_STP X2 X3 X17 (Immediate_Offset (iword (&16))) *)
  w 0x6eb61e21;         (* arm_BIT Q1 Q17 Q22 128 *)
  w 0xa9021624;         (* arm_STP X4 X5 X17 (Immediate_Offset (iword (&32))) *)
  w 0x6eb61e42;         (* arm_BIT Q2 Q18 Q22 128 *)
  w 0xa9031e26;         (* arm_STP X6 X7 X17 (Immediate_Offset (iword (&48))) *)
  w 0xa9042628;         (* arm_STP X8 X9 X17 (Immediate_Offset (iword (&64))) *)
  w 0x6eb61e63;         (* arm_BIT Q3 Q19 Q22 128 *)
  w 0xa9052e2a;         (* arm_STP X10 X11 X17 (Immediate_Offset (iword (&80))) *)
  w 0x910303ff;         (* arm_ADD SP SP (rvalue (word 192)) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd10443ff;         (* arm_SUB SP SP (rvalue (word 272)) *)
  w 0xa90c53f3;         (* arm_STP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90d5bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xa90e63f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&224))) *)
  w 0xa90f6bf9;         (* arm_STP X25 X26 SP (Immediate_Offset (iword (&240))) *)
  w 0xa9107ffb;         (* arm_STP X27 XZR SP (Immediate_Offset (iword (&256))) *)
  w 0xaa0003f3;         (* arm_MOV X19 X0 *)
  w 0xaa0103f4;         (* arm_MOV X20 X1 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x3dc01293;         (* arm_LDR Q19 X20 (Immediate_Offset (word 64)) *)
  w 0xa9443689;         (* arm_LDP X9 X13 X20 (Immediate_Offset (iword (&64))) *)
  w 0x3dc01697;         (* arm_LDR Q23 X20 (Immediate_Offset (word 80)) *)
  w 0x3dc01280;         (* arm_LDR Q0 X20 (Immediate_Offset (word 64)) *)
  w 0xa9452a81;         (* arm_LDP X1 X10 X20 (Immediate_Offset (iword (&80))) *)
  w 0x4e935a7d;         (* arm_UZP2 Q29 Q19 Q19 32 *)
  w 0x0ea12a64;         (* arm_XTN Q4 Q19 32 *)
  w 0x9bcd7d28;         (* arm_UMULH X8 X9 X13 *)
  w 0x4ea00af4;         (* arm_REV64_VEC Q20 Q23 32 *)
  w 0x2eb3c270;         (* arm_UMULL_VEC Q16 Q19 Q19 32 *)
  w 0x2ea4c3a1;         (* arm_UMULL_VEC Q1 Q29 Q4 32 *)
  w 0x4ea09e94;         (* arm_MUL_VEC Q20 Q20 Q0 32 128 *)
  w 0xeb0d012e;         (* arm_SUBS X14 X9 X13 *)
  w 0x9bc17d2f;         (* arm_UMULH X15 X9 X1 *)
  w 0x4e183e10;         (* arm_UMOV X16 Q16 1 8 *)
  w 0x6eb3c264;         (* arm_UMULL2_VEC Q4 Q19 Q19 32 *)
  w 0x4e083e04;         (* arm_UMOV X4 Q16 0 8 *)
  w 0x4e801af1;         (* arm_UZP1 Q17 Q23 Q0 32 *)
  w 0x6ea02a93;         (* arm_UADDLP Q19 Q20 32 *)
  w 0xd37ffd07;         (* arm_LSR X7 X8 63 *)
  w 0x9b0d7d2b;         (* arm_MUL X11 X9 X13 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xda8e25c6;         (* arm_CNEG X6 X14 Condition_CC *)
  w 0x4e183c83;         (* arm_UMOV X3 Q4 1 8 *)
  w 0x4e083c8e;         (* arm_UMOV X14 Q4 0 8 *)
  w 0xeb010142;         (* arm_SUBS X2 X10 X1 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0xda822451;         (* arm_CNEG X17 X2 Condition_CC *)
  w 0xda8520a2;         (* arm_CINV X2 X5 Condition_CC *)
  w 0xab0c8485;         (* arm_ADDS X5 X4 (Shiftedreg X12 LSL 33) *)
  w 0x93cbfd04;         (* arm_EXTR X4 X8 X11 63 *)
  w 0xd35ffd88;         (* arm_LSR X8 X12 31 *)
  w 0x4e801814;         (* arm_UZP1 Q20 Q0 Q0 32 *)
  w 0x4f605673;         (* arm_SHL_VEC Q19 Q19 32 64 128 *)
  w 0x9a080210;         (* arm_ADC X16 X16 X8 *)
  w 0xab0985c8;         (* arm_ADDS X8 X14 (Shiftedreg X9 LSL 33) *)
  w 0xd35ffd2e;         (* arm_LSR X14 X9 31 *)
  w 0xd3607ca9;         (* arm_LSL X9 X5 32 *)
  w 0x2eb18293;         (* arm_UMLAL_VEC Q19 Q20 Q17 32 *)
  w 0x9a0e006e;         (* arm_ADC X14 X3 X14 *)
  w 0xab0b0610;         (* arm_ADDS X16 X16 (Shiftedreg X11 LSL 1) *)
  w 0xd360fca3;         (* arm_LSR X3 X5 32 *)
  w 0x9bd17ccc;         (* arm_UMULH X12 X6 X17 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9a0701cb;         (* arm_ADC X11 X14 X7 *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda0300a5;         (* arm_SBC X5 X5 X3 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x4e083e6e;         (* arm_UMOV X14 Q19 0 8 *)
  w 0x9b117cd1;         (* arm_MUL X17 X6 X17 *)
  w 0xba030083;         (* arm_ADCS X3 X4 X3 *)
  w 0xd3607e07;         (* arm_LSL X7 X16 32 *)
  w 0x9bca7dad;         (* arm_UMULH X13 X13 X10 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0xd360fe08;         (* arm_LSR X8 X16 32 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb070209;         (* arm_SUBS X9 X16 X7 *)
  w 0xda080210;         (* arm_SBC X16 X16 X8 *)
  w 0xab070067;         (* arm_ADDS X7 X3 X7 *)
  w 0x4e183e63;         (* arm_UMOV X3 Q19 1 8 *)
  w 0xba080166;         (* arm_ADCS X6 X11 X8 *)
  w 0x9bca7c2b;         (* arm_UMULH X11 X1 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xca020188;         (* arm_EOR X8 X12 X2 *)
  w 0x9a1f0209;         (* arm_ADC X9 X16 XZR *)
  w 0xab0f01d0;         (* arm_ADDS X16 X14 X15 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab03020c;         (* arm_ADDS X12 X16 X3 *)
  w 0xca020230;         (* arm_EOR X16 X17 X2 *)
  w 0x9b0a7c24;         (* arm_MUL X4 X1 X10 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0x9a1f0223;         (* arm_ADC X3 X17 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x9b0a7d51;         (* arm_MUL X17 X10 X10 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0801f0;         (* arm_ADCS X16 X15 X8 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9a020062;         (* arm_ADC X2 X3 X2 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba020042;         (* arm_ADCS X2 X2 X2 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab0701ce;         (* arm_ADDS X14 X14 X7 *)
  w 0x9b017c23;         (* arm_MUL X3 X1 X1 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xd360fdc7;         (* arm_LSR X7 X14 32 *)
  w 0xba050210;         (* arm_ADCS X16 X16 X5 *)
  w 0xd3607dc5;         (* arm_LSL X5 X14 32 *)
  w 0x9bc17c2d;         (* arm_UMULH X13 X1 X1 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab040088;         (* arm_ADDS X8 X4 X4 *)
  w 0xba0b0161;         (* arm_ADCS X1 X11 X11 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb0501c9;         (* arm_SUBS X9 X14 X5 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xab05018c;         (* arm_ADDS X12 X12 X5 *)
  w 0xba070210;         (* arm_ADCS X16 X16 X7 *)
  w 0xd3607d85;         (* arm_LSL X5 X12 32 *)
  w 0xd360fd87;         (* arm_LSR X7 X12 32 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xeb050189;         (* arm_SUBS X9 X12 X5 *)
  w 0xda07018c;         (* arm_SBC X12 X12 X7 *)
  w 0xab050210;         (* arm_ADDS X16 X16 X5 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab030210;         (* arm_ADDS X16 X16 X3 *)
  w 0xba0d0042;         (* arm_ADCS X2 X2 X13 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab080042;         (* arm_ADDS X2 X2 X8 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xb1000603;         (* arm_ADDS X3 X16 (rvalue (word 1)) *)
  w 0xfa060045;         (* arm_SBCS X5 X2 X6 *)
  w 0xfa1f01c8;         (* arm_SBCS X8 X14 XZR *)
  w 0xfa0b018b;         (* arm_SBCS X11 X12 X11 *)
  w 0xfa1f01ff;         (* arm_SBCS XZR X15 XZR *)
  w 0x9a902075;         (* arm_CSEL X21 X3 X16 Condition_CS *)
  w 0x9a8e2116;         (* arm_CSEL X22 X8 X14 Condition_CS *)
  w 0x9a8c2177;         (* arm_CSEL X23 X11 X12 Condition_CS *)
  w 0x9a8220b8;         (* arm_CSEL X24 X5 X2 Condition_CS *)
  w 0xa9015c16;         (* arm_STP X22 X23 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9006015;         (* arm_STP X21 X24 X0 (Immediate_Offset (iword (&0))) *)
  w 0x3dc00a93;         (* arm_LDR Q19 X20 (Immediate_Offset (word 32)) *)
  w 0xa9423689;         (* arm_LDP X9 X13 X20 (Immediate_Offset (iword (&32))) *)
  w 0x3dc00e97;         (* arm_LDR Q23 X20 (Immediate_Offset (word 48)) *)
  w 0x3dc00a80;         (* arm_LDR Q0 X20 (Immediate_Offset (word 32)) *)
  w 0xa9432a81;         (* arm_LDP X1 X10 X20 (Immediate_Offset (iword (&48))) *)
  w 0x4e935a7d;         (* arm_UZP2 Q29 Q19 Q19 32 *)
  w 0x0ea12a64;         (* arm_XTN Q4 Q19 32 *)
  w 0x9bcd7d28;         (* arm_UMULH X8 X9 X13 *)
  w 0x4ea00af4;         (* arm_REV64_VEC Q20 Q23 32 *)
  w 0x2eb3c270;         (* arm_UMULL_VEC Q16 Q19 Q19 32 *)
  w 0x2ea4c3a1;         (* arm_UMULL_VEC Q1 Q29 Q4 32 *)
  w 0x4ea09e94;         (* arm_MUL_VEC Q20 Q20 Q0 32 128 *)
  w 0xeb0d012e;         (* arm_SUBS X14 X9 X13 *)
  w 0x9bc17d2f;         (* arm_UMULH X15 X9 X1 *)
  w 0x4e183e10;         (* arm_UMOV X16 Q16 1 8 *)
  w 0x6eb3c264;         (* arm_UMULL2_VEC Q4 Q19 Q19 32 *)
  w 0x4e083e04;         (* arm_UMOV X4 Q16 0 8 *)
  w 0x4e801af1;         (* arm_UZP1 Q17 Q23 Q0 32 *)
  w 0x6ea02a93;         (* arm_UADDLP Q19 Q20 32 *)
  w 0xd37ffd07;         (* arm_LSR X7 X8 63 *)
  w 0x9b0d7d2b;         (* arm_MUL X11 X9 X13 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xda8e25c6;         (* arm_CNEG X6 X14 Condition_CC *)
  w 0x4e183c83;         (* arm_UMOV X3 Q4 1 8 *)
  w 0x4e083c8e;         (* arm_UMOV X14 Q4 0 8 *)
  w 0xeb010142;         (* arm_SUBS X2 X10 X1 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0xda822451;         (* arm_CNEG X17 X2 Condition_CC *)
  w 0xda8520a2;         (* arm_CINV X2 X5 Condition_CC *)
  w 0xab0c8485;         (* arm_ADDS X5 X4 (Shiftedreg X12 LSL 33) *)
  w 0x93cbfd04;         (* arm_EXTR X4 X8 X11 63 *)
  w 0xd35ffd88;         (* arm_LSR X8 X12 31 *)
  w 0x4e801814;         (* arm_UZP1 Q20 Q0 Q0 32 *)
  w 0x4f605673;         (* arm_SHL_VEC Q19 Q19 32 64 128 *)
  w 0x9a080210;         (* arm_ADC X16 X16 X8 *)
  w 0xab0985c8;         (* arm_ADDS X8 X14 (Shiftedreg X9 LSL 33) *)
  w 0xd35ffd2e;         (* arm_LSR X14 X9 31 *)
  w 0xd3607ca9;         (* arm_LSL X9 X5 32 *)
  w 0x2eb18293;         (* arm_UMLAL_VEC Q19 Q20 Q17 32 *)
  w 0x9a0e006e;         (* arm_ADC X14 X3 X14 *)
  w 0xab0b0610;         (* arm_ADDS X16 X16 (Shiftedreg X11 LSL 1) *)
  w 0xd360fca3;         (* arm_LSR X3 X5 32 *)
  w 0x9bd17ccc;         (* arm_UMULH X12 X6 X17 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9a0701cb;         (* arm_ADC X11 X14 X7 *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda0300a5;         (* arm_SBC X5 X5 X3 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x4e083e6e;         (* arm_UMOV X14 Q19 0 8 *)
  w 0x9b117cd1;         (* arm_MUL X17 X6 X17 *)
  w 0xba030083;         (* arm_ADCS X3 X4 X3 *)
  w 0xd3607e07;         (* arm_LSL X7 X16 32 *)
  w 0x9bca7dad;         (* arm_UMULH X13 X13 X10 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0xd360fe08;         (* arm_LSR X8 X16 32 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb070209;         (* arm_SUBS X9 X16 X7 *)
  w 0xda080210;         (* arm_SBC X16 X16 X8 *)
  w 0xab070067;         (* arm_ADDS X7 X3 X7 *)
  w 0x4e183e63;         (* arm_UMOV X3 Q19 1 8 *)
  w 0xba080166;         (* arm_ADCS X6 X11 X8 *)
  w 0x9bca7c2b;         (* arm_UMULH X11 X1 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xca020188;         (* arm_EOR X8 X12 X2 *)
  w 0x9a1f0209;         (* arm_ADC X9 X16 XZR *)
  w 0xab0f01d0;         (* arm_ADDS X16 X14 X15 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab03020c;         (* arm_ADDS X12 X16 X3 *)
  w 0xca020230;         (* arm_EOR X16 X17 X2 *)
  w 0x9b0a7c24;         (* arm_MUL X4 X1 X10 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0x9a1f0223;         (* arm_ADC X3 X17 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x9b0a7d51;         (* arm_MUL X17 X10 X10 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0801f0;         (* arm_ADCS X16 X15 X8 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9a020062;         (* arm_ADC X2 X3 X2 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba020042;         (* arm_ADCS X2 X2 X2 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab0701ce;         (* arm_ADDS X14 X14 X7 *)
  w 0x9b017c23;         (* arm_MUL X3 X1 X1 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xd360fdc7;         (* arm_LSR X7 X14 32 *)
  w 0xba050210;         (* arm_ADCS X16 X16 X5 *)
  w 0xd3607dc5;         (* arm_LSL X5 X14 32 *)
  w 0x9bc17c2d;         (* arm_UMULH X13 X1 X1 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab040088;         (* arm_ADDS X8 X4 X4 *)
  w 0xba0b0161;         (* arm_ADCS X1 X11 X11 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb0501c9;         (* arm_SUBS X9 X14 X5 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xab05018c;         (* arm_ADDS X12 X12 X5 *)
  w 0xba070210;         (* arm_ADCS X16 X16 X7 *)
  w 0xd3607d85;         (* arm_LSL X5 X12 32 *)
  w 0xd360fd87;         (* arm_LSR X7 X12 32 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xeb050189;         (* arm_SUBS X9 X12 X5 *)
  w 0xda07018c;         (* arm_SBC X12 X12 X7 *)
  w 0xab050210;         (* arm_ADDS X16 X16 X5 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab030210;         (* arm_ADDS X16 X16 X3 *)
  w 0xba0d0042;         (* arm_ADCS X2 X2 X13 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab080042;         (* arm_ADDS X2 X2 X8 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xb1000603;         (* arm_ADDS X3 X16 (rvalue (word 1)) *)
  w 0xfa060045;         (* arm_SBCS X5 X2 X6 *)
  w 0xfa1f01c8;         (* arm_SBCS X8 X14 XZR *)
  w 0xfa0b018b;         (* arm_SBCS X11 X12 X11 *)
  w 0xfa1f01ff;         (* arm_SBCS XZR X15 XZR *)
  w 0x9a902070;         (* arm_CSEL X16 X3 X16 Condition_CS *)
  w 0x9a8e210e;         (* arm_CSEL X14 X8 X14 Condition_CS *)
  w 0x9a8c216c;         (* arm_CSEL X12 X11 X12 Condition_CS *)
  w 0x9a8220a2;         (* arm_CSEL X2 X5 X2 Condition_CS *)
  w 0xa90333ee;         (* arm_STP X14 X12 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9020bf0;         (* arm_STP X16 X2 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9401a85;         (* arm_LDP X5 X6 X20 (Immediate_Offset (iword (&0))) *)
  w 0xeb1500a5;         (* arm_SUBS X5 X5 X21 *)
  w 0xfa1800c6;         (* arm_SBCS X6 X6 X24 *)
  w 0xa9412287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&16))) *)
  w 0xfa1600e7;         (* arm_SBCS X7 X7 X22 *)
  w 0xfa170108;         (* arm_SBCS X8 X8 X23 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300aa;         (* arm_ADDS X10 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xba0400d9;         (* arm_ADCS X25 X6 X4 *)
  w 0xba1f00fa;         (* arm_ADCS X26 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0x9a04011b;         (* arm_ADC X27 X8 X4 *)
  w 0xa90667ea;         (* arm_STP X10 X25 SP (Immediate_Offset (iword (&96))) *)
  w 0xa9076ffa;         (* arm_STP X26 X27 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9401a85;         (* arm_LDP X5 X6 X20 (Immediate_Offset (iword (&0))) *)
  w 0xab1500a5;         (* arm_ADDS X5 X5 X21 *)
  w 0xba1800c6;         (* arm_ADCS X6 X6 X24 *)
  w 0xa9412287;         (* arm_LDP X7 X8 X20 (Immediate_Offset (iword (&16))) *)
  w 0xba1600e7;         (* arm_ADCS X7 X7 X22 *)
  w 0xba170108;         (* arm_ADCS X8 X8 X23 *)
  w 0xda9f33e3;         (* arm_CSETM X3 Condition_CS *)
  w 0xeb0300a9;         (* arm_SUBS X9 X5 X3 *)
  w 0x92407c61;         (* arm_AND X1 X3 (rvalue (word 4294967295)) *)
  w 0xfa0100c5;         (* arm_SBCS X5 X6 X1 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0x92608062;         (* arm_AND X2 X3 (rvalue (word 18446744069414584321)) *)
  w 0xda020108;         (* arm_SBC X8 X8 X2 *)
  w 0xa90417e9;         (* arm_STP X9 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc01bf4;         (* arm_LDR Q20 SP (Immediate_Offset (word 96)) *)
  w 0x3dc013e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 64)) *)
  w 0x4ea00a90;         (* arm_REV64_VEC Q16 Q20 32 *)
  w 0xeb050124;         (* arm_SUBS X4 X9 X5 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xda84248d;         (* arm_CNEG X13 X4 Condition_CC *)
  w 0x4ea09e10;         (* arm_MUL_VEC Q16 Q16 Q0 32 128 *)
  w 0x9bd97cac;         (* arm_UMULH X12 X5 X25 *)
  w 0x4e801a9c;         (* arm_UZP1 Q28 Q20 Q0 32 *)
  w 0xeb0900ee;         (* arm_SUBS X14 X7 X9 *)
  w 0x3dc01ff4;         (* arm_LDR Q20 SP (Immediate_Offset (word 112)) *)
  w 0xfa050105;         (* arm_SBCS X5 X8 X5 *)
  w 0xda1f03f1;         (* arm_NGC X17 XZR *)
  w 0xeb0800e8;         (* arm_SUBS X8 X7 X8 *)
  w 0x6ea02a1b;         (* arm_UADDLP Q27 Q16 32 *)
  w 0x9bca7d24;         (* arm_UMULH X4 X9 X10 *)
  w 0x4e801815;         (* arm_UZP1 Q21 Q0 Q0 32 *)
  w 0xda88250b;         (* arm_CNEG X11 X8 Condition_CC *)
  w 0x4f605771;         (* arm_SHL_VEC Q17 Q27 32 64 128 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xeb0a0329;         (* arm_SUBS X9 X25 X10 *)
  w 0xca1101c7;         (* arm_EOR X7 X14 X17 *)
  w 0x2ebc82b1;         (* arm_UMLAL_VEC Q17 Q21 Q28 32 *)
  w 0xda892528;         (* arm_CNEG X8 X9 Condition_CC *)
  w 0xda832069;         (* arm_CINV X9 X3 Condition_CC *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x3dc017fc;         (* arm_LDR Q28 SP (Immediate_Offset (word 80)) *)
  w 0xba1f00ee;         (* arm_ADCS X14 X7 XZR *)
  w 0x9b087da7;         (* arm_MUL X7 X13 X8 *)
  w 0xca1100a1;         (* arm_EOR X1 X5 X17 *)
  w 0xba1f0025;         (* arm_ADCS X5 X1 XZR *)
  w 0x0ea12a81;         (* arm_XTN Q1 Q20 32 *)
  w 0x4e083e21;         (* arm_UMOV X1 Q17 0 8 *)
  w 0x4e183e23;         (* arm_UMOV X3 Q17 1 8 *)
  w 0x4e945a90;         (* arm_UZP2 Q16 Q20 Q20 32 *)
  w 0x9bc87db0;         (* arm_UMULH X16 X13 X8 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xab030028;         (* arm_ADDS X8 X1 X3 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x0ea12b80;         (* arm_XTN Q0 Q28 32 *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xab080088;         (* arm_ADDS X8 X4 X8 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0xca09020d;         (* arm_EOR X13 X16 X9 *)
  w 0xba0d0070;         (* arm_ADCS X16 X3 X13 *)
  w 0xd3607c23;         (* arm_LSL X3 X1 32 *)
  w 0x9a09018d;         (* arm_ADC X13 X12 X9 *)
  w 0xeb1a014c;         (* arm_SUBS X12 X10 X26 *)
  w 0xfa1b0329;         (* arm_SBCS X9 X25 X27 *)
  w 0xd360fc2a;         (* arm_LSR X10 X1 32 *)
  w 0xda1f03e4;         (* arm_NGC X4 XZR *)
  w 0xeb1a0366;         (* arm_SUBS X6 X27 X26 *)
  w 0xda8f21e2;         (* arm_CINV X2 X15 Condition_CC *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xeb030027;         (* arm_SUBS X7 X1 X3 *)
  w 0xca040129;         (* arm_EOR X9 X9 X4 *)
  w 0xda0a0021;         (* arm_SBC X1 X1 X10 *)
  w 0xab03010f;         (* arm_ADDS X15 X8 X3 *)
  w 0xba0a0203;         (* arm_ADCS X3 X16 X10 *)
  w 0x9b067d70;         (* arm_MUL X16 X11 X6 *)
  w 0xba0701a8;         (* arm_ADCS X8 X13 X7 *)
  w 0xca04018d;         (* arm_EOR X13 X12 X4 *)
  w 0x9a1f002a;         (* arm_ADC X10 X1 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0xba1f01ab;         (* arm_ADCS X11 X13 XZR *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xd3607ded;         (* arm_LSL X13 X15 32 *)
  w 0xeb0d01ec;         (* arm_SUBS X12 X15 X13 *)
  w 0xd360fde7;         (* arm_LSR X7 X15 32 *)
  w 0xda0701ef;         (* arm_SBC X15 X15 X7 *)
  w 0xab0d0075;         (* arm_ADDS X21 X3 X13 *)
  w 0xba070116;         (* arm_ADCS X22 X8 X7 *)
  w 0x9bcb7dc8;         (* arm_UMULH X8 X14 X11 *)
  w 0x2ea1c015;         (* arm_UMULL_VEC Q21 Q0 Q1 32 *)
  w 0xba0c0157;         (* arm_ADCS X23 X10 X12 *)
  w 0x2eb0c003;         (* arm_UMULL_VEC Q3 Q0 Q16 32 *)
  w 0x9a1f01f8;         (* arm_ADC X24 X15 XZR *)
  w 0x4ea00a98;         (* arm_REV64_VEC Q24 Q20 32 *)
  w 0x6f00e5e2;         (* arm_MOVI Q2 (word 4294967295) *)
  w 0x9b0b7dca;         (* arm_MUL X10 X14 X11 *)
  w 0x4ebc9f04;         (* arm_MUL_VEC Q4 Q24 Q28 32 128 *)
  w 0xeb0501cd;         (* arm_SUBS X13 X14 X5 *)
  w 0x4e9c5b93;         (* arm_UZP2 Q19 Q28 Q28 32 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0x6f6016a3;         (* arm_USRA_VEC Q3 Q21 32 64 128 *)
  w 0x9b017ca7;         (* arm_MUL X7 X5 X1 *)
  w 0x2eb0c275;         (* arm_UMULL_VEC Q21 Q19 Q16 32 *)
  w 0xda8d25ad;         (* arm_CNEG X13 X13 Condition_CC *)
  w 0x6ea02885;         (* arm_UADDLP Q5 Q4 32 *)
  w 0xeb0b002b;         (* arm_SUBS X11 X1 X11 *)
  w 0x4e221c70;         (* arm_AND_VEC Q16 Q3 Q2 128 *)
  w 0x9bc17ca5;         (* arm_UMULH X5 X5 X1 *)
  w 0x4f6054b8;         (* arm_SHL_VEC Q24 Q5 32 64 128 *)
  w 0xda8b256b;         (* arm_CNEG X11 X11 Condition_CC *)
  w 0x2ea18270;         (* arm_UMLAL_VEC Q16 Q19 Q1 32 *)
  w 0xda8f21ec;         (* arm_CINV X12 X15 Condition_CC *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0xab07014f;         (* arm_ADDS X15 X10 X7 *)
  w 0x9b0b7dae;         (* arm_MUL X14 X13 X11 *)
  w 0xca0200c1;         (* arm_EOR X1 X6 X2 *)
  w 0xba050106;         (* arm_ADCS X6 X8 X5 *)
  w 0x6f601475;         (* arm_USRA_VEC Q21 Q3 32 64 128 *)
  w 0xba1f00a9;         (* arm_ADCS X9 X5 XZR *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab0f010f;         (* arm_ADDS X15 X8 X15 *)
  w 0xba0600e7;         (* arm_ADCS X7 X7 X6 *)
  w 0xca0c01c8;         (* arm_EOR X8 X14 X12 *)
  w 0x6f601615;         (* arm_USRA_VEC Q21 Q16 32 64 128 *)
  w 0xba1f012d;         (* arm_ADCS X13 X9 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0x4e183f09;         (* arm_UMOV X9 Q24 1 8 *)
  w 0xba0801ee;         (* arm_ADCS X14 X15 X8 *)
  w 0xca0c0166;         (* arm_EOR X6 X11 X12 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x4e083f05;         (* arm_UMOV X5 Q24 0 8 *)
  w 0x4e183eab;         (* arm_UMOV X11 Q21 1 8 *)
  w 0x4e083ea7;         (* arm_UMOV X7 Q21 0 8 *)
  w 0x9a0c01a3;         (* arm_ADC X3 X13 X12 *)
  w 0xab0900ac;         (* arm_ADDS X12 X5 X9 *)
  w 0xba0b00ed;         (* arm_ADCS X13 X7 X11 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xab0c00ec;         (* arm_ADDS X12 X7 X12 *)
  w 0xca020210;         (* arm_EOR X16 X16 X2 *)
  w 0xba0d0127;         (* arm_ADCS X7 X9 X13 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba100190;         (* arm_ADCS X16 X12 X16 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0x9a020162;         (* arm_ADC X2 X11 X2 *)
  w 0xab1500a7;         (* arm_ADDS X7 X5 X21 *)
  w 0xba16020f;         (* arm_ADCS X15 X16 X22 *)
  w 0xca040225;         (* arm_EOR X5 X17 X4 *)
  w 0xba170029;         (* arm_ADCS X9 X1 X23 *)
  w 0xca050141;         (* arm_EOR X1 X10 X5 *)
  w 0xba180050;         (* arm_ADCS X16 X2 X24 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca0501cd;         (* arm_EOR X13 X14 X5 *)
  w 0xba07002e;         (* arm_ADCS X14 X1 X7 *)
  w 0xca0500c1;         (* arm_EOR X1 X6 X5 *)
  w 0xba0f01a6;         (* arm_ADCS X6 X13 X15 *)
  w 0xba09002a;         (* arm_ADCS X10 X1 X9 *)
  w 0xca050064;         (* arm_EOR X4 X3 X5 *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xba100088;         (* arm_ADCS X8 X4 X16 *)
  w 0xd360fdcd;         (* arm_LSR X13 X14 32 *)
  w 0xba050051;         (* arm_ADCS X17 X2 X5 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x9a1f00a4;         (* arm_ADC X4 X5 XZR *)
  w 0xab07014c;         (* arm_ADDS X12 X10 X7 *)
  w 0xba0f0107;         (* arm_ADCS X7 X8 X15 *)
  w 0xba090225;         (* arm_ADCS X5 X17 X9 *)
  w 0xba100169;         (* arm_ADCS X9 X11 X16 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x9a02008a;         (* arm_ADC X10 X4 X2 *)
  w 0xeb0b01d1;         (* arm_SUBS X17 X14 X11 *)
  w 0xda0d01c4;         (* arm_SBC X4 X14 X13 *)
  w 0xab0b00cb;         (* arm_ADDS X11 X6 X11 *)
  w 0xba0d018c;         (* arm_ADCS X12 X12 X13 *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xba1100f1;         (* arm_ADCS X17 X7 X17 *)
  w 0xd360fd67;         (* arm_LSR X7 X11 32 *)
  w 0x9a1f008d;         (* arm_ADC X13 X4 XZR *)
  w 0xeb0f0164;         (* arm_SUBS X4 X11 X15 *)
  w 0xda07016b;         (* arm_SBC X11 X11 X7 *)
  w 0xab0f0188;         (* arm_ADDS X8 X12 X15 *)
  w 0xba07022f;         (* arm_ADCS X15 X17 X7 *)
  w 0xba0401a4;         (* arm_ADCS X4 X13 X4 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0400a7;         (* arm_ADDS X7 X5 X4 *)
  w 0xba0b0131;         (* arm_ADCS X17 X9 X11 *)
  w 0x9a1f014d;         (* arm_ADC X13 X10 XZR *)
  w 0x910005ac;         (* arm_ADD X12 X13 (rvalue (word 1)) *)
  w 0xcb0c03eb;         (* arm_NEG X11 X12 *)
  w 0xd3607d84;         (* arm_LSL X4 X12 32 *)
  w 0xab040231;         (* arm_ADDS X17 X17 X4 *)
  w 0xd1000484;         (* arm_SUB X4 X4 (rvalue (word 1)) *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb0b010b;         (* arm_SUBS X11 X8 X11 *)
  w 0xfa0401e4;         (* arm_SBCS X4 X15 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa0c0231;         (* arm_SBCS X17 X17 X12 *)
  w 0xfa0c01ad;         (* arm_SBCS X13 X13 X12 *)
  w 0xb26083ec;         (* arm_MOV X12 (rvalue (word 18446744069414584321)) *)
  w 0xab0d0175;         (* arm_ADDS X21 X11 X13 *)
  w 0x8a0d0021;         (* arm_AND X1 X1 X13 *)
  w 0xba010096;         (* arm_ADCS X22 X4 X1 *)
  w 0x8a0d0181;         (* arm_AND X1 X12 X13 *)
  w 0xa9065bf5;         (* arm_STP X21 X22 SP (Immediate_Offset (iword (&96))) *)
  w 0xba1f00f7;         (* arm_ADCS X23 X7 XZR *)
  w 0x9a010238;         (* arm_ADC X24 X17 X1 *)
  w 0xa90763f7;         (* arm_STP X23 X24 SP (Immediate_Offset (iword (&112))) *)
  w 0xa9421684;         (* arm_LDP X4 X5 X20 (Immediate_Offset (iword (&32))) *)
  w 0xa9442688;         (* arm_LDP X8 X9 X20 (Immediate_Offset (iword (&64))) *)
  w 0xab080084;         (* arm_ADDS X4 X4 X8 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xa9431e86;         (* arm_LDP X6 X7 X20 (Immediate_Offset (iword (&48))) *)
  w 0xa9452e8a;         (* arm_LDP X10 X11 X20 (Immediate_Offset (iword (&80))) *)
  w 0xba0a00c6;         (* arm_ADCS X6 X6 X10 *)
  w 0xba0b00e7;         (* arm_ADCS X7 X7 X11 *)
  w 0x9a1f03e3;         (* arm_ADC X3 XZR XZR *)
  w 0xb1000488;         (* arm_ADDS X8 X4 (rvalue (word 1)) *)
  w 0xb2407fe9;         (* arm_MOV X9 (rvalue (word 4294967295)) *)
  w 0xfa0900a9;         (* arm_SBCS X9 X5 X9 *)
  w 0xfa1f00ca;         (* arm_SBCS X10 X6 XZR *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0xfa0b00eb;         (* arm_SBCS X11 X7 X11 *)
  w 0xfa1f0063;         (* arm_SBCS X3 X3 XZR *)
  w 0x9a883084;         (* arm_CSEL X4 X4 X8 Condition_CC *)
  w 0x9a8930a5;         (* arm_CSEL X5 X5 X9 Condition_CC *)
  w 0x9a8a30c6;         (* arm_CSEL X6 X6 X10 Condition_CC *)
  w 0x9a8b30e7;         (* arm_CSEL X7 X7 X11 Condition_CC *)
  w 0xa90417e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&64))) *)
  w 0xa9051fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&80))) *)
  w 0x3dc00bf4;         (* arm_LDR Q20 SP (Immediate_Offset (word 32)) *)
  w 0xa9404687;         (* arm_LDP X7 X17 X20 (Immediate_Offset (iword (&0))) *)
  w 0x3dc00280;         (* arm_LDR Q0 X20 (Immediate_Offset (word 0)) *)
  w 0xa9422be6;         (* arm_LDP X6 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9413e8b;         (* arm_LDP X11 X15 X20 (Immediate_Offset (iword (&16))) *)
  w 0x4ea00a90;         (* arm_REV64_VEC Q16 Q20 32 *)
  w 0xeb1100e4;         (* arm_SUBS X4 X7 X17 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xda84248d;         (* arm_CNEG X13 X4 Condition_CC *)
  w 0x4ea09e10;         (* arm_MUL_VEC Q16 Q16 Q0 32 128 *)
  w 0x9bca7e2c;         (* arm_UMULH X12 X17 X10 *)
  w 0x4e801a9c;         (* arm_UZP1 Q28 Q20 Q0 32 *)
  w 0xeb07016e;         (* arm_SUBS X14 X11 X7 *)
  w 0x3dc00ff4;         (* arm_LDR Q20 SP (Immediate_Offset (word 48)) *)
  w 0xfa1101e5;         (* arm_SBCS X5 X15 X17 *)
  w 0xda1f03f1;         (* arm_NGC X17 XZR *)
  w 0xeb0f0168;         (* arm_SUBS X8 X11 X15 *)
  w 0x6ea02a1b;         (* arm_UADDLP Q27 Q16 32 *)
  w 0x9bc67ce4;         (* arm_UMULH X4 X7 X6 *)
  w 0x4e801815;         (* arm_UZP1 Q21 Q0 Q0 32 *)
  w 0xda88250b;         (* arm_CNEG X11 X8 Condition_CC *)
  w 0x4f605771;         (* arm_SHL_VEC Q17 Q27 32 64 128 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xeb060149;         (* arm_SUBS X9 X10 X6 *)
  w 0xca1101c7;         (* arm_EOR X7 X14 X17 *)
  w 0x2ebc82b1;         (* arm_UMLAL_VEC Q17 Q21 Q28 32 *)
  w 0xda892528;         (* arm_CNEG X8 X9 Condition_CC *)
  w 0xda832069;         (* arm_CINV X9 X3 Condition_CC *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x3dc0069c;         (* arm_LDR Q28 X20 (Immediate_Offset (word 16)) *)
  w 0xba1f00ee;         (* arm_ADCS X14 X7 XZR *)
  w 0x9b087da7;         (* arm_MUL X7 X13 X8 *)
  w 0xca1100a1;         (* arm_EOR X1 X5 X17 *)
  w 0xba1f0025;         (* arm_ADCS X5 X1 XZR *)
  w 0x0ea12a81;         (* arm_XTN Q1 Q20 32 *)
  w 0x4e083e21;         (* arm_UMOV X1 Q17 0 8 *)
  w 0x4e183e23;         (* arm_UMOV X3 Q17 1 8 *)
  w 0x4e945a90;         (* arm_UZP2 Q16 Q20 Q20 32 *)
  w 0x9bc87db0;         (* arm_UMULH X16 X13 X8 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xab030028;         (* arm_ADDS X8 X1 X3 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x0ea12b80;         (* arm_XTN Q0 Q28 32 *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xab080088;         (* arm_ADDS X8 X4 X8 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xa9430be7;         (* arm_LDP X7 X2 SP (Immediate_Offset (iword (&48))) *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0xca09020d;         (* arm_EOR X13 X16 X9 *)
  w 0xba0d0070;         (* arm_ADCS X16 X3 X13 *)
  w 0xd3607c23;         (* arm_LSL X3 X1 32 *)
  w 0x9a09018d;         (* arm_ADC X13 X12 X9 *)
  w 0xeb0700cc;         (* arm_SUBS X12 X6 X7 *)
  w 0xfa020149;         (* arm_SBCS X9 X10 X2 *)
  w 0xd360fc2a;         (* arm_LSR X10 X1 32 *)
  w 0xda1f03e4;         (* arm_NGC X4 XZR *)
  w 0xeb070046;         (* arm_SUBS X6 X2 X7 *)
  w 0xda8f21e2;         (* arm_CINV X2 X15 Condition_CC *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xeb030027;         (* arm_SUBS X7 X1 X3 *)
  w 0xca040129;         (* arm_EOR X9 X9 X4 *)
  w 0xda0a0021;         (* arm_SBC X1 X1 X10 *)
  w 0xab03010f;         (* arm_ADDS X15 X8 X3 *)
  w 0xba0a0203;         (* arm_ADCS X3 X16 X10 *)
  w 0x9b067d70;         (* arm_MUL X16 X11 X6 *)
  w 0xba0701a8;         (* arm_ADCS X8 X13 X7 *)
  w 0xca04018d;         (* arm_EOR X13 X12 X4 *)
  w 0x9a1f002a;         (* arm_ADC X10 X1 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0xba1f01ab;         (* arm_ADCS X11 X13 XZR *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xd3607ded;         (* arm_LSL X13 X15 32 *)
  w 0xeb0d01ec;         (* arm_SUBS X12 X15 X13 *)
  w 0xd360fde7;         (* arm_LSR X7 X15 32 *)
  w 0xda0701ef;         (* arm_SBC X15 X15 X7 *)
  w 0xab0d0074;         (* arm_ADDS X20 X3 X13 *)
  w 0xba070119;         (* arm_ADCS X25 X8 X7 *)
  w 0x9bcb7dc8;         (* arm_UMULH X8 X14 X11 *)
  w 0x2ea1c015;         (* arm_UMULL_VEC Q21 Q0 Q1 32 *)
  w 0xba0c015a;         (* arm_ADCS X26 X10 X12 *)
  w 0x2eb0c003;         (* arm_UMULL_VEC Q3 Q0 Q16 32 *)
  w 0x9a1f01fb;         (* arm_ADC X27 X15 XZR *)
  w 0x4ea00a98;         (* arm_REV64_VEC Q24 Q20 32 *)
  w 0x6f00e5e2;         (* arm_MOVI Q2 (word 4294967295) *)
  w 0x9b0b7dca;         (* arm_MUL X10 X14 X11 *)
  w 0x4ebc9f04;         (* arm_MUL_VEC Q4 Q24 Q28 32 128 *)
  w 0xeb0501cd;         (* arm_SUBS X13 X14 X5 *)
  w 0x4e9c5b93;         (* arm_UZP2 Q19 Q28 Q28 32 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0x6f6016a3;         (* arm_USRA_VEC Q3 Q21 32 64 128 *)
  w 0x9b017ca7;         (* arm_MUL X7 X5 X1 *)
  w 0x2eb0c275;         (* arm_UMULL_VEC Q21 Q19 Q16 32 *)
  w 0xda8d25ad;         (* arm_CNEG X13 X13 Condition_CC *)
  w 0x6ea02885;         (* arm_UADDLP Q5 Q4 32 *)
  w 0xeb0b002b;         (* arm_SUBS X11 X1 X11 *)
  w 0x4e221c70;         (* arm_AND_VEC Q16 Q3 Q2 128 *)
  w 0x9bc17ca5;         (* arm_UMULH X5 X5 X1 *)
  w 0x4f6054b8;         (* arm_SHL_VEC Q24 Q5 32 64 128 *)
  w 0xda8b256b;         (* arm_CNEG X11 X11 Condition_CC *)
  w 0x2ea18270;         (* arm_UMLAL_VEC Q16 Q19 Q1 32 *)
  w 0xda8f21ec;         (* arm_CINV X12 X15 Condition_CC *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0xab07014f;         (* arm_ADDS X15 X10 X7 *)
  w 0x9b0b7dae;         (* arm_MUL X14 X13 X11 *)
  w 0xca0200c1;         (* arm_EOR X1 X6 X2 *)
  w 0xba050106;         (* arm_ADCS X6 X8 X5 *)
  w 0x6f601475;         (* arm_USRA_VEC Q21 Q3 32 64 128 *)
  w 0xba1f00a9;         (* arm_ADCS X9 X5 XZR *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab0f010f;         (* arm_ADDS X15 X8 X15 *)
  w 0xba0600e7;         (* arm_ADCS X7 X7 X6 *)
  w 0xca0c01c8;         (* arm_EOR X8 X14 X12 *)
  w 0x6f601615;         (* arm_USRA_VEC Q21 Q16 32 64 128 *)
  w 0xba1f012d;         (* arm_ADCS X13 X9 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0x4e183f09;         (* arm_UMOV X9 Q24 1 8 *)
  w 0xba0801ee;         (* arm_ADCS X14 X15 X8 *)
  w 0xca0c0166;         (* arm_EOR X6 X11 X12 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x4e083f05;         (* arm_UMOV X5 Q24 0 8 *)
  w 0x4e183eab;         (* arm_UMOV X11 Q21 1 8 *)
  w 0x4e083ea7;         (* arm_UMOV X7 Q21 0 8 *)
  w 0x9a0c01a3;         (* arm_ADC X3 X13 X12 *)
  w 0xab0900ac;         (* arm_ADDS X12 X5 X9 *)
  w 0xba0b00ed;         (* arm_ADCS X13 X7 X11 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xab0c00ec;         (* arm_ADDS X12 X7 X12 *)
  w 0xca020210;         (* arm_EOR X16 X16 X2 *)
  w 0xba0d0127;         (* arm_ADCS X7 X9 X13 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba100190;         (* arm_ADCS X16 X12 X16 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0x9a020162;         (* arm_ADC X2 X11 X2 *)
  w 0xab1400a7;         (* arm_ADDS X7 X5 X20 *)
  w 0xba19020f;         (* arm_ADCS X15 X16 X25 *)
  w 0xca040225;         (* arm_EOR X5 X17 X4 *)
  w 0xba1a0029;         (* arm_ADCS X9 X1 X26 *)
  w 0xca050141;         (* arm_EOR X1 X10 X5 *)
  w 0xba1b0050;         (* arm_ADCS X16 X2 X27 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca0501cd;         (* arm_EOR X13 X14 X5 *)
  w 0xba07002e;         (* arm_ADCS X14 X1 X7 *)
  w 0xca0500c1;         (* arm_EOR X1 X6 X5 *)
  w 0xba0f01a6;         (* arm_ADCS X6 X13 X15 *)
  w 0xba09002a;         (* arm_ADCS X10 X1 X9 *)
  w 0xca050064;         (* arm_EOR X4 X3 X5 *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xba100088;         (* arm_ADCS X8 X4 X16 *)
  w 0xd360fdcd;         (* arm_LSR X13 X14 32 *)
  w 0xba050051;         (* arm_ADCS X17 X2 X5 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x9a1f00a4;         (* arm_ADC X4 X5 XZR *)
  w 0xab07014c;         (* arm_ADDS X12 X10 X7 *)
  w 0xba0f0107;         (* arm_ADCS X7 X8 X15 *)
  w 0xba090225;         (* arm_ADCS X5 X17 X9 *)
  w 0xba100169;         (* arm_ADCS X9 X11 X16 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x9a02008a;         (* arm_ADC X10 X4 X2 *)
  w 0xeb0b01d1;         (* arm_SUBS X17 X14 X11 *)
  w 0xda0d01c4;         (* arm_SBC X4 X14 X13 *)
  w 0xab0b00cb;         (* arm_ADDS X11 X6 X11 *)
  w 0xba0d018c;         (* arm_ADCS X12 X12 X13 *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xba1100f1;         (* arm_ADCS X17 X7 X17 *)
  w 0xd360fd67;         (* arm_LSR X7 X11 32 *)
  w 0x9a1f008d;         (* arm_ADC X13 X4 XZR *)
  w 0xeb0f0164;         (* arm_SUBS X4 X11 X15 *)
  w 0xda07016b;         (* arm_SBC X11 X11 X7 *)
  w 0xab0f0188;         (* arm_ADDS X8 X12 X15 *)
  w 0xba07022f;         (* arm_ADCS X15 X17 X7 *)
  w 0xba0401a4;         (* arm_ADCS X4 X13 X4 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0400a7;         (* arm_ADDS X7 X5 X4 *)
  w 0xba0b0131;         (* arm_ADCS X17 X9 X11 *)
  w 0x9a1f014d;         (* arm_ADC X13 X10 XZR *)
  w 0x910005ac;         (* arm_ADD X12 X13 (rvalue (word 1)) *)
  w 0xcb0c03eb;         (* arm_NEG X11 X12 *)
  w 0xd3607d84;         (* arm_LSL X4 X12 32 *)
  w 0xab040231;         (* arm_ADDS X17 X17 X4 *)
  w 0xd1000484;         (* arm_SUB X4 X4 (rvalue (word 1)) *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb0b010b;         (* arm_SUBS X11 X8 X11 *)
  w 0xfa0401e4;         (* arm_SBCS X4 X15 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa0c0231;         (* arm_SBCS X17 X17 X12 *)
  w 0xfa0c01ad;         (* arm_SBCS X13 X13 X12 *)
  w 0xb26083ec;         (* arm_MOV X12 (rvalue (word 18446744069414584321)) *)
  w 0xab0d0174;         (* arm_ADDS X20 X11 X13 *)
  w 0x8a0d0021;         (* arm_AND X1 X1 X13 *)
  w 0xba010099;         (* arm_ADCS X25 X4 X1 *)
  w 0x8a0d0181;         (* arm_AND X1 X12 X13 *)
  w 0xa90867f4;         (* arm_STP X20 X25 SP (Immediate_Offset (iword (&128))) *)
  w 0xba1f00e4;         (* arm_ADCS X4 X7 XZR *)
  w 0x9a010221;         (* arm_ADC X1 X17 X1 *)
  w 0xa90907e4;         (* arm_STP X4 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0x3dc01bf3;         (* arm_LDR Q19 SP (Immediate_Offset (word 96)) *)
  w 0x3dc01ff7;         (* arm_LDR Q23 SP (Immediate_Offset (word 112)) *)
  w 0x3dc01be0;         (* arm_LDR Q0 SP (Immediate_Offset (word 96)) *)
  w 0x4e935a7d;         (* arm_UZP2 Q29 Q19 Q19 32 *)
  w 0x0ea12a64;         (* arm_XTN Q4 Q19 32 *)
  w 0x9bd67ea8;         (* arm_UMULH X8 X21 X22 *)
  w 0x4ea00af4;         (* arm_REV64_VEC Q20 Q23 32 *)
  w 0x2eb3c270;         (* arm_UMULL_VEC Q16 Q19 Q19 32 *)
  w 0x2ea4c3a1;         (* arm_UMULL_VEC Q1 Q29 Q4 32 *)
  w 0x4ea09e94;         (* arm_MUL_VEC Q20 Q20 Q0 32 128 *)
  w 0xeb1602ae;         (* arm_SUBS X14 X21 X22 *)
  w 0x9bd77eaf;         (* arm_UMULH X15 X21 X23 *)
  w 0x4e183e10;         (* arm_UMOV X16 Q16 1 8 *)
  w 0x6eb3c264;         (* arm_UMULL2_VEC Q4 Q19 Q19 32 *)
  w 0x4e083e04;         (* arm_UMOV X4 Q16 0 8 *)
  w 0x4e801af1;         (* arm_UZP1 Q17 Q23 Q0 32 *)
  w 0x6ea02a93;         (* arm_UADDLP Q19 Q20 32 *)
  w 0xd37ffd07;         (* arm_LSR X7 X8 63 *)
  w 0x9b167eab;         (* arm_MUL X11 X21 X22 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xda8e25c6;         (* arm_CNEG X6 X14 Condition_CC *)
  w 0x4e183c83;         (* arm_UMOV X3 Q4 1 8 *)
  w 0x4e083c8e;         (* arm_UMOV X14 Q4 0 8 *)
  w 0xeb170302;         (* arm_SUBS X2 X24 X23 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0xda822451;         (* arm_CNEG X17 X2 Condition_CC *)
  w 0xda8520a2;         (* arm_CINV X2 X5 Condition_CC *)
  w 0xab0c8485;         (* arm_ADDS X5 X4 (Shiftedreg X12 LSL 33) *)
  w 0x93cbfd04;         (* arm_EXTR X4 X8 X11 63 *)
  w 0xd35ffd88;         (* arm_LSR X8 X12 31 *)
  w 0x4e801814;         (* arm_UZP1 Q20 Q0 Q0 32 *)
  w 0x4f605673;         (* arm_SHL_VEC Q19 Q19 32 64 128 *)
  w 0x9a080210;         (* arm_ADC X16 X16 X8 *)
  w 0xab0985c8;         (* arm_ADDS X8 X14 (Shiftedreg X9 LSL 33) *)
  w 0xd35ffd2e;         (* arm_LSR X14 X9 31 *)
  w 0xd3607ca9;         (* arm_LSL X9 X5 32 *)
  w 0x2eb18293;         (* arm_UMLAL_VEC Q19 Q20 Q17 32 *)
  w 0x9a0e006e;         (* arm_ADC X14 X3 X14 *)
  w 0xab0b0610;         (* arm_ADDS X16 X16 (Shiftedreg X11 LSL 1) *)
  w 0xd360fca3;         (* arm_LSR X3 X5 32 *)
  w 0x9bd17ccc;         (* arm_UMULH X12 X6 X17 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9a0701cb;         (* arm_ADC X11 X14 X7 *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda0300a5;         (* arm_SBC X5 X5 X3 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x4e083e6e;         (* arm_UMOV X14 Q19 0 8 *)
  w 0x9b117cd1;         (* arm_MUL X17 X6 X17 *)
  w 0xba030083;         (* arm_ADCS X3 X4 X3 *)
  w 0xd3607e07;         (* arm_LSL X7 X16 32 *)
  w 0x9bd87ecd;         (* arm_UMULH X13 X22 X24 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0xd360fe08;         (* arm_LSR X8 X16 32 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb070209;         (* arm_SUBS X9 X16 X7 *)
  w 0xda080210;         (* arm_SBC X16 X16 X8 *)
  w 0xab070067;         (* arm_ADDS X7 X3 X7 *)
  w 0x4e183e63;         (* arm_UMOV X3 Q19 1 8 *)
  w 0xba080166;         (* arm_ADCS X6 X11 X8 *)
  w 0x9bd87eeb;         (* arm_UMULH X11 X23 X24 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xca020188;         (* arm_EOR X8 X12 X2 *)
  w 0x9a1f0209;         (* arm_ADC X9 X16 XZR *)
  w 0xab0f01d0;         (* arm_ADDS X16 X14 X15 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab03020c;         (* arm_ADDS X12 X16 X3 *)
  w 0xca020230;         (* arm_EOR X16 X17 X2 *)
  w 0x9b187ee4;         (* arm_MUL X4 X23 X24 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0x9a1f0223;         (* arm_ADC X3 X17 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x9b187f11;         (* arm_MUL X17 X24 X24 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0801f0;         (* arm_ADCS X16 X15 X8 *)
  w 0x9bd87f0a;         (* arm_UMULH X10 X24 X24 *)
  w 0x9a020062;         (* arm_ADC X2 X3 X2 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba020042;         (* arm_ADCS X2 X2 X2 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab0701ce;         (* arm_ADDS X14 X14 X7 *)
  w 0x9b177ee3;         (* arm_MUL X3 X23 X23 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xd360fdc7;         (* arm_LSR X7 X14 32 *)
  w 0xba050210;         (* arm_ADCS X16 X16 X5 *)
  w 0xd3607dc5;         (* arm_LSL X5 X14 32 *)
  w 0x9bd77eed;         (* arm_UMULH X13 X23 X23 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab040088;         (* arm_ADDS X8 X4 X4 *)
  w 0xba0b0161;         (* arm_ADCS X1 X11 X11 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb0501c9;         (* arm_SUBS X9 X14 X5 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xab05018c;         (* arm_ADDS X12 X12 X5 *)
  w 0xba070210;         (* arm_ADCS X16 X16 X7 *)
  w 0xd3607d85;         (* arm_LSL X5 X12 32 *)
  w 0xd360fd87;         (* arm_LSR X7 X12 32 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xeb050189;         (* arm_SUBS X9 X12 X5 *)
  w 0xda07018c;         (* arm_SBC X12 X12 X7 *)
  w 0xab050210;         (* arm_ADDS X16 X16 X5 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab030210;         (* arm_ADDS X16 X16 X3 *)
  w 0xba0d0042;         (* arm_ADCS X2 X2 X13 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab080042;         (* arm_ADDS X2 X2 X8 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xb1000603;         (* arm_ADDS X3 X16 (rvalue (word 1)) *)
  w 0xfa060045;         (* arm_SBCS X5 X2 X6 *)
  w 0xfa1f01c8;         (* arm_SBCS X8 X14 XZR *)
  w 0xfa0b018b;         (* arm_SBCS X11 X12 X11 *)
  w 0xfa1f01ff;         (* arm_SBCS XZR X15 XZR *)
  w 0x9a902075;         (* arm_CSEL X21 X3 X16 Condition_CS *)
  w 0x9a8e2116;         (* arm_CSEL X22 X8 X14 Condition_CS *)
  w 0x9a8c2177;         (* arm_CSEL X23 X11 X12 Condition_CS *)
  w 0x9a8220b8;         (* arm_CSEL X24 X5 X2 Condition_CS *)
  w 0x3dc013f3;         (* arm_LDR Q19 SP (Immediate_Offset (word 64)) *)
  w 0xa94437e9;         (* arm_LDP X9 X13 SP (Immediate_Offset (iword (&64))) *)
  w 0x3dc017f7;         (* arm_LDR Q23 SP (Immediate_Offset (word 80)) *)
  w 0x3dc013e0;         (* arm_LDR Q0 SP (Immediate_Offset (word 64)) *)
  w 0xa9452be1;         (* arm_LDP X1 X10 SP (Immediate_Offset (iword (&80))) *)
  w 0x4e935a7d;         (* arm_UZP2 Q29 Q19 Q19 32 *)
  w 0x0ea12a64;         (* arm_XTN Q4 Q19 32 *)
  w 0x9bcd7d28;         (* arm_UMULH X8 X9 X13 *)
  w 0x4ea00af4;         (* arm_REV64_VEC Q20 Q23 32 *)
  w 0x2eb3c270;         (* arm_UMULL_VEC Q16 Q19 Q19 32 *)
  w 0x2ea4c3a1;         (* arm_UMULL_VEC Q1 Q29 Q4 32 *)
  w 0x4ea09e94;         (* arm_MUL_VEC Q20 Q20 Q0 32 128 *)
  w 0xeb0d012e;         (* arm_SUBS X14 X9 X13 *)
  w 0x9bc17d2f;         (* arm_UMULH X15 X9 X1 *)
  w 0x4e183e10;         (* arm_UMOV X16 Q16 1 8 *)
  w 0x6eb3c264;         (* arm_UMULL2_VEC Q4 Q19 Q19 32 *)
  w 0x4e083e04;         (* arm_UMOV X4 Q16 0 8 *)
  w 0x4e801af1;         (* arm_UZP1 Q17 Q23 Q0 32 *)
  w 0x6ea02a93;         (* arm_UADDLP Q19 Q20 32 *)
  w 0xd37ffd07;         (* arm_LSR X7 X8 63 *)
  w 0x9b0d7d2b;         (* arm_MUL X11 X9 X13 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xda8e25c6;         (* arm_CNEG X6 X14 Condition_CC *)
  w 0x4e183c83;         (* arm_UMOV X3 Q4 1 8 *)
  w 0x4e083c8e;         (* arm_UMOV X14 Q4 0 8 *)
  w 0xeb010142;         (* arm_SUBS X2 X10 X1 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0xda822451;         (* arm_CNEG X17 X2 Condition_CC *)
  w 0xda8520a2;         (* arm_CINV X2 X5 Condition_CC *)
  w 0xab0c8485;         (* arm_ADDS X5 X4 (Shiftedreg X12 LSL 33) *)
  w 0x93cbfd04;         (* arm_EXTR X4 X8 X11 63 *)
  w 0xd35ffd88;         (* arm_LSR X8 X12 31 *)
  w 0x4e801814;         (* arm_UZP1 Q20 Q0 Q0 32 *)
  w 0x4f605673;         (* arm_SHL_VEC Q19 Q19 32 64 128 *)
  w 0x9a080210;         (* arm_ADC X16 X16 X8 *)
  w 0xab0985c8;         (* arm_ADDS X8 X14 (Shiftedreg X9 LSL 33) *)
  w 0xd35ffd2e;         (* arm_LSR X14 X9 31 *)
  w 0xd3607ca9;         (* arm_LSL X9 X5 32 *)
  w 0x2eb18293;         (* arm_UMLAL_VEC Q19 Q20 Q17 32 *)
  w 0x9a0e006e;         (* arm_ADC X14 X3 X14 *)
  w 0xab0b0610;         (* arm_ADDS X16 X16 (Shiftedreg X11 LSL 1) *)
  w 0xd360fca3;         (* arm_LSR X3 X5 32 *)
  w 0x9bd17ccc;         (* arm_UMULH X12 X6 X17 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9a0701cb;         (* arm_ADC X11 X14 X7 *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda0300a5;         (* arm_SBC X5 X5 X3 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x4e083e6e;         (* arm_UMOV X14 Q19 0 8 *)
  w 0x9b117cd1;         (* arm_MUL X17 X6 X17 *)
  w 0xba030083;         (* arm_ADCS X3 X4 X3 *)
  w 0xd3607e07;         (* arm_LSL X7 X16 32 *)
  w 0x9bca7dad;         (* arm_UMULH X13 X13 X10 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0xd360fe08;         (* arm_LSR X8 X16 32 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb070209;         (* arm_SUBS X9 X16 X7 *)
  w 0xda080210;         (* arm_SBC X16 X16 X8 *)
  w 0xab070067;         (* arm_ADDS X7 X3 X7 *)
  w 0x4e183e63;         (* arm_UMOV X3 Q19 1 8 *)
  w 0xba080166;         (* arm_ADCS X6 X11 X8 *)
  w 0x9bca7c2b;         (* arm_UMULH X11 X1 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xca020188;         (* arm_EOR X8 X12 X2 *)
  w 0x9a1f0209;         (* arm_ADC X9 X16 XZR *)
  w 0xab0f01d0;         (* arm_ADDS X16 X14 X15 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab03020c;         (* arm_ADDS X12 X16 X3 *)
  w 0xca020230;         (* arm_EOR X16 X17 X2 *)
  w 0x9b0a7c24;         (* arm_MUL X4 X1 X10 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0x9a1f0223;         (* arm_ADC X3 X17 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x9b0a7d51;         (* arm_MUL X17 X10 X10 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0801f0;         (* arm_ADCS X16 X15 X8 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9a020062;         (* arm_ADC X2 X3 X2 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba020042;         (* arm_ADCS X2 X2 X2 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab0701ce;         (* arm_ADDS X14 X14 X7 *)
  w 0x9b017c23;         (* arm_MUL X3 X1 X1 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xd360fdc7;         (* arm_LSR X7 X14 32 *)
  w 0xba050210;         (* arm_ADCS X16 X16 X5 *)
  w 0xd3607dc5;         (* arm_LSL X5 X14 32 *)
  w 0x9bc17c2d;         (* arm_UMULH X13 X1 X1 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab040088;         (* arm_ADDS X8 X4 X4 *)
  w 0xba0b0161;         (* arm_ADCS X1 X11 X11 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb0501c9;         (* arm_SUBS X9 X14 X5 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xab05018c;         (* arm_ADDS X12 X12 X5 *)
  w 0xba070210;         (* arm_ADCS X16 X16 X7 *)
  w 0xd3607d85;         (* arm_LSL X5 X12 32 *)
  w 0xd360fd87;         (* arm_LSR X7 X12 32 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xeb050189;         (* arm_SUBS X9 X12 X5 *)
  w 0xda07018c;         (* arm_SBC X12 X12 X7 *)
  w 0xab050210;         (* arm_ADDS X16 X16 X5 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab030210;         (* arm_ADDS X16 X16 X3 *)
  w 0xba0d0042;         (* arm_ADCS X2 X2 X13 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab080042;         (* arm_ADDS X2 X2 X8 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xb1000603;         (* arm_ADDS X3 X16 (rvalue (word 1)) *)
  w 0xfa060045;         (* arm_SBCS X5 X2 X6 *)
  w 0xfa1f01c8;         (* arm_SBCS X8 X14 XZR *)
  w 0xfa0b018b;         (* arm_SBCS X11 X12 X11 *)
  w 0xfa1f01ff;         (* arm_SBCS XZR X15 XZR *)
  w 0x9a90206d;         (* arm_CSEL X13 X3 X16 Condition_CS *)
  w 0x9a8e210e;         (* arm_CSEL X14 X8 X14 Condition_CS *)
  w 0x9a8c216f;         (* arm_CSEL X15 X11 X12 Condition_CS *)
  w 0x9a8220ba;         (* arm_CSEL X26 X5 X2 Condition_CS *)
  w 0xd2800121;         (* arm_MOV X1 (rvalue (word 9)) *)
  w 0x92800002;         (* arm_MOVN X2 (word 0) 0 *)
  w 0xeb150049;         (* arm_SUBS X9 X2 X21 *)
  w 0xb2407fe2;         (* arm_MOV X2 (rvalue (word 4294967295)) *)
  w 0xfa18004a;         (* arm_SBCS X10 X2 X24 *)
  w 0xfa1603eb;         (* arm_NGCS X11 X22 *)
  w 0xb26083e2;         (* arm_MOV X2 (rvalue (word 18446744069414584321)) *)
  w 0xda17004c;         (* arm_SBC X12 X2 X23 *)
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
  w 0x9b017e88;         (* arm_MUL X8 X20 X1 *)
  w 0x9bc17e89;         (* arm_UMULH X9 X20 X1 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9b017f28;         (* arm_MUL X8 X25 X1 *)
  w 0x9bc17f2a;         (* arm_UMULH X10 X25 X1 *)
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
  w 0x910004e8;         (* arm_ADD X8 X7 (rvalue (word 1)) *)
  w 0xd3607d0a;         (* arm_LSL X10 X8 32 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xcb0803e9;         (* arm_NEG X9 X8 *)
  w 0xd100054a;         (* arm_SUB X10 X10 (rvalue (word 1)) *)
  w 0xeb090063;         (* arm_SUBS X3 X3 X9 *)
  w 0xfa0a0084;         (* arm_SBCS X4 X4 X10 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa0800c6;         (* arm_SBCS X6 X6 X8 *)
  w 0xda0800e8;         (* arm_SBC X8 X7 X8 *)
  w 0xab080074;         (* arm_ADDS X20 X3 X8 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0xba090095;         (* arm_ADCS X21 X4 X9 *)
  w 0xba1f00b6;         (* arm_ADCS X22 X5 XZR *)
  w 0xcb0903ea;         (* arm_NEG X10 X9 *)
  w 0x9a0a00d7;         (* arm_ADC X23 X6 X10 *)
  w 0xa90a57f4;         (* arm_STP X20 X21 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b5ff6;         (* arm_STP X22 X23 SP (Immediate_Offset (iword (&176))) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0401a5;         (* arm_SUBS X5 X13 X4 *)
  w 0xfa030346;         (* arm_SBCS X6 X26 X3 *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0401c7;         (* arm_SBCS X7 X14 X4 *)
  w 0xfa0301e8;         (* arm_SBCS X8 X15 X3 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xab0300a5;         (* arm_ADDS X5 X5 X3 *)
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90523e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&80))) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x3dc00bf3;         (* arm_LDR Q19 SP (Immediate_Offset (word 32)) *)
  w 0xa94237e9;         (* arm_LDP X9 X13 SP (Immediate_Offset (iword (&32))) *)
  w 0x3dc00ff7;         (* arm_LDR Q23 SP (Immediate_Offset (word 48)) *)
  w 0x3dc00be0;         (* arm_LDR Q0 SP (Immediate_Offset (word 32)) *)
  w 0xa9432be1;         (* arm_LDP X1 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0x4e935a7d;         (* arm_UZP2 Q29 Q19 Q19 32 *)
  w 0x0ea12a64;         (* arm_XTN Q4 Q19 32 *)
  w 0x9bcd7d28;         (* arm_UMULH X8 X9 X13 *)
  w 0x4ea00af4;         (* arm_REV64_VEC Q20 Q23 32 *)
  w 0x2eb3c270;         (* arm_UMULL_VEC Q16 Q19 Q19 32 *)
  w 0x2ea4c3a1;         (* arm_UMULL_VEC Q1 Q29 Q4 32 *)
  w 0x4ea09e94;         (* arm_MUL_VEC Q20 Q20 Q0 32 128 *)
  w 0xeb0d012e;         (* arm_SUBS X14 X9 X13 *)
  w 0x9bc17d2f;         (* arm_UMULH X15 X9 X1 *)
  w 0x4e183e10;         (* arm_UMOV X16 Q16 1 8 *)
  w 0x6eb3c264;         (* arm_UMULL2_VEC Q4 Q19 Q19 32 *)
  w 0x4e083e04;         (* arm_UMOV X4 Q16 0 8 *)
  w 0x4e801af1;         (* arm_UZP1 Q17 Q23 Q0 32 *)
  w 0x6ea02a93;         (* arm_UADDLP Q19 Q20 32 *)
  w 0xd37ffd07;         (* arm_LSR X7 X8 63 *)
  w 0x9b0d7d2b;         (* arm_MUL X11 X9 X13 *)
  w 0x4e083c2c;         (* arm_UMOV X12 Q1 0 8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xda8e25c6;         (* arm_CNEG X6 X14 Condition_CC *)
  w 0x4e183c83;         (* arm_UMOV X3 Q4 1 8 *)
  w 0x4e083c8e;         (* arm_UMOV X14 Q4 0 8 *)
  w 0xeb010142;         (* arm_SUBS X2 X10 X1 *)
  w 0x4e183c29;         (* arm_UMOV X9 Q1 1 8 *)
  w 0xda822451;         (* arm_CNEG X17 X2 Condition_CC *)
  w 0xda8520a2;         (* arm_CINV X2 X5 Condition_CC *)
  w 0xab0c8485;         (* arm_ADDS X5 X4 (Shiftedreg X12 LSL 33) *)
  w 0x93cbfd04;         (* arm_EXTR X4 X8 X11 63 *)
  w 0xd35ffd88;         (* arm_LSR X8 X12 31 *)
  w 0x4e801814;         (* arm_UZP1 Q20 Q0 Q0 32 *)
  w 0x4f605673;         (* arm_SHL_VEC Q19 Q19 32 64 128 *)
  w 0x9a080210;         (* arm_ADC X16 X16 X8 *)
  w 0xab0985c8;         (* arm_ADDS X8 X14 (Shiftedreg X9 LSL 33) *)
  w 0xd35ffd2e;         (* arm_LSR X14 X9 31 *)
  w 0xd3607ca9;         (* arm_LSL X9 X5 32 *)
  w 0x2eb18293;         (* arm_UMLAL_VEC Q19 Q20 Q17 32 *)
  w 0x9a0e006e;         (* arm_ADC X14 X3 X14 *)
  w 0xab0b0610;         (* arm_ADDS X16 X16 (Shiftedreg X11 LSL 1) *)
  w 0xd360fca3;         (* arm_LSR X3 X5 32 *)
  w 0x9bd17ccc;         (* arm_UMULH X12 X6 X17 *)
  w 0xba040104;         (* arm_ADCS X4 X8 X4 *)
  w 0x9a0701cb;         (* arm_ADC X11 X14 X7 *)
  w 0xeb0900a8;         (* arm_SUBS X8 X5 X9 *)
  w 0xda0300a5;         (* arm_SBC X5 X5 X3 *)
  w 0xab090210;         (* arm_ADDS X16 X16 X9 *)
  w 0x4e083e6e;         (* arm_UMOV X14 Q19 0 8 *)
  w 0x9b117cd1;         (* arm_MUL X17 X6 X17 *)
  w 0xba030083;         (* arm_ADCS X3 X4 X3 *)
  w 0xd3607e07;         (* arm_LSL X7 X16 32 *)
  w 0x9bca7dad;         (* arm_UMULH X13 X13 X10 *)
  w 0xba08016b;         (* arm_ADCS X11 X11 X8 *)
  w 0xd360fe08;         (* arm_LSR X8 X16 32 *)
  w 0x9a1f00a5;         (* arm_ADC X5 X5 XZR *)
  w 0xeb070209;         (* arm_SUBS X9 X16 X7 *)
  w 0xda080210;         (* arm_SBC X16 X16 X8 *)
  w 0xab070067;         (* arm_ADDS X7 X3 X7 *)
  w 0x4e183e63;         (* arm_UMOV X3 Q19 1 8 *)
  w 0xba080166;         (* arm_ADCS X6 X11 X8 *)
  w 0x9bca7c2b;         (* arm_UMULH X11 X1 X10 *)
  w 0xba0900a5;         (* arm_ADCS X5 X5 X9 *)
  w 0xca020188;         (* arm_EOR X8 X12 X2 *)
  w 0x9a1f0209;         (* arm_ADC X9 X16 XZR *)
  w 0xab0f01d0;         (* arm_ADDS X16 X14 X15 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab03020c;         (* arm_ADDS X12 X16 X3 *)
  w 0xca020230;         (* arm_EOR X16 X17 X2 *)
  w 0x9b0a7c24;         (* arm_MUL X4 X1 X10 *)
  w 0xba0d01ef;         (* arm_ADCS X15 X15 X13 *)
  w 0x9a1f01b1;         (* arm_ADC X17 X13 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0x9a1f0223;         (* arm_ADC X3 X17 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0x9b0a7d51;         (* arm_MUL X17 X10 X10 *)
  w 0xba10018c;         (* arm_ADCS X12 X12 X16 *)
  w 0xba0801f0;         (* arm_ADCS X16 X15 X8 *)
  w 0x9bca7d4a;         (* arm_UMULH X10 X10 X10 *)
  w 0x9a020062;         (* arm_ADC X2 X3 X2 *)
  w 0xab0e01ce;         (* arm_ADDS X14 X14 X14 *)
  w 0xba0c018c;         (* arm_ADCS X12 X12 X12 *)
  w 0xba100210;         (* arm_ADCS X16 X16 X16 *)
  w 0xba020042;         (* arm_ADCS X2 X2 X2 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab0701ce;         (* arm_ADDS X14 X14 X7 *)
  w 0x9b017c23;         (* arm_MUL X3 X1 X1 *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xd360fdc7;         (* arm_LSR X7 X14 32 *)
  w 0xba050210;         (* arm_ADCS X16 X16 X5 *)
  w 0xd3607dc5;         (* arm_LSL X5 X14 32 *)
  w 0x9bc17c2d;         (* arm_UMULH X13 X1 X1 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xb2407fe6;         (* arm_MOV X6 (rvalue (word 4294967295)) *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab040088;         (* arm_ADDS X8 X4 X4 *)
  w 0xba0b0161;         (* arm_ADCS X1 X11 X11 *)
  w 0xb26083eb;         (* arm_MOV X11 (rvalue (word 18446744069414584321)) *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xeb0501c9;         (* arm_SUBS X9 X14 X5 *)
  w 0xda0701ce;         (* arm_SBC X14 X14 X7 *)
  w 0xab05018c;         (* arm_ADDS X12 X12 X5 *)
  w 0xba070210;         (* arm_ADCS X16 X16 X7 *)
  w 0xd3607d85;         (* arm_LSL X5 X12 32 *)
  w 0xd360fd87;         (* arm_LSR X7 X12 32 *)
  w 0xba090042;         (* arm_ADCS X2 X2 X9 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xeb050189;         (* arm_SUBS X9 X12 X5 *)
  w 0xda07018c;         (* arm_SBC X12 X12 X7 *)
  w 0xab050210;         (* arm_ADDS X16 X16 X5 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba0901ce;         (* arm_ADCS X14 X14 X9 *)
  w 0xba0c01ec;         (* arm_ADCS X12 X15 X12 *)
  w 0x9a1f03ef;         (* arm_ADC X15 XZR XZR *)
  w 0xab030210;         (* arm_ADDS X16 X16 X3 *)
  w 0xba0d0042;         (* arm_ADCS X2 X2 X13 *)
  w 0xba1101ce;         (* arm_ADCS X14 X14 X17 *)
  w 0xba0a018c;         (* arm_ADCS X12 X12 X10 *)
  w 0x9a1f01ef;         (* arm_ADC X15 X15 XZR *)
  w 0xab080042;         (* arm_ADDS X2 X2 X8 *)
  w 0xba0101ce;         (* arm_ADCS X14 X14 X1 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xb1000603;         (* arm_ADDS X3 X16 (rvalue (word 1)) *)
  w 0xfa060045;         (* arm_SBCS X5 X2 X6 *)
  w 0xfa1f01c8;         (* arm_SBCS X8 X14 XZR *)
  w 0xfa0b018b;         (* arm_SBCS X11 X12 X11 *)
  w 0xfa1f01ff;         (* arm_SBCS XZR X15 XZR *)
  w 0x9a902078;         (* arm_CSEL X24 X3 X16 Condition_CS *)
  w 0x9a8e2119;         (* arm_CSEL X25 X8 X14 Condition_CS *)
  w 0x9a8c217a;         (* arm_CSEL X26 X11 X12 Condition_CS *)
  w 0x9a8220bb;         (* arm_CSEL X27 X5 X2 Condition_CS *)
  w 0xa9016819;         (* arm_STP X25 X26 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9006c18;         (* arm_STP X24 X27 X0 (Immediate_Offset (iword (&0))) *)
  w 0x3dc01bf4;         (* arm_LDR Q20 SP (Immediate_Offset (word 96)) *)
  w 0x3dc02be0;         (* arm_LDR Q0 SP (Immediate_Offset (word 160)) *)
  w 0xa9462be6;         (* arm_LDP X6 X10 SP (Immediate_Offset (iword (&96))) *)
  w 0x4ea00a90;         (* arm_REV64_VEC Q16 Q20 32 *)
  w 0xeb150284;         (* arm_SUBS X4 X20 X21 *)
  w 0xda9f23e3;         (* arm_CSETM X3 Condition_CC *)
  w 0xda84248d;         (* arm_CNEG X13 X4 Condition_CC *)
  w 0x4ea09e10;         (* arm_MUL_VEC Q16 Q16 Q0 32 128 *)
  w 0x9bca7eac;         (* arm_UMULH X12 X21 X10 *)
  w 0x4e801a9c;         (* arm_UZP1 Q28 Q20 Q0 32 *)
  w 0xeb1402ce;         (* arm_SUBS X14 X22 X20 *)
  w 0x3dc01ff4;         (* arm_LDR Q20 SP (Immediate_Offset (word 112)) *)
  w 0xfa1502e5;         (* arm_SBCS X5 X23 X21 *)
  w 0xda1f03f1;         (* arm_NGC X17 XZR *)
  w 0xeb1702c8;         (* arm_SUBS X8 X22 X23 *)
  w 0x6ea02a1b;         (* arm_UADDLP Q27 Q16 32 *)
  w 0x9bc67e84;         (* arm_UMULH X4 X20 X6 *)
  w 0x4e801815;         (* arm_UZP1 Q21 Q0 Q0 32 *)
  w 0xda88250b;         (* arm_CNEG X11 X8 Condition_CC *)
  w 0x4f605771;         (* arm_SHL_VEC Q17 Q27 32 64 128 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xeb060149;         (* arm_SUBS X9 X10 X6 *)
  w 0xca1101c7;         (* arm_EOR X7 X14 X17 *)
  w 0x2ebc82b1;         (* arm_UMLAL_VEC Q17 Q21 Q28 32 *)
  w 0xda892528;         (* arm_CNEG X8 X9 Condition_CC *)
  w 0xda832069;         (* arm_CINV X9 X3 Condition_CC *)
  w 0xb100063f;         (* arm_CMN X17 (rvalue (word 1)) *)
  w 0x3dc02ffc;         (* arm_LDR Q28 SP (Immediate_Offset (word 176)) *)
  w 0xba1f00ee;         (* arm_ADCS X14 X7 XZR *)
  w 0x9b087da7;         (* arm_MUL X7 X13 X8 *)
  w 0xca1100a1;         (* arm_EOR X1 X5 X17 *)
  w 0xba1f0025;         (* arm_ADCS X5 X1 XZR *)
  w 0x0ea12a81;         (* arm_XTN Q1 Q20 32 *)
  w 0x4e083e21;         (* arm_UMOV X1 Q17 0 8 *)
  w 0x4e183e23;         (* arm_UMOV X3 Q17 1 8 *)
  w 0x4e945a90;         (* arm_UZP2 Q16 Q20 Q20 32 *)
  w 0x9bc87db0;         (* arm_UMULH X16 X13 X8 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xab030028;         (* arm_ADDS X8 X1 X3 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x0ea12b80;         (* arm_XTN Q0 Q28 32 *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xab080088;         (* arm_ADDS X8 X4 X8 *)
  w 0xba070063;         (* arm_ADCS X3 X3 X7 *)
  w 0xa9470be7;         (* arm_LDP X7 X2 SP (Immediate_Offset (iword (&112))) *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xb100053f;         (* arm_CMN X9 (rvalue (word 1)) *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0xca09020d;         (* arm_EOR X13 X16 X9 *)
  w 0xba0d0070;         (* arm_ADCS X16 X3 X13 *)
  w 0xd3607c23;         (* arm_LSL X3 X1 32 *)
  w 0x9a09018d;         (* arm_ADC X13 X12 X9 *)
  w 0xeb0700cc;         (* arm_SUBS X12 X6 X7 *)
  w 0xfa020149;         (* arm_SBCS X9 X10 X2 *)
  w 0xd360fc2a;         (* arm_LSR X10 X1 32 *)
  w 0xda1f03e4;         (* arm_NGC X4 XZR *)
  w 0xeb070046;         (* arm_SUBS X6 X2 X7 *)
  w 0xda8f21e2;         (* arm_CINV X2 X15 Condition_CC *)
  w 0xda8624c6;         (* arm_CNEG X6 X6 Condition_CC *)
  w 0xeb030027;         (* arm_SUBS X7 X1 X3 *)
  w 0xca040129;         (* arm_EOR X9 X9 X4 *)
  w 0xda0a0021;         (* arm_SBC X1 X1 X10 *)
  w 0xab03010f;         (* arm_ADDS X15 X8 X3 *)
  w 0xba0a0203;         (* arm_ADCS X3 X16 X10 *)
  w 0x9b067d70;         (* arm_MUL X16 X11 X6 *)
  w 0xba0701a8;         (* arm_ADCS X8 X13 X7 *)
  w 0xca04018d;         (* arm_EOR X13 X12 X4 *)
  w 0x9a1f002a;         (* arm_ADC X10 X1 XZR *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0x9bc67d66;         (* arm_UMULH X6 X11 X6 *)
  w 0xba1f01ab;         (* arm_ADCS X11 X13 XZR *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xd3607ded;         (* arm_LSL X13 X15 32 *)
  w 0xeb0d01ec;         (* arm_SUBS X12 X15 X13 *)
  w 0xd360fde7;         (* arm_LSR X7 X15 32 *)
  w 0xda0701ef;         (* arm_SBC X15 X15 X7 *)
  w 0xab0d0074;         (* arm_ADDS X20 X3 X13 *)
  w 0xba070115;         (* arm_ADCS X21 X8 X7 *)
  w 0x9bcb7dc8;         (* arm_UMULH X8 X14 X11 *)
  w 0x2ea1c015;         (* arm_UMULL_VEC Q21 Q0 Q1 32 *)
  w 0xba0c0156;         (* arm_ADCS X22 X10 X12 *)
  w 0x2eb0c003;         (* arm_UMULL_VEC Q3 Q0 Q16 32 *)
  w 0x9a1f01f7;         (* arm_ADC X23 X15 XZR *)
  w 0x4ea00a98;         (* arm_REV64_VEC Q24 Q20 32 *)
  w 0x6f00e5e2;         (* arm_MOVI Q2 (word 4294967295) *)
  w 0x9b0b7dca;         (* arm_MUL X10 X14 X11 *)
  w 0x4ebc9f04;         (* arm_MUL_VEC Q4 Q24 Q28 32 128 *)
  w 0xeb0501cd;         (* arm_SUBS X13 X14 X5 *)
  w 0x4e9c5b93;         (* arm_UZP2 Q19 Q28 Q28 32 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0x6f6016a3;         (* arm_USRA_VEC Q3 Q21 32 64 128 *)
  w 0x9b017ca7;         (* arm_MUL X7 X5 X1 *)
  w 0x2eb0c275;         (* arm_UMULL_VEC Q21 Q19 Q16 32 *)
  w 0xda8d25ad;         (* arm_CNEG X13 X13 Condition_CC *)
  w 0x6ea02885;         (* arm_UADDLP Q5 Q4 32 *)
  w 0xeb0b002b;         (* arm_SUBS X11 X1 X11 *)
  w 0x4e221c70;         (* arm_AND_VEC Q16 Q3 Q2 128 *)
  w 0x9bc17ca5;         (* arm_UMULH X5 X5 X1 *)
  w 0x4f6054b8;         (* arm_SHL_VEC Q24 Q5 32 64 128 *)
  w 0xda8b256b;         (* arm_CNEG X11 X11 Condition_CC *)
  w 0x2ea18270;         (* arm_UMLAL_VEC Q16 Q19 Q1 32 *)
  w 0xda8f21ec;         (* arm_CINV X12 X15 Condition_CC *)
  w 0x2ea18018;         (* arm_UMLAL_VEC Q24 Q0 Q1 32 *)
  w 0xab07014f;         (* arm_ADDS X15 X10 X7 *)
  w 0x9b0b7dae;         (* arm_MUL X14 X13 X11 *)
  w 0xca0200c1;         (* arm_EOR X1 X6 X2 *)
  w 0xba050106;         (* arm_ADCS X6 X8 X5 *)
  w 0x6f601475;         (* arm_USRA_VEC Q21 Q3 32 64 128 *)
  w 0xba1f00a9;         (* arm_ADCS X9 X5 XZR *)
  w 0x9bcb7dab;         (* arm_UMULH X11 X13 X11 *)
  w 0xab0f010f;         (* arm_ADDS X15 X8 X15 *)
  w 0xba0600e7;         (* arm_ADCS X7 X7 X6 *)
  w 0xca0c01c8;         (* arm_EOR X8 X14 X12 *)
  w 0x6f601615;         (* arm_USRA_VEC Q21 Q16 32 64 128 *)
  w 0xba1f012d;         (* arm_ADCS X13 X9 XZR *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0x4e183f09;         (* arm_UMOV X9 Q24 1 8 *)
  w 0xba0801ee;         (* arm_ADCS X14 X15 X8 *)
  w 0xca0c0166;         (* arm_EOR X6 X11 X12 *)
  w 0xba0600e6;         (* arm_ADCS X6 X7 X6 *)
  w 0x4e083f05;         (* arm_UMOV X5 Q24 0 8 *)
  w 0x4e183eab;         (* arm_UMOV X11 Q21 1 8 *)
  w 0x4e083ea7;         (* arm_UMOV X7 Q21 0 8 *)
  w 0x9a0c01a3;         (* arm_ADC X3 X13 X12 *)
  w 0xab0900ac;         (* arm_ADDS X12 X5 X9 *)
  w 0xba0b00ed;         (* arm_ADCS X13 X7 X11 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xab0c00ec;         (* arm_ADDS X12 X7 X12 *)
  w 0xca020210;         (* arm_EOR X16 X16 X2 *)
  w 0xba0d0127;         (* arm_ADCS X7 X9 X13 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xb100045f;         (* arm_CMN X2 (rvalue (word 1)) *)
  w 0xba100190;         (* arm_ADCS X16 X12 X16 *)
  w 0xba0100e1;         (* arm_ADCS X1 X7 X1 *)
  w 0x9a020162;         (* arm_ADC X2 X11 X2 *)
  w 0xab1400a7;         (* arm_ADDS X7 X5 X20 *)
  w 0xba15020f;         (* arm_ADCS X15 X16 X21 *)
  w 0xca040225;         (* arm_EOR X5 X17 X4 *)
  w 0xba160029;         (* arm_ADCS X9 X1 X22 *)
  w 0xca050141;         (* arm_EOR X1 X10 X5 *)
  w 0xba170050;         (* arm_ADCS X16 X2 X23 *)
  w 0x9a1f03e2;         (* arm_ADC X2 XZR XZR *)
  w 0xb10004bf;         (* arm_CMN X5 (rvalue (word 1)) *)
  w 0xca0501cd;         (* arm_EOR X13 X14 X5 *)
  w 0xba07002e;         (* arm_ADCS X14 X1 X7 *)
  w 0xca0500c1;         (* arm_EOR X1 X6 X5 *)
  w 0xba0f01a6;         (* arm_ADCS X6 X13 X15 *)
  w 0xba09002a;         (* arm_ADCS X10 X1 X9 *)
  w 0xca050064;         (* arm_EOR X4 X3 X5 *)
  w 0xb2407fe1;         (* arm_MOV X1 (rvalue (word 4294967295)) *)
  w 0xba100088;         (* arm_ADCS X8 X4 X16 *)
  w 0xd360fdcd;         (* arm_LSR X13 X14 32 *)
  w 0xba050051;         (* arm_ADCS X17 X2 X5 *)
  w 0xba1f00ab;         (* arm_ADCS X11 X5 XZR *)
  w 0x9a1f00a4;         (* arm_ADC X4 X5 XZR *)
  w 0xab07014c;         (* arm_ADDS X12 X10 X7 *)
  w 0xba0f0107;         (* arm_ADCS X7 X8 X15 *)
  w 0xba090225;         (* arm_ADCS X5 X17 X9 *)
  w 0xba100169;         (* arm_ADCS X9 X11 X16 *)
  w 0xd3607dcb;         (* arm_LSL X11 X14 32 *)
  w 0x9a02008a;         (* arm_ADC X10 X4 X2 *)
  w 0xeb0b01d1;         (* arm_SUBS X17 X14 X11 *)
  w 0xda0d01c4;         (* arm_SBC X4 X14 X13 *)
  w 0xab0b00cb;         (* arm_ADDS X11 X6 X11 *)
  w 0xba0d018c;         (* arm_ADCS X12 X12 X13 *)
  w 0xd3607d6f;         (* arm_LSL X15 X11 32 *)
  w 0xba1100f1;         (* arm_ADCS X17 X7 X17 *)
  w 0xd360fd67;         (* arm_LSR X7 X11 32 *)
  w 0x9a1f008d;         (* arm_ADC X13 X4 XZR *)
  w 0xeb0f0164;         (* arm_SUBS X4 X11 X15 *)
  w 0xda07016b;         (* arm_SBC X11 X11 X7 *)
  w 0xab0f0188;         (* arm_ADDS X8 X12 X15 *)
  w 0xba07022f;         (* arm_ADCS X15 X17 X7 *)
  w 0xba0401a4;         (* arm_ADCS X4 X13 X4 *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0xab0400a7;         (* arm_ADDS X7 X5 X4 *)
  w 0xba0b0131;         (* arm_ADCS X17 X9 X11 *)
  w 0x9a1f014d;         (* arm_ADC X13 X10 XZR *)
  w 0x910005ac;         (* arm_ADD X12 X13 (rvalue (word 1)) *)
  w 0xcb0c03eb;         (* arm_NEG X11 X12 *)
  w 0xd3607d84;         (* arm_LSL X4 X12 32 *)
  w 0xab040231;         (* arm_ADDS X17 X17 X4 *)
  w 0xd1000484;         (* arm_SUB X4 X4 (rvalue (word 1)) *)
  w 0x9a1f01ad;         (* arm_ADC X13 X13 XZR *)
  w 0xeb0b010b;         (* arm_SUBS X11 X8 X11 *)
  w 0xfa0401e4;         (* arm_SBCS X4 X15 X4 *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa0c0231;         (* arm_SBCS X17 X17 X12 *)
  w 0xfa0c01ad;         (* arm_SBCS X13 X13 X12 *)
  w 0xb26083ec;         (* arm_MOV X12 (rvalue (word 18446744069414584321)) *)
  w 0xab0d016e;         (* arm_ADDS X14 X11 X13 *)
  w 0x8a0d0021;         (* arm_AND X1 X1 X13 *)
  w 0xba01008f;         (* arm_ADCS X15 X4 X1 *)
  w 0x8a0d0181;         (* arm_AND X1 X12 X13 *)
  w 0xa9063fee;         (* arm_STP X14 X15 SP (Immediate_Offset (iword (&96))) *)
  w 0xba1f00ed;         (* arm_ADCS X13 X7 XZR *)
  w 0x9a010234;         (* arm_ADC X20 X17 X1 *)
  w 0xa90753ed;         (* arm_STP X13 X20 SP (Immediate_Offset (iword (&112))) *)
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
  w 0x92407c64;         (* arm_AND X4 X3 (rvalue (word 4294967295)) *)
  w 0xba0400c6;         (* arm_ADCS X6 X6 X4 *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0x92608064;         (* arm_AND X4 X3 (rvalue (word 18446744069414584321)) *)
  w 0x9a040108;         (* arm_ADC X8 X8 X4 *)
  w 0xa9041a65;         (* arm_STP X5 X6 X19 (Immediate_Offset (iword (&64))) *)
  w 0xa9052267;         (* arm_STP X7 X8 X19 (Immediate_Offset (iword (&80))) *)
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
  w 0x91000485;         (* arm_ADD X5 X4 (rvalue (word 1)) *)
  w 0xd3607ca8;         (* arm_LSL X8 X5 32 *)
  w 0xeb0803e6;         (* arm_NEGS X6 X8 *)
  w 0xfa1f03e7;         (* arm_NGCS X7 XZR *)
  w 0xda050108;         (* arm_SBC X8 X8 X5 *)
  w 0xab050000;         (* arm_ADDS X0 X0 X5 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xba070042;         (* arm_ADCS X2 X2 X7 *)
  w 0xba080063;         (* arm_ADCS X3 X3 X8 *)
  w 0xda9f23e5;         (* arm_CSETM X5 Condition_CC *)
  w 0xab050000;         (* arm_ADDS X0 X0 X5 *)
  w 0x92407ca6;         (* arm_AND X6 X5 (rvalue (word 4294967295)) *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xba1f0042;         (* arm_ADCS X2 X2 XZR *)
  w 0xcb0603e7;         (* arm_NEG X7 X6 *)
  w 0x9a070063;         (* arm_ADC X3 X3 X7 *)
  w 0xa9000660;         (* arm_STP X0 X1 X19 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e62;         (* arm_STP X2 X3 X19 (Immediate_Offset (iword (&16))) *)
  w 0x92800002;         (* arm_MOVN X2 (word 0) 0 *)
  w 0xeb180049;         (* arm_SUBS X9 X2 X24 *)
  w 0xb2407fe2;         (* arm_MOV X2 (rvalue (word 4294967295)) *)
  w 0xfa1b004a;         (* arm_SBCS X10 X2 X27 *)
  w 0xfa1903eb;         (* arm_NGCS X11 X25 *)
  w 0xb26083e2;         (* arm_MOV X2 (rvalue (word 18446744069414584321)) *)
  w 0xda1a004c;         (* arm_SBC X12 X2 X26 *)
  w 0xd37df123;         (* arm_LSL X3 X9 3 *)
  w 0x93c9f544;         (* arm_EXTR X4 X10 X9 61 *)
  w 0x93caf565;         (* arm_EXTR X5 X11 X10 61 *)
  w 0x93cbf586;         (* arm_EXTR X6 X12 X11 61 *)
  w 0xd37dfd87;         (* arm_LSR X7 X12 61 *)
  w 0xd2800061;         (* arm_MOV X1 (rvalue (word 3)) *)
  w 0x9b017dc8;         (* arm_MUL X8 X14 X1 *)
  w 0x9bc17dc9;         (* arm_UMULH X9 X14 X1 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x9b017de8;         (* arm_MUL X8 X15 X1 *)
  w 0x9bc17dea;         (* arm_UMULH X10 X15 X1 *)
  w 0xba080084;         (* arm_ADCS X4 X4 X8 *)
  w 0x9b017da8;         (* arm_MUL X8 X13 X1 *)
  w 0x9bc17dab;         (* arm_UMULH X11 X13 X1 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x9b017e88;         (* arm_MUL X8 X20 X1 *)
  w 0x9bc17e8c;         (* arm_UMULH X12 X20 X1 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xab090084;         (* arm_ADDS X4 X4 X9 *)
  w 0xba0a00a5;         (* arm_ADCS X5 X5 X10 *)
  w 0xba0b00c6;         (* arm_ADCS X6 X6 X11 *)
  w 0x9a0c00e7;         (* arm_ADC X7 X7 X12 *)
  w 0x910004e8;         (* arm_ADD X8 X7 (rvalue (word 1)) *)
  w 0xd3607d0a;         (* arm_LSL X10 X8 32 *)
  w 0xab0a00c6;         (* arm_ADDS X6 X6 X10 *)
  w 0x9a1f00e7;         (* arm_ADC X7 X7 XZR *)
  w 0xcb0803e9;         (* arm_NEG X9 X8 *)
  w 0xd100054a;         (* arm_SUB X10 X10 (rvalue (word 1)) *)
  w 0xeb090063;         (* arm_SUBS X3 X3 X9 *)
  w 0xfa0a0084;         (* arm_SBCS X4 X4 X10 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa0800c6;         (* arm_SBCS X6 X6 X8 *)
  w 0xda0800e8;         (* arm_SBC X8 X7 X8 *)
  w 0xab080063;         (* arm_ADDS X3 X3 X8 *)
  w 0x92407d09;         (* arm_AND X9 X8 (rvalue (word 4294967295)) *)
  w 0xba090084;         (* arm_ADCS X4 X4 X9 *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xcb0903ea;         (* arm_NEG X10 X9 *)
  w 0x9a0a00c6;         (* arm_ADC X6 X6 X10 *)
  w 0xa9021263;         (* arm_STP X3 X4 X19 (Immediate_Offset (iword (&32))) *)
  w 0xa9031a65;         (* arm_STP X5 X6 X19 (Immediate_Offset (iword (&48))) *)
  w 0xa9507ffb;         (* arm_LDP X27 XZR SP (Immediate_Offset (iword (&256))) *)
  w 0xa94f6bf9;         (* arm_LDP X25 X26 SP (Immediate_Offset (iword (&240))) *)
  w 0xa94e63f7;         (* arm_LDP X23 X24 SP (Immediate_Offset (iword (&224))) *)
  w 0xa94d5bf5;         (* arm_LDP X21 X22 SP (Immediate_Offset (iword (&208))) *)
  w 0xa94c53f3;         (* arm_LDP X19 X20 SP (Immediate_Offset (iword (&192))) *)
  w 0x910443ff;         (* arm_ADD SP SP (rvalue (word 272)) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p256_montjscalarmulbase_table_data =
  last p256_montjscalarmulbase_const_data_list;;

let P256_MONTJSCALARMULBASE_EXEC =
  ARM_MK_EXEC_RULE p256_montjscalarmulbase_mc;;

(* ------------------------------------------------------------------------- *)
(* The mixed additions with the table scan interleaved:                      *)
(* Lp256_montjscalarmulbase_p256_montjmixadd_scan64 and _scan128. Each is    *)
(* p256_montjmixadd with the 634 (64 entries) or 1274 (128 entries)          *)
(* instructions of a constant-time scan of a table row spread through it.    *)
(* Unlike p256_montjmixadd, it takes three pointers p3, p1, p2 in x0, x1, x2 *)
(* (p3 may be p1), the row in x28 and the scan index bf in v24 (with v23 = 0 *)
(* and v25 = 1 in each lane), and returns the selected entry in v0-v3. The   *)
(* scan instructions are described by p256_hmb_scan_analyse and stepped by   *)
(* the scan-aware tactics of the utils file.                                 *)
(* ------------------------------------------------------------------------- *)

let p256_montjscalarmulbase_mixadd_scan64_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/p256/p256_montjscalarmulbase.o") in
  define_word_list "p256_montjscalarmulbase_mixadd_scan64_mc"
    (term_of_bytes (Bytes.sub text 0xbf4 0x2864));;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN64_EXEC =
  ARM_MK_EXEC_RULE p256_montjscalarmulbase_mixadd_scan64_mc;;

let p256_montjscalarmulbase_mixadd_scan128_mc =
  let text,_,_ =
    load_elf_arm (load_file "arm/p256/p256_montjscalarmulbase.o") in
  define_word_list "p256_montjscalarmulbase_mixadd_scan128_mc"
    (term_of_bytes (Bytes.sub text 0x3458 0x3264));;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN128_EXEC =
  ARM_MK_EXEC_RULE p256_montjscalarmulbase_mixadd_scan128_mc;;

let p256_hmb_regs =
  {scan_acc = 0; scan_ld = 16; scan_mask = 22; scan_cnt = 23;
   scan_bf = 24; scan_one = 25};;

let p256_hmb_mixadd_scan64 =
  p256_hmb_scan_analyse p256_hmb_regs "X28" 64
    p256_montjscalarmulbase_mixadd_scan64_mc
    P256_MONTJSCALARMULBASE_MIXADD_SCAN64_EXEC 634;;

let p256_hmb_mixadd_scan128 =
  p256_hmb_scan_analyse p256_hmb_regs "X28" 128
    p256_montjscalarmulbase_mixadd_scan128_mc
    P256_MONTJSCALARMULBASE_MIXADD_SCAN128_EXEC 1274;;

(* ------------------------------------------------------------------------- *)
(* Local variables and the field operation templates with the scan state, as *)
(* in arm/proofs/p256_montjmixadd.ml.                                        *)
(* ------------------------------------------------------------------------- *)

let p256_hmb_scan_lvs =
 ["x_1",[`X19`;`0`];
  "y_1",[`X19`;`32`];
  "z_1",[`X19`;`64`];
  "x_2",[`X20`;`0`];
  "y_2",[`X20`;`32`];
  "z_2",[`X20`;`64`];
  "x_3",[`X17`;`0`];
  "y_3",[`X17`;`32`];
  "z_3",[`X17`;`64`];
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

let p256_hmb_scan_qmaych =
  "MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23]";;

(* The mc constant and the code length of a mixed addition with scan, as
   strings for the templates. *)

let p256_hmb_scan_code sc =
  fst(dest_const(lhs(concl sc.scan_mc))),
  string_of_int(Array.length(snd sc.scan_exec)),
  string_of_int(64 * sc.scan_nent);;

let p256_hmb_scan_montsqr_template sc p0 p1 =
  let mc,size,rsize = p256_hmb_scan_code sc in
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
              read X17 s = read X17 t /\\
              read X19 s = read X19 t /\\
              read X20 s = read X20 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\\s. read PC s = pcout /\\
              (a EXP 2 <= 2 EXP 256 * p_256
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                    8 * 4)) s =
                   (inverse_mod p_256 (2 EXP 256) * a EXP 2) MOD p_256) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (p256_hmb_scan_state sc p0 "s")
  (p256_hmb_scan_state sc p1 "s") p256_hmb_scan_qmaych);;

let p256_hmb_scan_montmul_template sc p0 p1 =
  let mc,size,rsize = p256_hmb_scan_code sc in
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
              read X17 s = read X17 t /\\
              read X19 s = read X19 t /\\
              read X20 s = read X20 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              b)
         (\\s. read PC s = pcout /\\
              (a * b <= 2 EXP 256 * p_256
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 4)) s =
                   (inverse_mod p_256 (2 EXP 256) * a * b) MOD p_256) /\\
              %s)
         (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                     X12; X13; X14; X15; X16] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (p256_hmb_scan_state sc p0 "s")
  (p256_hmb_scan_state sc p1 "s") p256_hmb_scan_qmaych);;

let p256_hmb_scan_sub_template sc p0 p1 =
  let mc,size,rsize = p256_hmb_scan_code sc in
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
              read X17 s = read X17 t /\\
              read X19 s = read X19 t /\\
              read X20 s = read X20 t /\\
              %s /\\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
         (\\s. read PC s = pcout /\\
              (m < p_256 /\\ n < p_256
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 4)) s) = (&m - &n) rem &p_256) /\\
              %s)
         (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8] ,, %s ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])"
  size rsize mc
  (p256_hmb_scan_state sc p0 "s")
  (p256_hmb_scan_state sc p1 "s") p256_hmb_scan_qmaych);;

(* ------------------------------------------------------------------------- *)
(* The core tactics of the field operations of                               *)
(* arm/proofs/p256_montjmixadd.ml, stepping with the scan instructions, with *)
(* copies of the lemmas of arm/proofs/bignum_montmul_p256.ml and             *)
(* bignum_montsqr_p256.ml they use.                                          *)
(* ------------------------------------------------------------------------- *)

(* Lemmas of arm/proofs/p256_montjmixadd.ml used by the field operations     *)
(* below, copied with new names so as not to load that proof.                *)

let P256_HMB_MM_LEMMA1 = prove
 (`!(x0:num) x1 (y0:num) y1.
       (if y0 <= y1
        then if x1 <= x0 then word 0 else word 18446744073709551615
        else word_not
         (if x1 <= x0 then word 0 else word 18446744073709551615)):int64 =
   word_neg(word(bitval(y0 <= y1 <=> x0 < x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_HMB_MM_LEMMA2 = prove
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

let P256_HMB_SHORTRED_LEMMA = prove
 (`!n. n < 3 * p_256
       ==> let q = (n DIV 2 EXP 256) + 1 in
           q <= 3 /\
           q * p_256 <= n + p_256 /\
           n < q * p_256 + p_256`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p_256] THEN ARITH_TAC);;

let P256_HMB_VAL_WORD_MADDL_0 = prove
 (`!x y. val(word(0 + val(x:int32) * val(y:int32)):int64) = val x * val y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; VAL_WORD_EQ_EQ] THEN
  REWRITE_TAC[DIMINDEX_64; ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
  MATCH_MP_TAC LT_MULT2 THEN REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND]);;

let P256_HMB_DIVMOD_33_31 = prove
 (`!n. (2 EXP 33 * n) MOD 2 EXP 64 = 2 EXP 33 * n MOD 2 EXP 31`,
  REWRITE_TAC[GSYM MOD_MULT2] THEN ARITH_TAC);;

let P256_HMB_VAL_WORD_SPLIT32 = prove
 (`!x. 2 EXP 32 * val(word_zx(word_ushr x 32):int32) + val(word_zx x:int32) =
       val(x:int64)`,
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM MOD_MULT_MOD; GSYM EXP_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[VAL_BOUND_64]);;

let P256_HMB_SCAN_MONTSQR_TAC sc =

  (*** Globalize the a EXP 2 <= 2 EXP 256 * p_256  assumption ***)

  ASM_CASES_TAC `a EXP 2 <= 2 EXP 256 * p_256` THENL
   [ASM_REWRITE_TAC[]; P256_HMB_SCAN_SIM_TAC sc (1--124)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

  (*** Squaring and Montgomery reduction of lower half ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   [7;9;14;16;18;19;20;21;22;23;24;
    25;26;27;28;29;30;31;32;33;34;35;36;37;38;39;40]
   (1--40) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [P256_HMB_VAL_WORD_MADDL_0; P256_HMB_DIVMOD_33_31; VAL_WORD_USHR;
    VAL_WORD_SHL; DIMINDEX_64]) THEN
  SUBGOAL_THEN
   `2 EXP 128 * bignum_of_wordlist [sum_s37; sum_s38; sum_s39; sum_s40] =
    bignum_of_wordlist[x_0;x_1] EXP 2 +
    p_256 * bignum_of_wordlist[sum_s7; sum_s29]`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    MAP_EVERY (SUBST_ALL_TAC o SYM o C SPEC P256_HMB_VAL_WORD_SPLIT32)
     [`x_0:int64`; `x_1:int64`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_DIV]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** ADK cross-product ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   [41;42;49;54;55;57;58;59;60;61;63;64;65] (41--65) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[mullo_s41; sum_s63; sum_s64; sum_s65] =
    bignum_of_wordlist[x_0;x_1] * bignum_of_wordlist[x_2;x_3]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[P256_HMB_MM_LEMMA1; P256_HMB_MM_LEMMA2] THEN
      REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o P256_HMB_SCAN_DECARRY_RULE o
        CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Remaining Montgomery reduction and addition of remaining high terms ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc (66--111) (66--111) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
        [sum_s95; sum_s108; sum_s109; sum_s110; sum_s111]` THEN
  SUBGOAL_THEN
   `t < 2 * p_256 /\ (2 EXP 256 * t == a EXP 2) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `2 EXP 256 * t =
      a EXP 2 +
      p_256 * bignum_of_wordlist [sum_s7; sum_s29; sum_s71; sum_s80]`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(bignum_of_wordlist[x_0;x_1] EXP 2 +
         p_256 * bignum_of_wordlist[sum_s7; sum_s29]) +
        2 * 2 EXP 128 *
            bignum_of_wordlist[x_0;x_1] * bignum_of_wordlist[x_2;x_3] +
        2 EXP 256 * bignum_of_wordlist[x_2;x_3] EXP 2 +
        2 EXP 128 * p_256 * bignum_of_wordlist [sum_s71; sum_s80]` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
        FIRST_X_ASSUM(fun th ->
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV o
                           RAND_CONV o RAND_CONV) [SYM th]);
        EXPAND_TAC "a" THEN REWRITE_TAC[bignum_of_wordlist] THEN
        ARITH_TAC] THEN
      EXPAND_TAC "t" THEN
      REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; VAL_WORD_BITVAL]) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        P256_HMB_SCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;

      ASM_REWRITE_TAC[NUMBER_RULE `(x + p * n:num == x) (mod p)`] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
        `ab <= 2 EXP 256 * p
         ==> 2 EXP 256 * t < ab + 2 EXP 256 * p ==> t < 2 * p`)) THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
      BOUNDER_TAC[]];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCARD_MATCHING_ASSUMPTIONS [`word_subword a b = c`]] THEN

  (*** Final correction stage ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   [113;114;116;117;118] (112--124) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM WORD_BITVAL; COND_SWAP; REAL_BITVAL_NOT]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_256` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a EXP 2) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a EXP 2) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`256`; `if t < p_256 then &t:real else &t - &p_256`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN BOUNDER_TAC[];
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_CASES] THEN
    GEN_REWRITE_TAC LAND_CONV [COND_RAND] THEN
    SIMP_TAC[REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  SUBGOAL_THEN `carry_s118 <=> t < p_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `320` THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist; p_256] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    P256_HMB_SCAN_DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; VAL_WORD_BITVAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P256_HMB_SCAN_MONTMUL_TAC sc =

 (*** Globalize the a * b <= 2 EXP 256 * p_256  assumption ***)

  ASM_CASES_TAC `a * b <= 2 EXP 256 * p_256` THENL
   [ASM_REWRITE_TAC[]; P256_HMB_SCAN_SIM_TAC sc (1--175)] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "y_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "x_" o lhand o concl) THEN

 (*** First ADK block multiplying lower halves.
  ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   ([5;6;8] @ (10--14) @ [20] @ (26--28)) (1--28) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [mullo_s5; sum_s26; sum_s27; sum_s28] =
    bignum_of_wordlist[x_0;x_1] * bignum_of_wordlist[y_0;y_1]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[P256_HMB_MM_LEMMA1; P256_HMB_MM_LEMMA2] THEN
      REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o P256_HMB_SCAN_DECARRY_RULE o
        CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** the two Montgomery steps on the low half ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc (29--46) (29--46) THEN
  SUBGOAL_THEN
   `2 EXP 128 * bignum_of_wordlist [sum_s41; sum_s42; sum_s43; sum_s44] =
    bignum_of_wordlist[x_0;x_1] * bignum_of_wordlist[y_0;y_1] +
    p_256 * bignum_of_wordlist[mullo_s5; sum_s33]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_256] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  ABBREV_TAC `L' = bignum_of_wordlist[sum_s41; sum_s42; sum_s43; sum_s44]` THEN

  (*** Second ADK block multiplying upper halves. ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   ([47;48;50] @ (52--56) @ [62] @ (68--70)) (47--70) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [mullo_s47; sum_s68; sum_s69; sum_s70] =
    bignum_of_wordlist[x_2;x_3] * bignum_of_wordlist[y_2;y_3]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[bignum_of_wordlist] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[P256_HMB_MM_LEMMA1; P256_HMB_MM_LEMMA2] THEN
      REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o P256_HMB_SCAN_DECARRY_RULE o
        CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** First absolute difference computation ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc [71;72;76;78] (71--78) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; WORD_RULE
   `word_sub (word 0) x = word_neg x`]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[sum_s76;sum_s78]) =
    abs(&(bignum_of_wordlist[x_2;x_3]) - &(bignum_of_wordlist[x_0;x_1])) /\
    (carry_s72 <=> bignum_of_wordlist[x_2;x_3] < bignum_of_wordlist[x_0;x_1])`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `128` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        P256_HMB_SCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      DISCH_THEN SUBST_ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_ARITH
     `abs(x - y):real = if x < y then y - x else x - y`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_NEG_1] THEN
    REWRITE_TAC[WORD_XOR_NOT; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Second absolute difference computation ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc [79;80;84;86] (79--86) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; WORD_RULE
   `word_sub (word 0) x = word_neg x`]) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[sum_s84;sum_s86]) =
    abs(&(bignum_of_wordlist[y_0;y_1]) - &(bignum_of_wordlist[y_2;y_3])) /\
    (carry_s80 <=> bignum_of_wordlist[y_0;y_1] < bignum_of_wordlist[y_2;y_3])`
  (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `128` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
        P256_HMB_SCAN_DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      DISCH_THEN SUBST_ALL_TAC] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`128`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_ARITH
     `abs(x - y):real = if x < y then y - x else x - y`] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_NEG_1] THEN
    REWRITE_TAC[WORD_XOR_NOT; WORD_XOR_0] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; BITVAL_CLAUSES; DIMINDEX_64] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Collective sign-magnitude representation  of middle product ***)

  P256_HMB_SCAN_STEPS_TAC sc [87] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_XOR_MASKS]) THEN
  ABBREV_TAC
   `msgn <=> ~(bignum_of_wordlist[x_2;x_3] < bignum_of_wordlist[x_0;x_1] <=>
               bignum_of_wordlist[y_0;y_1] < bignum_of_wordlist[y_2;y_3])` THEN
  SUBGOAL_THEN
   `--(&1) pow bitval msgn *
    &(bignum_of_wordlist[sum_s76;sum_s78] *
      bignum_of_wordlist[sum_s84;sum_s86]) =
    (&(bignum_of_wordlist[x_2;x_3]) - &(bignum_of_wordlist[x_0;x_1])) *
    (&(bignum_of_wordlist[y_0;y_1]) - &(bignum_of_wordlist[y_2;y_3]))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_SGN_ABS] THEN
    ASM_REWRITE_TAC[REAL_ABS_MUL; GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC(REAL_RING
     `(~(z = &0) ==> x = y) ==> x * z = y * z`) THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_ABS_ZERO; REAL_SUB_0; DE_MORGAN_THM] THEN
    EXPAND_TAC "msgn" THEN POP_ASSUM_LIST(K ALL_TAC) THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_NEG; EVEN_BITVAL; REAL_POW_ONE] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(x - y) * (u - v):real = (y - x) * (v - u)`] THEN
    REWRITE_TAC[REAL_SGN_MUL; GSYM REAL_OF_NUM_LT; real_sgn; REAL_SUB_LT] THEN
    REWRITE_TAC[MESON[]
     `(if p <=> q then x else y) =
      (if p then if q then x else y else if q then y else x)`] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** the H + L' addition (a result that we then use twice) ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc (88--94) (88--94) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s89; sum_s90; sum_s92; sum_s93; word(bitval carry_s93)] =
    bignum_of_wordlist[x_2;x_3] * bignum_of_wordlist[y_2;y_3] + L'`
  ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Third and final ADK block computing the mid-product ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   ([95;96;98] @ (100--104) @ [110] @ (116--118)) (95--118) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[mullo_s95; sum_s116; sum_s117; sum_s118] =
    bignum_of_wordlist[sum_s76;sum_s78] *
    bignum_of_wordlist[sum_s84;sum_s86]`
  (SUBST_ALL_TAC o SYM) THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC]) THEN
    CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[P256_HMB_MM_LEMMA1; P256_HMB_MM_LEMMA2] THEN
      REWRITE_TAC[WORD_XOR_MASK] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES; REAL_VAL_WORD_NOT] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; DIMINDEX_64] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DESUM_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    FIRST_ASSUM(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o P256_HMB_SCAN_DECARRY_RULE o
        CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Big net accumulation computation absorbing cases over sign ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   ([121;123;125] @ (127--135)) (119--135) THEN
  SUBGOAL_THEN
   `2 EXP 128 *
    bignum_of_wordlist
      [sum_s121; sum_s123; sum_s131; sum_s132; sum_s133; sum_s134; sum_s135] =
    a * b + p_256 * (2 EXP 128 + 1) * bignum_of_wordlist[mullo_s5; sum_s33]`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&a * &b +
      &p_256 * (&2 pow 128 + &1) * &(bignum_of_wordlist[mullo_s5; sum_s33]) =
      (&2 pow 128 + &1) *
      &(2 EXP 128 * bignum_of_wordlist
        [sum_s89; sum_s90; sum_s92; sum_s93; word(bitval carry_s93)]) +
      &2 pow 128 *
      -- &1 pow bitval msgn *
        &(bignum_of_wordlist[mullo_s95; sum_s116; sum_s117; sum_s118])`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      REWRITE_TAC[VAL_WORD_BITVAL]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DESUM_RULE) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    BOOL_CASES_TAC `msgn:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BITVAL_CLAUSES; WORD_XOR_NOT; WORD_XOR_0;
                SYM(WORD_REDUCE_CONV `word_not(word 0):int64`)] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Last two Montgomery steps to get the pre-reduced result ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc (136--154) (136--154) THEN
  ABBREV_TAC
   `t = bignum_of_wordlist
         [sum_s148; sum_s149; sum_s152; sum_s153; sum_s154]` THEN
  SUBGOAL_THEN
   `2 EXP 256 * t =
    a * b +
    p_256 * ((2 EXP 128 + 1) * bignum_of_wordlist[mullo_s5; sum_s33] +
             2 EXP 128 * bignum_of_wordlist[sum_s121; sum_s140])`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"; "t"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
      BOUNDER_TAC[];
      ALL_TAC]) THEN
    REWRITE_TAC[INTEGER_CLOSED; REAL_ADD_RID] THEN
    REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; ADD_ASSOC] THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC
      (RAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV)
      [SYM th]) THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(MAP_EVERY SUBST1_TAC o
      filter (is_ratconst o rand o concl) o CONJUNCTS) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  SUBGOAL_THEN
   `t < 3 * p_256 /\ (2 EXP 256 * t == a * b) (mod p_256)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_RULE `(x + p * n:num == x) (mod p)`] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (ARITH_RULE
     `ab <= 2 EXP 256 * p
      ==> 2 EXP 256 * t < ab + 2 * 2 EXP 256 * p ==> t < 3 * p`)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    REWRITE_TAC[p_256; REAL_ARITH `a:real < b + c <=> a - b < c`] THEN
    ASM_REWRITE_TAC[VAL_WORD_BITVAL] THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Quotient approximation computation and main property ***)

  ABBREV_TAC `h = t DIV 2 EXP 256` THEN
  SUBGOAL_THEN `h < 3` ASSUME_TAC THENL
   [UNDISCH_TAC `t < 3 * p_256` THEN REWRITE_TAC[p_256] THEN
    EXPAND_TAC "h" THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s154:int64 = word h` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "t"] THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `t:num` P256_HMB_SHORTRED_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC THEN

  P256_HMB_SCAN_ACCSTEPS_TAC sc
   ([157;158] @ (161--165)) (155--165) THEN
  SUBGOAL_THEN
   `--(&2 pow 320) * &(bitval carry_s165) +
    &(bignum_of_wordlist[sum_s161; sum_s162; sum_s163; sum_s164; sum_s165]) =
    &t - (&h + &1) * &p_256`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_256] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    UNDISCH_TAC `h < 3` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(MP_TAC o end_itlist CONJ o P256_HMB_SCAN_DECARRY_RULE o
      CONJUNCTS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  SUBGOAL_THEN
   `sum_s165:int64 = word_neg(word(bitval(t < (h + 1) * p_256))) /\
    (carry_s165 <=> t < (h + 1) * p_256)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC FLAG_AND_MASK_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ONCE_REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h + 1) * p_256 <= t + p_256`; `t < (h + 1) * p_256 + p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN ARITH_TAC;
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [SYM th] THEN
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [SYM th]) THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[]];
    ALL_TAC] THEN

  (*** The final corrective masked addition ***)

  P256_HMB_SCAN_ACCSTEPS_TAC sc [166;169;170;173] (166--175) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `t MOD p_256` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM CONG] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (NUMBER_RULE
       `(e * t == a * b) (mod p)
        ==> (e * i == 1) (mod p) ==> (t == i * a * b) (mod p)`)) THEN
    REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_REXP; COPRIME_2] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV] THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> t < (h + 1) * p_256` THEN
  REWRITE_TAC[p_256] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `--(&2 pow 320) * c + w:real = t - hp
    ==> t = (hp + w) - &2 pow 320 * c`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    P256_HMB_SCAN_DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P256_HMB_SCAN_SUB_TAC sc =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_HMB_SCAN_ACCSTEPS_TAC sc (1--8) (1--8) THEN

  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      P256_HMB_SCAN_DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  P256_HMB_SCAN_STEPS_TAC sc [9] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_UNMASK_64; NOT_LE]) THEN
  P256_HMB_SCAN_ACCSTEPS_TAC sc (10--19) (10--19) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s19" THEN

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

  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
    P256_HMB_SCAN_DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;;

(* ------------------------------------------------------------------------- *)
(* The local field operation tactics and the mixed additions with scan, with *)
(* their subroutine forms. (Named ..._SUBROUTINE_LEMMA rather than           *)
(* ..._SUBROUTINE_CORRECT since they are local subroutines, not              *)
(* specifications.)                                                          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MONTSQR_SCAN_TAC sc =
  P256_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc p256_hmb_scan_lvs 124
    (p256_hmb_scan_montsqr_template sc)
    (P256_HMB_SCAN_CORE_PREP_TAC THEN P256_HMB_SCAN_MONTSQR_TAC sc);;

let LOCAL_MONTMUL_SCAN_TAC sc =
  P256_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc p256_hmb_scan_lvs 175
    (p256_hmb_scan_montmul_template sc)
    (P256_HMB_SCAN_CORE_PREP_TAC THEN P256_HMB_SCAN_MONTMUL_TAC sc);;

let LOCAL_SUB_SCAN_TAC sc =
  P256_HMB_SCAN_MACRO_SIM_ABBREV_TAC sc p256_hmb_scan_lvs 19
    (p256_hmb_scan_sub_template sc)
    (P256_HMB_SCAN_CORE_PREP_TAC THEN P256_HMB_SCAN_SUB_TAC sc);;

(* The proof of the mixed addition with scan sc of a row of nrow bytes. *)

let P256_HMB_MIXADD_SCAN_TAC sc nrow =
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

  LOCAL_MONTSQR_SCAN_TAC sc 3 ["zp2";"z_1"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MONTMUL_SCAN_TAC sc 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_SCAN_TAC sc 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_MONTSQR_SCAN_TAC sc 0 ["zz";"xd"] THEN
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
  P256_HMB_SCAN_STEPS_TAC sc (22--59) THEN
  P256_HMB_SCAN_SEL_TO_ENTRY_TAC sc THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s59" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN
  DISCARD_MATCHING_ASSUMPTIONS [`val(b:int64) <= n`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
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
    CONJ_TAC THENL [REWRITE_TAC[p_256] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p_256] THEN
    CONV_TAC(LAND_CONV(funpow 3 RAND_CONV
     (ONCE_DEPTH_CONV INVERSE_MOD_CONV))) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    ONCE_REWRITE_TAC[GSYM MOD_MOD_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MOD_CONV) THEN
    REWRITE_TAC[GSYM p_256; GSYM(NUM_REDUCE_CONV `2 EXP 256`)] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p256] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P256_GROUP; weierstrass_add];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_256 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_256 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_256 (2 EXP 256) * z1`;
    `x2d = inverse_mod p_256 (2 EXP 256) * x2`;
    `y2d = inverse_mod p_256 (2 EXP 256) * y2`] THEN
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
    weierstrass_of_affine_p256]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p256_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp256;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_256 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_256] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN64_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,192))
            [(word pc,0x2864); (p1,96); (p2,64); (p3,96); (row,4096)] /\
        nonoverlapping (p3,96) (word pc,0x2864) /\
        nonoverlapping (p3,96) (row,4096) /\
        val bf <= 64
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p256_montjscalarmulbase_mixadd_scan64_mc /\
                  read PC s = word(pc + 0x8) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_pair_from_memory (p2,4) s = t2)
             (\s. read PC s = word (pc + 0x2858) /\
                  (!P1 P2. represents_p256 P1 t1 /\
                           represents2_p256 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_p256
                                (group_mul p256_group P1 P2)
                                (bignum_triple_from_memory(p3,4) s)) /\
                  read Q0 s = p256_hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = p256_hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = p256_hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = p256_hmb_sel_entry row (val bf) 3 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(stackpointer,192)])`,
  P256_HMB_MIXADD_SCAN_TAC p256_hmb_mixadd_scan64 4096);;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 208),208))
          [(word pc,0x2864); (p1,96); (p2,64); (p3,96); (row,4096)] /\
      nonoverlapping (p3,96) (word pc,0x2864) /\
      nonoverlapping (p3,96) (row,4096) /\
      val bf <= 64
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p256_montjscalarmulbase_mixadd_scan64_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\
                read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,4) s = t1 /\
                bignum_pair_from_memory (p2,4) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_p256 P1 t1 /\
                         represents2_p256 P2 t2 /\ ~(P1 = P2)
                         ==> represents_p256 (group_mul p256_group P1 P2)
                               (bignum_triple_from_memory(p3,4) s)) /\
                read Q0 s = p256_hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = p256_hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = p256_hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = p256_hmb_sel_entry row (val bf) 3 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,96);
                       memory :> bytes(word_sub stackpointer (word 208),208)])`,
  REWRITE_TAC[p256_hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_MIXADD_SCAN64_EXEC
   (REWRITE_RULE[p256_hmb_sel_entry]
     P256_MONTJSCALARMULBASE_MIXADD_SCAN64_CORRECT)
   `[X19; X20]` 208);;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN128_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,192))
            [(word pc,0x3264); (p1,96); (p2,64); (p3,96); (row,8192)] /\
        nonoverlapping (p3,96) (word pc,0x3264) /\
        nonoverlapping (p3,96) (row,8192) /\
        val bf <= 128
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    p256_montjscalarmulbase_mixadd_scan128_mc /\
                  read PC s = word(pc + 0x8) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  read X28 s = row /\
                  read Q24 s = word_duplicate (bf:int64) /\
                  read Q23 s = word_duplicate (word 1:int64) /\
                  read Q25 s = word_duplicate (word 1:int64) /\
                  bignum_triple_from_memory (p1,4) s = t1 /\
                  bignum_pair_from_memory (p2,4) s = t2)
             (\s. read PC s = word (pc + 0x3258) /\
                  (!P1 P2. represents_p256 P1 t1 /\
                           represents2_p256 P2 t2 /\
                           ~(P1 = P2)
                           ==> represents_p256
                                (group_mul p256_group P1 P2)
                                (bignum_triple_from_memory(p3,4) s)) /\
                  read Q0 s = p256_hmb_sel_entry row (val bf) 0 s /\
                  read Q1 s = p256_hmb_sel_entry row (val bf) 1 s /\
                  read Q2 s = p256_hmb_sel_entry row (val bf) 2 s /\
                  read Q3 s = p256_hmb_sel_entry row (val bf) 3 s /\
                  read Q24 s = word_duplicate bf /\
                  read Q25 s = word_duplicate (word 1:int64))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,96);
                      memory :> bytes(stackpointer,192)])`,
  P256_HMB_MIXADD_SCAN_TAC p256_hmb_mixadd_scan128 8192);;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 row bf pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 208),208))
          [(word pc,0x3264); (p1,96); (p2,64); (p3,96); (row,8192)] /\
      nonoverlapping (p3,96) (word pc,0x3264) /\
      nonoverlapping (p3,96) (row,8192) /\
      val bf <= 128
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc)
                  p256_montjscalarmulbase_mixadd_scan128_mc /\
                read PC s = word pc /\ read SP s = stackpointer /\
                read X30 s = returnaddress /\ C_ARGUMENTS [p3; p1; p2] s /\
                read X28 s = row /\
                read Q24 s = word_duplicate (bf:int64) /\
                read Q23 s = word_duplicate (word 1:int64) /\
                read Q25 s = word_duplicate (word 1:int64) /\
                bignum_triple_from_memory (p1,4) s = t1 /\
                bignum_pair_from_memory (p2,4) s = t2)
           (\s. read PC s = returnaddress /\
                (!P1 P2. represents_p256 P1 t1 /\
                         represents2_p256 P2 t2 /\ ~(P1 = P2)
                         ==> represents_p256 (group_mul p256_group P1 P2)
                               (bignum_triple_from_memory(p3,4) s)) /\
                read Q0 s = p256_hmb_sel_entry row (val bf) 0 s /\
                read Q1 s = p256_hmb_sel_entry row (val bf) 1 s /\
                read Q2 s = p256_hmb_sel_entry row (val bf) 2 s /\
                read Q3 s = p256_hmb_sel_entry row (val bf) 3 s /\
                read Q24 s = word_duplicate bf /\
                read Q25 s = word_duplicate (word 1:int64))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
            MAYCHANGE [memory :> bytes(p3,96);
                       memory :> bytes(word_sub stackpointer (word 208),208)])`,
  REWRITE_TAC[p256_hmb_sel_entry] THEN
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_MIXADD_SCAN128_EXEC
   (REWRITE_RULE[p256_hmb_sel_entry]
     P256_MONTJSCALARMULBASE_MIXADD_SCAN128_CORRECT)
   `[X19; X20]` 208);;

(* ------------------------------------------------------------------------- *)
(* The straight-line pieces of the main code and the two scan loops, by the  *)
(* proofs of the shared utils file.                                          *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_PREP_A = P256_HMB_PREP_A_PROVE P256_MONTJSCALARMULBASE_EXEC;;
let P256_HMB_PREP_B = P256_HMB_PREP_B_PROVE P256_MONTJSCALARMULBASE_EXEC;;
let P256_HMB_DIGITS = P256_HMB_DIGITS_PROVE P256_MONTJSCALARMULBASE_EXEC;;
let P256_HMB_SEL_TOP =
  P256_HMB_SEL_PROVE p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0x87c 128;;
let P256_HMB_SEL_ROW7 =
  P256_HMB_SEL_PROVE p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0x92c 64;;
let P256_HMB_STOREENTRY_ACC = P256_HMB_STOREENTRY_PROVE
  p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0x8a8 0 `X2`;;
let P256_HMB_STOREENTRY_ROW7 = P256_HMB_STOREENTRY_PROVE
  p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0x958 96 `X2`;;
let P256_HMB_STOREENTRY_HEAD = P256_HMB_STOREENTRY_PROVE
  p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0x9ac 96 `X29`;;
let P256_HMB_STOREENTRY_OUTER = P256_HMB_STOREENTRY_RULE
 (P256_HMB_STOREENTRY_PROVE
   p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0xa28 96 `X29`);;
let P256_HMB_STOREENTRY_INNER = P256_HMB_STOREENTRY_RULE
 (P256_HMB_STOREENTRY_PROVE
   p256_hmb_regs P256_MONTJSCALARMULBASE_EXEC 0xa94 96 `X29`);;

(* ------------------------------------------------------------------------- *)
(* The precomputed table: the top row (block 8, 128 entries), the rows for   *)
(* the blocks 7, ..., 0 (64 entries each) and -G.                            *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA = prove
 (`bytes_loaded s tab p256_montjscalarmulbase_table_data <=>
   read (memory :> bytes(tab,41024)) s =
   num_of_bytelist p256_montjscalarmulbase_table_data`,
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` p256_montjscalarmulbase_table_data)]);;

let P256_MONTJSCALARMULBASE_TABLE_LEMMA = time prove
 (`read (memory :> bytes(wpc,41024)) s =
   num_of_bytelist p256_montjscalarmulbase_table_data
   ==> (!idx. idx < 128
              ==> represents2_p256
                   (group_zpow p256_group G_256 (p256_hmb_entry 8 idx))
                   (bignum_from_memory (word_add wpc (word(64 * idx)),4) s,
                    bignum_from_memory
                     (word_add wpc (word(64 * idx + 32)),4) s)) /\
       (!r. r < 8
            ==> !idx. idx < 64
                      ==> represents2_p256
                           (group_zpow p256_group G_256
                             (p256_hmb_entry (7 - r) idx))
                           (bignum_from_memory
                             (word_add (word_add wpc (word(8192 + 4096 * r)))
                                       (word(64 * idx)),4) s,
                            bignum_from_memory
                             (word_add (word_add wpc (word(8192 + 4096 * r)))
                                       (word(64 * idx + 32)),4) s)) /\
       represents2_p256 (group_zpow p256_group G_256 (-- &1))
        (bignum_from_memory (word_add wpc (word 40960),4) s,
         bignum_from_memory (word_add wpc (word 40992),4) s)`,
  P256_HMB_TABLE_TAC P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA
    p256_montjscalarmulbase_table_data
    (p256_hmb_entry_represents2_thms()));;

(* ------------------------------------------------------------------------- *)
(* The storeentry blocks, the local subroutine calls and the stack frame in  *)
(* the main proof.                                                           *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_STORE_TAC =
  P256_HMB_STORE_ENTRY_TAC P256_MONTJSCALARMULBASE_EXEC
   P256_MONTJSCALARMULBASE_TABLE_LEMMA represents2_p256 272;;

let p256_hmb_jdouble_offset = 0x66bc
and p256_hmb_mixadd_scan64_offset = 0xbf4
and p256_hmb_mixadd_scan128_offset = 0x3458;;

let p256_hmb_mc = SPECL [`pc:num`; `tables:num`] p256_montjscalarmulbase_mc;;

let LOCAL_JDOUBLE_TAC =
  let th =
    CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
      (REWRITE_RULE[bignum_triple_from_memory]
       P256_MONTJDOUBLE_SUBROUTINE_CORRECT) in
  ARM_SUBROUTINE_SIM_TAC
   (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,p256_hmb_jdouble_offset,
    p256_montjdouble_mc,th)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 32),8 * 4)) s,
    read(memory :> bytes(word_add (read X1 s) (word 64),8 * 4)) s`;
   mk_binop `(+):num->num->num` `pc:num`
            (mk_small_numeral p256_hmb_jdouble_offset);
   `read SP s`; `read X30 s`];;

(* The mixed additions and scans; bf is the scan index, a term without s,
   or the fixed index 1 (LOCAL_MIXADD_SCAN1_TAC). *)

let p256_hmb_mixadd_scan_sim_th th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
  (REWRITE_RULE[p256_hmb_sel_entry; bignum_triple_from_memory;
                bignum_pair_from_memory; P256_HMB_DUP1] th);;

let p256_hmb_mixadd_scan_args bf offset =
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
  let th = p256_hmb_mixadd_scan_sim_th
    P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SUBROUTINE_LEMMA in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,
      p256_hmb_mixadd_scan64_offset,
      p256_montjscalarmulbase_mixadd_scan64_mc,th)
     (p256_hmb_mixadd_scan_args [bf] p256_hmb_mixadd_scan64_offset);;

let LOCAL_MIXADD_SCAN128_TAC =
  let th = p256_hmb_mixadd_scan_sim_th
    P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SUBROUTINE_LEMMA in
  fun bf ->
    ARM_SUBROUTINE_SIM_TAC
     (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,
      p256_hmb_mixadd_scan128_offset,
      p256_montjscalarmulbase_mixadd_scan128_mc,th)
     (p256_hmb_mixadd_scan_args [bf] p256_hmb_mixadd_scan128_offset);;

let LOCAL_MIXADD_SCAN1_TAC =
  let th0 = P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SUBROUTINE_LEMMA in
  let vs = fst(strip_forall(concl th0)) in
  let vs' = filter (fun v -> fst(dest_var v) <> "bf") vs in
  let th1 = GENL vs'
    (SPECL (map (fun v -> if fst(dest_var v) = "bf" then `word 1:int64` else v)
                vs) th0) in
  let th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[p256_hmb_sel_entry; bignum_triple_from_memory;
                  bignum_pair_from_memory; P256_HMB_DUP1; VAL_WORD_1;
                  ARITH_RULE `1 <= 64`] th1) in
  ARM_SUBROUTINE_SIM_TAC
   (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,
    p256_hmb_mixadd_scan64_offset,
    p256_montjscalarmulbase_mixadd_scan64_mc,th)
   (p256_hmb_mixadd_scan_args [] p256_hmb_mixadd_scan64_offset);;

(* ------------------------------------------------------------------------- *)
(* The stack frame of the main body, whose stack pointer is stackpointer +   *)
(* 272: acc (XA, YA, ZA), tabent (XT, YT), fixup (XB, YB, ZB) and the        *)
(* digits, at the offsets 0, 96, 160 and 256 from it as in the code.         *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_DIGITS_READ_SP = SPEC `528` P256_HMB_DIGITS_READ_OFFSET;;

let P256_HMB_ABBREV_ACC_TAB_TAC =
  P256_HMB_ABBREV_STACK_TAC "s0"
   [("XA",272); ("YA",304); ("ZA",336); ("XT",368); ("YT",400)];;

let P256_HMB_ABBREV_ACC_TAC sname suffix =
  P256_HMB_ABBREV_STACK_TAC sname
   (map (fun (v,ofs) -> v ^ suffix,ofs)
        [("XA",272); ("YA",304); ("ZA",336)]);;

let P256_HMB_ABBREV_ACCB_TAC sname =
  P256_HMB_ABBREV_STACK_TAC sname [("XB",432); ("YB",464); ("ZB",496)];;
(* ------------------------------------------------------------------------- *)
(* The inner loop over the blocks 7, ..., 1 at position i: the additions of  *)
(* d(7,i), ..., d(1,i) with the scans for d(6,i), ..., d(0,i), then the      *)
(* addition of d(0,i) with the scan of the top row for the next position.    *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_INNER = prove
 (`!pc tables stackpointer u i.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (stackpointer,1120))
         [(word pc,0x7e50); (word tables,41024)] /\
     2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p256_montjscalarmulbase_mc pc tables) /\
               read PC s = word(pc + 0xa70) /\
               read SP s = word_add stackpointer (word 272) /\
               read X19 s = word tables /\
               read X28 s = word_add (word tables) (word 8192) /\
               read X22 s =
               word_add stackpointer (word(528 + 16 * (9 * (3 - i) + 2))) /\
               read Q25 s = word_duplicate (word 1:int64) /\
               read (memory :> bytes(word_add stackpointer (word 528),592)) s =
               p256_hmb_digits u /\
               read (memory :> bytes(word tables,41024)) s =
               num_of_bytelist p256_montjscalarmulbase_table_data /\
               represents_p256
                (group_zpow p256_group G_256 (p256_hmb_acc u i 8))
                (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s) /\
               represents2_p256
                (group_zpow p256_group G_256 (p256_hmb_comb u 7 i))
                (read (memory :> bytes(word_add stackpointer (word 368),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 400),8 * 4)) s))
          (\s. read PC s = word(pc + 0xb04) /\
               read X28 s = word tables /\
               read X22 s =
               word_add stackpointer (word(528 + 16 * (9 * (4 - i) + 1))) /\
               read X29 s = p256_hmb_pmask u (9 * (4 - i)) /\
               read Q0 s = p256_hmb_sel_entry (word tables)
                             (val(p256_hmb_pbf u (9 * (4 - i)))) 0 s /\
               read Q1 s = p256_hmb_sel_entry (word tables)
                             (val(p256_hmb_pbf u (9 * (4 - i)))) 1 s /\
               read Q2 s = p256_hmb_sel_entry (word tables)
                             (val(p256_hmb_pbf u (9 * (4 - i)))) 2 s /\
               read Q3 s = p256_hmb_sel_entry (word tables)
                             (val(p256_hmb_pbf u (9 * (4 - i)))) 3 s /\
               read Q25 s = word_duplicate (word 1:int64) /\
               represents_p256
                (group_zpow p256_group G_256 (p256_hmb_acc u i 0))
                (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s,
                 read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X22; X23; X28; X29; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,432)])`,
  MAP_EVERY X_GEN_TAC
   [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`; `i:num`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PUP_TAC `7` `pc + 0xa74` `pc + 0xae0`
   `\t s. (read SP s = word_add stackpointer (word 272) /\
           read X19 s = word tables /\
           read X28 s = word_add (word tables) (word(8192 + 4096 * t)) /\
           read X22 s =
           word_add stackpointer (word(528 + 16 * (9 * (3 - i) + 2 + t))) /\
           read X23 s = word(7 - t) /\
           read Q25 s = word_duplicate (word 1:int64) /\
           read (memory :> bytes(word_add stackpointer (word 528),592)) s =
           p256_hmb_digits u /\
           read (memory :> bytes(word tables,41024)) s =
           num_of_bytelist p256_montjscalarmulbase_table_data /\
           represents_p256
            (group_zpow p256_group G_256 (p256_hmb_acc u i (8 - t)))
            (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s) /\
           represents2_p256
            (group_zpow p256_group G_256 (p256_hmb_comb u (7 - t) i))
            (read (memory :> bytes(word_add stackpointer (word 368),8 * 4)) s,
             read (memory :> bytes(word_add stackpointer (word 400),8 * 4)) s)) /\
          (read ZF s <=> t = 7)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN ASM_REWRITE_TAC[];

    (*** The loop body ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_DUP1]) THEN
    P256_HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `9 * (3 - i) + 2 + t`] P256_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`u:num`; `i:num`; `t:num`] P256_HMB_PAIR_INNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ABBREV_TAC `bf:int64 = word(p256_hmb_idx u (6 - t) i + 1)` THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--8) THEN
    SUBGOAL_THEN
     `word_add (word_add (word tables) (word (8192 + 4096 * t)))
               (word 4096):int64 =
      word_add (word tables) (word(8192 + 4096 * (t + 1))) /\
      word_add (word_add stackpointer
                 (word (528 + 16 * (9 * (3 - i) + 2 + t))))
               (word 16):int64 =
      word_add stackpointer (word(528 + 16 * (9 * (3 - i) + 2 + (t + 1))))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [CONJ_TAC THEN P256_HMB_PTR_EQ_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM P256_HMB_DUP_JOIN]) THEN
    MP_TAC(SPECL [`u:num`; `6 - t`; `i:num`] P256_HMB_VAL_BF) THEN
    ASM_REWRITE_TAC[ARITH_RULE `6 - t < 8`] THEN STRIP_TAC THEN
    LOCAL_MIXADD_SCAN64_TAC `bf:int64` 9 THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
    P256_HMB_STORE_TAC P256_HMB_STOREENTRY_INNER "s9" `u:num`
      (`6 - t`,`i:num`) (Some `t + 1`) THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (11--11) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word_sub (word (7 - t)) (word 1):int64 = word(6 - t)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `7 - t = (6 - t) + 1` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[P256_HMB_DUP1] THEN
    SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; ARITH_RULE `6 - t < 2 EXP 64`] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
     [MATCH_MP_TAC P256_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]] THEN
    P256_HMB_MIXADD_RESULT_TAC
     `group_zpow p256_group G_256 (p256_hmb_acc u i (8 - t))`
     `group_zpow p256_group G_256 (p256_hmb_comb u (7 - t) i)`
     (SPECL [`u:num`; `i:num`; `7 - t`] P256_HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `7 - t`] P256_HMB_ACC_STEP_GROUP)
     [ARITH_RULE
       `t < 7 ==> 7 - t + 1 = 8 - t /\ 8 - (t + 1) = 7 - t /\ 7 - t < 8`
      |> C MP (ASSUME `t < 7`)];

    (*** The back edge ***)

    X_GEN_TAC `t:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The exit: the addition of d(0,i) and the scan of the top row ***)

    SUBGOAL_THEN `9 * (3 - i) + 2 + 7 = 9 * (4 - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `8 - 7 = 1 /\ 7 - 7 = 0`] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_DUP1]) THEN
    P256_HMB_ABBREV_ACC_TAB_TAC THEN
    MP_TAC(SPECL [`stackpointer:int64`; `u:num`; `s0:armstate`;
                  `9 * (4 - i)`] P256_HMB_DIGITS_READ_SP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `bf = p256_hmb_pbf u (9 * (4 - i))` THEN
    MP_TAC(SPECL [`u:num`; `9 * (4 - i)`] P256_HMB_PBF_RANGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--9) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM P256_HMB_DUP_JOIN]) THEN
    LOCAL_MIXADD_SCAN128_TAC `bf:int64` 10 THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[p256_hmb_sel_entry; P256_HMB_SEL_OFFSETS] THEN
    ASM_REWRITE_TAC[P256_HMB_DUP1] THEN
    CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    P256_HMB_MIXADD_RESULT_TAC
     `group_zpow p256_group G_256 (p256_hmb_acc u i 1)`
     `group_zpow p256_group G_256 (p256_hmb_comb u 0 i)`
     (SPECL [`u:num`; `i:num`; `0`] P256_HMB_NO_DOUBLING_STEP_GROUP)
     (SPECL [`u:num`; `i:num`; `0`] P256_HMB_ACC_STEP_GROUP) []]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the outer loop over positions 2, 1, 0.                   *)
(* ------------------------------------------------------------------------- *)

let p256_hmb_outer_inv =
 `\j s. (read SP s = word_add stackpointer (word 272) /\
         read X19 s = word tables /\
         read X20 s = word(3 - j) /\
         read X21 s = res /\
         read X22 s =
         word_add stackpointer (word(528 + 16 * (9 * (j + 1) + 1))) /\
         read X24 s = word(bitval(p256_hmb_even n)) /\
         read X25 s = word(bitval(p256_hmb_fold n)) /\
         read X28 s = word tables /\
         read X29 s = p256_hmb_pmask (p256_hmb_u n) (9 * (j + 1)) /\
         read Q0 s = p256_hmb_sel_entry (word tables)
                       (val(p256_hmb_pbf (p256_hmb_u n) (9 * (j + 1)))) 0 s /\
         read Q1 s = p256_hmb_sel_entry (word tables)
                       (val(p256_hmb_pbf (p256_hmb_u n) (9 * (j + 1)))) 1 s /\
         read Q2 s = p256_hmb_sel_entry (word tables)
                       (val(p256_hmb_pbf (p256_hmb_u n) (9 * (j + 1)))) 2 s /\
         read Q3 s = p256_hmb_sel_entry (word tables)
                       (val(p256_hmb_pbf (p256_hmb_u n) (9 * (j + 1)))) 3 s /\
         read Q25 s = word_duplicate (word 1:int64) /\
         read (memory :> bytes(word_add stackpointer (word 528),592)) s =
         p256_hmb_digits (p256_hmb_u n) /\
         read (memory :> bytes(word tables,41024)) s =
         num_of_bytelist p256_montjscalarmulbase_table_data /\
         represents_p256
          (group_zpow p256_group G_256
             (p256_hmb_acc (p256_hmb_u n) (3 - j) 0))
          (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s,
           read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s,
           read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s)) /\
        (read ZF s <=> j = 3)`;;

let p256_hmb_is_tabmem sname th =
  free_in (mk_var(sname,`:armstate`)) (concl th) &&
  free_in `p256_montjscalarmulbase_table_data` (concl th);;

(* ------------------------------------------------------------------------- *)
(* The initialization of the outer loop: the scalar preparation, the digit   *)
(* recoding, the first two lookups, the addition of d(8,3) and d(7,3) as the *)
(* first point and the inner loop for position 3.                            *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_MAIN_INIT_TAC =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES]
    (SPECL [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`]
           P256_HMB_PREP_A)) THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
    (SPECL [`res:int64`; `n:num`; `pc:num`; `tables:num`] P256_HMB_PREP_B)) THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s2" THEN

  (*** The digit recoding ***)

  MAP_EVERY (fun (v,r) -> ABBREV_TAC (mk_eq(mk_var(v,`:int64`),r)))
   [("h0",`read X2 s2`); ("h1",`read X3 s2`); ("h2",`read X4 s2`);
    ("h3",`read X5 s2`)] THEN
  MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
    (SPECL [`pc:num`; `tables:num`; `word_add stackpointer (word 272):int64`;
            `h0:int64`; `h1:int64`; `h2:int64`; `h3:int64`]
           P256_HMB_DIGITS)) THEN
  ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s3" THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `bignum_of_wordlist [h0; h1; h2; h3] = p256_hmb_u n`]) THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (4--5) THEN

  (*** The first two lookups (top row and row 7 at position 3) ***)

  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `p256_hmb_u n`; `s5:armstate`; `0`]
         P256_HMB_DIGITS_READ_SP) THEN
  MP_TAC(SPECL [`stackpointer:int64`; `p256_hmb_u n`; `s5:armstate`; `1`]
         P256_HMB_DIGITS_READ_SP) THEN
  ASM_REWRITE_TAC[P256_HMB_PAIR0; P256_HMB_PAIR1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `bf0:int64 = word(p256_hmb_idx (p256_hmb_u n) 8 3 + 1)` THEN
  ABBREV_TAC `bf1:int64 = word(p256_hmb_idx (p256_hmb_u n) 7 3 + 1)` THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (6--17) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM P256_HMB_DUP_JOIN]) THEN
  MP_TAC(SPECL [`p256_hmb_u n`; `8`; `3`] P256_HMB_VAL_BF) THEN
  MP_TAC(SPECL [`p256_hmb_u n`; `7`; `3`] P256_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[P256_HMB_DUP1]
   (SPECL [`pc:num`; `tables:num`; `word tables:int64`; `bf0:int64`]
          P256_HMB_SEL_TOP)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s18" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_EQ_0; ARITH_EQ]) THEN
  P256_HMB_STATE_ASM_REWRITE_TAC "s18"
   [ASSUME `val(bf0:int64) = p256_hmb_idx (p256_hmb_u n) 8 3 + 1`;
    ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(8,3) as the initial accumulator, with z = 1 (Montgomery) ***)

  P256_HMB_STORE_TAC P256_HMB_STOREENTRY_ACC "s18" `p256_hmb_u n`
    (`8`,`3`) None THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (20--25) THEN
  SUBGOAL_THEN
   `read (memory :> bytes (word_add stackpointer (word 336),8 * 4)) s25 =
    2 EXP 256 MOD p_256`
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; p_256] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p256
     (group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u n) 3 8))
     (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s25,
      read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s25,
      read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s25)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[P256_HMB_ACC_FIRST_GROUP; P256_HMB_REPRESENTS_P256_2] THEN
    MATCH_MP_TAC P256_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The scan of row 7 for d(7,3) ***)

  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (26--34) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM P256_HMB_DUP_JOIN]) THEN
  MP_TAC(REWRITE_RULE[P256_HMB_DUP1] (SPECL [`pc:num`; `tables:num`;
         `word_add (word tables) (word 8192):int64`; `bf1:int64`]
         P256_HMB_SEL_ROW7)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s35" THEN
  P256_HMB_STATE_ASM_REWRITE_TAC "s35"
   [ASSUME `val(bf1:int64) = p256_hmb_idx (p256_hmb_u n) 7 3 + 1`;
    ADD_EQ_0; ARITH_EQ] THEN

  (*** Store d(7,3) as the table entry ***)

  P256_HMB_STORE_TAC P256_HMB_STOREENTRY_ROW7 "s35" `p256_hmb_u n`
    (`7`,`3`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_p256
     (group_zpow p256_group G_256 (p256_hmb_comb (p256_hmb_u n) 7 3))
     (read (memory :> bytes(word_add stackpointer (word 368),8 * 4)) s36,
      read (memory :> bytes(word_add stackpointer (word 400),8 * 4)) s36)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC P256_HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (37--39) THEN

  (*** The inner loop for position 3 ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; P256_HMB_DUP1;
   ARITH_RULE `3 - 3 = 0 /\ 4 - 3 = 1 /\ 9 * 0 + 2 = 2 /\ 9 * 1 = 9 /\
               9 + 1 = 10 /\ 16 * 2 = 32 /\ 16 * 10 = 160 /\
               528 + 32 = 560 /\ 528 + 160 = 688`]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `p256_hmb_u n`;
             `3`] P256_HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s40" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_hmb_sel_entry]) THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (41--42) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[p256_hmb_sel_entry; P256_HMB_DUP1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The outer loop body for j = 0, 1, 2, at position 2 - j: the addition of   *)
(* d(8,2-j) after the doubling, with the scan for d(7,2-j), then the inner   *)
(* loop for position 2 - j.                                                  *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_MAIN_BODY_TAC =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p256_hmb_u n`; `j:num`] P256_HMB_PAIR_TOP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[P256_HMB_VAL_BF] THEN
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_DUP1]) THEN
  P256_HMB_ABBREV_ACC_TAC "s0" "" THEN
  MP_TAC(SPECL [`stackpointer:int64`; `p256_hmb_u n`; `s0:armstate`;
                `9 * (j + 1) + 1`] P256_HMB_DIGITS_READ_SP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p256_hmb_u n`; `j:num`] P256_HMB_PAIR_ROW7) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  ABBREV_TAC `bf:int64 = word(p256_hmb_idx (p256_hmb_u n) 7 (2 - j) + 1)` THEN
  MP_TAC(SPECL [`p256_hmb_u n`; `7`; `2 - j`] P256_HMB_VAL_BF) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REPEAT STRIP_TAC THEN

  (*** Store d(8,2-j) as the table entry ***)

  P256_HMB_STORE_TAC P256_HMB_STOREENTRY_HEAD "s0" `p256_hmb_u n`
    (`8`,`2 - j`) None THEN

  (*** The doubling ***)

  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (2--4) THEN
  LOCAL_JDOUBLE_TAC 5 THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u n) (3 - j) 0)` o
    check (fun th -> is_forall(concl th) &&
                     free_in `s5:armstate` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  P256_HMB_ABBREV_ACC_TAC "s5" "D" THEN

  (*** The addition of d(8,2-j) with the scan of row 7 ***)

  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (6--15) THEN
  SUBGOAL_THEN
   `word_add (word_add stackpointer
               (word (528 + 16 * (9 * (j + 1) + 1))))
             (word 16):int64 =
    word_add stackpointer (word(528 + 16 * (9 * (j + 1) + 2)))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [P256_HMB_PTR_EQ_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM P256_HMB_DUP_JOIN]) THEN
  LOCAL_MIXADD_SCAN64_TAC `bf:int64` 16 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  SUBGOAL_THEN
   `represents_p256
     (group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u n) (2 - j) 8))
     (read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s16,
      read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s16,
      read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s16)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p256_hmb_u n`; `2 - j`] P256_HMB_ACC_DOUBLE_GROUP) THEN
    MP_TAC(SPECL [`p256_hmb_u n`; `2 - j`]
      P256_HMB_NO_DOUBLING_DOUBLE_GROUP) THEN
    REWRITE_TAC[GSYM P256_HMB_ZPOW_DOUBLE] THEN
    SUBGOAL_THEN `2 - j < 3 /\ 2 - j + 1 = 3 - j` (fun th -> REWRITE_TAC[th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P256_HMB_COMB_REPRESENTS2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Store d(7,2-j) as the table entry ***)

  P256_HMB_STORE_TAC P256_HMB_STOREENTRY_OUTER "s16" `p256_hmb_u n`
    (`7`,`2 - j`) (Some `0`) THEN
  SUBGOAL_THEN
   `represents2_p256
     (group_zpow p256_group G_256 (p256_hmb_comb (p256_hmb_u n) 7 (2 - j)))
     (read (memory :> bytes(word_add stackpointer (word 368),8 * 4)) s17,
      read (memory :> bytes(word_add stackpointer (word 400),8 * 4)) s17)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC P256_HMB_COMB_REPRESENTS2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The inner loop for position 2 - j ***)

  MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; P256_HMB_DUP1;
   MP (ARITH_RULE `j < 3 ==> 3 - (2 - j) = j + 1 /\ 4 - (2 - j) = (j + 1) + 1`)
      (ASSUME `j < 3`)]
     (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`; `p256_hmb_u n`;
             `2 - j`] P256_HMB_INNER)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC P256_MONTJSCALARMULBASE_EXEC "s18" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_hmb_sel_entry]) THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (19--19) THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[p256_hmb_sel_entry; P256_HMB_DUP1] THEN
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

let P256_HMB_POST_COMMON_TAC =
  ENSURES_INIT_TAC "s0" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_DUP1]) THEN
  P256_HMB_ABBREV_ACC_TAC "s0" "" THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_MONTJSCALARMULBASE_TABLE_LEMMA o
              check (p256_hmb_is_tabmem "s0")) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  ABBREV_TAC `gx = read (memory :> bytes (word_add (word tables)
     (word 40960),8 * 4)) s0` THEN
  ABBREV_TAC `gy = read (memory :> bytes (word_add (word tables)
     (word 40992),8 * 4)) s0` THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--8) THEN

  (*** The addition of -G to the accumulator, into the fixup point ***)

  LOCAL_MIXADD_SCAN1_TAC 9 THEN
  SUBGOAL_THEN
   `represents_p256
     (group_mul p256_group
       (group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u n) 0 0))
       (group_zpow p256_group G_256 (-- &1)))
     (read (memory :> bytes(word_add stackpointer (word 432),8 * 4)) s9,
      read (memory :> bytes(word_add stackpointer (word 464),8 * 4)) s9,
      read (memory :> bytes(word_add stackpointer (word 496),8 * 4)) s9)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P256_HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (*** The selection and the conditional negation ***)

  P256_HMB_ABBREV_ACCB_TAC "s9" THEN
  BIGNUM_LDIGITIZE_TAC "xa_"
   `read (memory :> bytes(word_add stackpointer (word 272),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "ya_"
   `read (memory :> bytes(word_add stackpointer (word 304),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "za_"
   `read (memory :> bytes(word_add stackpointer (word 336),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "xb_"
   `read (memory :> bytes(word_add stackpointer (word 432),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "yb_"
   `read (memory :> bytes(word_add stackpointer (word 464),8 * 4)) s9` THEN
  BIGNUM_LDIGITIZE_TAC "zb_"
   `read (memory :> bytes(word_add stackpointer (word 496),8 * 4)) s9` THEN
  ARM_ACCSTEPS_TAC P256_MONTJSCALARMULBASE_EXEC [40;42;43;45] (10--52) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let P256_HMB_POST_PLAIN_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let P256_HMB_POST_NEG_TAC yv =
  let yname = fst(dest_var yv) in
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (subst [yv,`y:num`] `y < p_256`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) && free_in yv (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "represents_p256"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[represents_p256] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (subst [yv,`y:num`]
   `bignum_of_wordlist [sum_s40; sum_s42; sum_s43; sum_s45] =
    p_256 - y`) SUBST1_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[p_256] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    EXPAND_TAC yname THEN
    REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC P256_HMB_REPRESENTS_NEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256];
    MP_TAC(SPEC `n:num` P256_HMB_FIXUP_GROUP) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`p256_group`; `G_256`] GROUP_ZPOW_0)] THEN
    REWRITE_TAC[P256_HMB_ZPOW_EQ] THEN MATCH_MP_TAC P256_HMB_NOT_CONG THEN
    REWRITE_TAC[INT_SUB_RZERO; INT_OF_NUM_LT; INT_OF_NUM_POW;
      INT_OF_NUM_LE] THEN
    MP_TAC(SPEC `n:num` P256_HMB_KF_LT) THEN
    MP_TAC(SPEC `n:num` P256_HMB_KF_EQ_0) THEN
    UNDISCH_TAC `p256_hmb_fold n` THEN REWRITE_TAC[p256_hmb_fold] THEN
    ARITH_TAC];;

let P256_HMB_MAIN_POST_TAC =
  REWRITE_TAC[ARITH_RULE `3 - 3 = 0`; P256_HMB_TRIPLE_BYTES] THEN
  REWRITE_TAC[GSYM(SPEC `n:num` P256_HMB_FINAL_GROUP)] THEN
  ASM_CASES_TAC `p256_hmb_even n` THEN ASM_CASES_TAC `p256_hmb_fold n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  P256_HMB_POST_COMMON_TAC THENL
   [P256_HMB_POST_NEG_TAC `YB:num`; P256_HMB_POST_PLAIN_TAC;
    P256_HMB_POST_NEG_TAC `YA:num`; P256_HMB_POST_PLAIN_TAC];;

(* ------------------------------------------------------------------------- *)
(* Correctness of the main body (from after the register pushes and stack    *)
(* allocation to just before the stack deallocation).                        *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x844)) /\
        ALL (nonoverlapping (stackpointer,1120))
            [(word pc,0x7e50); (word tables,41024); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x7e50)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_mc pc tables) /\
                  read PC s = word(pc + 0x1c) /\
                  bytes_loaded s (word tables)
                    p256_montjscalarmulbase_table_data /\
                  read SP s = word_add stackpointer (word 272) /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = word (pc + 0xbd4) /\
                  represents_p256 (group_pow p256_group G_256 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                      X29; X30] ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(stackpointer,1120)])`,
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MP_TAC(SPEC `n:num` P256_HMB_U_BOUNDS) THEN STRIP_TAC THEN
  ENSURES_WHILE_PUP_TAC `3` `pc + 0x9ac` `pc + 0xb08` p256_hmb_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; P256_HMB_MAIN_INIT_TAC; P256_HMB_MAIN_BODY_TAC;
    P256_HMB_MAIN_BACK_TAC P256_MONTJSCALARMULBASE_EXEC;
    P256_HMB_MAIN_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the subroutine, including the stack frame.                 *)
(* ------------------------------------------------------------------------- *)

let P256_MONTJSCALARMULBASE_SUBROUTINE_CORRECT = time prove
 (`!res scalar n tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x844)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
            [(word pc,0x7e50); (word tables,41024); (res,96); (scalar,32)] /\
        nonoverlapping (res,96) (word pc,0x7e50)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p256_montjscalarmulbase_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p256_montjscalarmulbase_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar] s /\
                  bignum_from_memory (scalar,4) s = n)
             (\s. read PC s = returnaddress /\
                  represents_p256 (group_pow p256_group G_256 n)
                       (bignum_triple_from_memory(res,4) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(res,96);
                      memory :> bytes(word_sub stackpointer (word 1216),1216)])`,
  REWRITE_TAC[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P256_MONTJSCALARMULBASE_EXEC]
      P256_MONTJSCALARMULBASE_CORRECT)
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1216);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety. The addresses depend only on the public  *)
(* pointers and the loop counters: every lookup scans a whole row.           *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,192))
               [(word pc,0x2864); (p1,96); (p2,64); (p3,96); (row,4096)] /\
           nonoverlapping (p3,96) (word pc,0x2864) /\
           nonoverlapping (p3,96) (row,4096)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p256_montjscalarmulbase_mixadd_scan64_mc /\
                    read PC s = word (pc + 0x8) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x2858) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,4096; stackpointer,192]
                          [p3,96; stackpointer,192]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,96);
                           memory :> bytes(stackpointer,192)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P256_MONTJSCALARMULBASE_MIXADD_SCAN64_EXEC));;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 208),208))
              [(word pc,0x2864); (p1,96); (p2,64); (p3,96); (row,4096)] /\
          nonoverlapping (p3,96) (word pc,0x2864) /\
          nonoverlapping (p3,96) (row,4096)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p256_montjscalarmulbase_mixadd_scan64_mc /\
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
                                (word_sub stackpointer (word 208))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,4096;
                           word_sub stackpointer (word 208),208]
                          [p3,96; word_sub stackpointer (word 208),208]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,96);
                  memory :> bytes(word_sub stackpointer (word 208),208)])`,
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_MIXADD_SCAN64_EXEC
   P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SAFE `[X19; X20]` 208 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,192))
               [(word pc,0x3264); (p1,96); (p2,64); (p3,96); (row,8192)] /\
           nonoverlapping (p3,96) (word pc,0x3264) /\
           nonoverlapping (p3,96) (row,8192)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p256_montjscalarmulbase_mixadd_scan128_mc /\
                    read PC s = word (pc + 0x8) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read X28 s = row /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x3258) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p3 p1 p2 row pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,8192; stackpointer,192]
                          [p3,96; stackpointer,192]))
               (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                           X11; X12; X13; X14; X15; X16; X17; X19; X20] ,,
                MAYCHANGE [Q0; Q1; Q2; Q3; Q16; Q17; Q18; Q19; Q22; Q23] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bytes(p3,96);
                           memory :> bytes(stackpointer,192)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     REWRITE_TAC[MODIFIABLE_SIMD_REGS; SOME_FLAGS] THEN
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P256_MONTJSCALARMULBASE_MIXADD_SCAN128_EXEC));;

let P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 row pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 208),208))
              [(word pc,0x3264); (p1,96); (p2,64); (p3,96); (row,8192)] /\
          nonoverlapping (p3,96) (word pc,0x3264) /\
          nonoverlapping (p3,96) (row,8192)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p256_montjscalarmulbase_mixadd_scan128_mc /\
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
                                (word_sub stackpointer (word 208))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,96; p2,64; row,8192;
                           word_sub stackpointer (word 208),208]
                          [p3,96; word_sub stackpointer (word 208),208]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,96);
                  memory :> bytes(word_sub stackpointer (word 208),208)])`,
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_MIXADD_SCAN128_EXEC
   P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SAFE `[X19; X20]` 208 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Safety of the main function. The event trace is split along the control   *)
(* flow as in p256_hmb_safe_events: the initialization (straight-line code   *)
(* with the two scan loops and the inner loop for round 3), then the outer   *)
(* loop over the rounds 2, 1, 0 with the inner loop nested in each           *)
(* iteration, then the final correction and the copy to the output.          *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_MIXADD_SAFE_TAC lab offset mc =
  fun n ->
    REMOVE_THEN lab (fun th ->
      ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,offset,mc,th)
        [`e:(uarch_event)list`; `read X0 s`; `read X1 s`; `read X2 s`;
         `read X28 s`;
         mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral offset);
         `read SP s`; `read X30 s`] n THENL
       [P256_HMB_EXISTS_E2_TAC; LABEL_TAC lab th]);;

let P256_HMB_MIXADD64_SAFE_TAC =
  P256_HMB_MIXADD_SAFE_TAC "H_MIXADD64_SAFE" p256_hmb_mixadd_scan64_offset
    p256_montjscalarmulbase_mixadd_scan64_mc;;

let P256_HMB_MIXADD128_SAFE_TAC =
  P256_HMB_MIXADD_SAFE_TAC "H_MIXADD128_SAFE" p256_hmb_mixadd_scan128_offset
    p256_montjscalarmulbase_mixadd_scan128_mc;;

let P256_HMB_JDOUBLE_SAFE_TAC n =
  REMOVE_THEN "H_JDOUBLE_SAFE" (fun th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (p256_hmb_mc,P256_MONTJSCALARMULBASE_EXEC,p256_hmb_jdouble_offset,
       p256_montjdouble_mc,th)
      [`e:(uarch_event)list`; `read X0 s`; `read X1 s`;
       mk_binop `(+):num->num->num` `pc:num`
                (mk_small_numeral p256_hmb_jdouble_offset);
       `read SP s`; `read X30 s`] n THENL
     [P256_HMB_EXISTS_E2_TAC; LABEL_TAC "H_JDOUBLE_SAFE" th]);;

(* The invariants: the outer loop, the inner loop for round 3, the two scan  *)
(* loops, the inner loop of the outer loop and the point after the doubling  *)
(* in the outer loop.                                                        *)

let p256_hmb_safe_outer_inv =
 `\i s. read SP s = word_add stackpointer (word 272) /\
        read X19 s = word tables /\
        read X20 s = word(3 - i) /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(688 + 144 * i))`;;

let p256_hmb_safe_ib0_inv =
 `\j s. read SP s = word_add stackpointer (word 272) /\
        read X19 s = word tables /\
        read X20 s = word 4 /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word(560 + 16 * j)) /\
        read X23 s = word(7 - j) /\
        read X28 s = word_add (word tables) (word(8192 + 4096 * j))`;;

let p256_hmb_safe_s64_inv =
 `\j s. read SP s = word_add stackpointer (word 272) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 560) /\
        read X0 s = word_add (word tables) (word(8192 + 64 * j)) /\
        read X3 s = word(64 - j)`;;

let p256_hmb_safe_s128_inv =
 `\j s. read SP s = word_add stackpointer (word 272) /\
        read X19 s = word tables /\
        read X21 s = res /\
        read X22 s = word_add stackpointer (word 544) /\
        read X0 s = word_add (word tables) (word(64 * j)) /\
        read X3 s = word(128 - j)`;;

let p256_hmb_safe_ib_inv =
  subst [`704 + 144 * i`,`b:num`]
  `\j s. read SP s = word_add stackpointer (word 272) /\
         read X19 s = word tables /\
         read X20 s = word(3 - i) /\
         read X21 s = res /\
         read X22 s = word_add stackpointer (word(b + 16 * j)) /\
         read X23 s = word(7 - j) /\
         read X28 s = word_add (word tables) (word(8192 + 4096 * j))`;;

let p256_hmb_safe_mid_inv =
 `\s. read SP s = word_add stackpointer (word 272) /\
      read X19 s = word tables /\
      read X20 s = word(3 - i) /\
      read X21 s = res /\
      read X22 s = word_add stackpointer (word(688 + 144 * i))`;;

(* The initialization, up to the outer loop. *)

let P256_HMB_SAFE_INIT_TAC =
  REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0xa74` `pc + 0xae4`
    p256_hmb_safe_ib0_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_EVENTS_WHILE_UP2_TAC `64` `pc + 0x92c` `pc + 0x958`
      p256_hmb_safe_s64_inv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ENSURES_EVENTS_WHILE_UP2_TAC `128` `pc + 0x87c` `pc + 0x8a8`
        p256_hmb_safe_s128_inv THEN
      REPEAT CONJ_TAC THENL
       [ARITH_TAC;
        REWRITE_TAC[ENUMERATEL_APPEND_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
        P256_HMB_SAFE_INIT_S128_TAC P256_MONTJSCALARMULBASE_EXEC;
        P256_HMB_SAFE_SCAN_BODY_TAC P256_MONTJSCALARMULBASE_EXEC `128`;
        P256_HMB_SAFE_STRAIGHT_TAC P256_MONTJSCALARMULBASE_EXEC 33];
      P256_HMB_SAFE_SCAN_BODY_TAC P256_MONTJSCALARMULBASE_EXEC `64`;
      P256_HMB_SAFE_STRAIGHT_TAC P256_MONTJSCALARMULBASE_EXEC 22];
    P256_HMB_SAFE_IB_BODY_TAC P256_MONTJSCALARMULBASE_EXEC
      P256_HMB_MIXADD64_SAFE_TAC `560`;
    P256_HMB_SAFE_POST_IB0_TAC P256_MONTJSCALARMULBASE_EXEC
      P256_HMB_MIXADD128_SAFE_TAC];;

let P256_HMB_SAFE_OBPRE2_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--10) THEN
  P256_HMB_MIXADD64_SAFE_TAC 11 THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (12--30) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [P256_HMB_PTR_EQ_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let P256_HMB_SAFE_OUTER_BODY_TAC =
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[ENUMERATEL_ADD1] THEN
  P256_HMB_POST_CONV_TAC(ONCE_REWRITE_CONV[P256_HMB_APPEND_REASSOC]) THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `7` `pc + 0xa74` `pc + 0xae4`
    p256_hmb_safe_ib_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    P256_HMB_POST_CONV_TAC(REWRITE_CONV[ENUMERATEL_APPEND_ZERO] THENC
                           ONCE_REWRITE_CONV[GSYM APPEND_ASSOC]) THEN
    ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xa00` p256_hmb_safe_mid_inv THEN
    CONJ_TAC THENL
     [P256_HMB_SAFE_OBPRE1_TAC P256_MONTJSCALARMULBASE_EXEC
        P256_HMB_JDOUBLE_SAFE_TAC;
      P256_HMB_SAFE_OBPRE2_TAC];
    P256_HMB_SAFE_IB_BODY_TAC P256_MONTJSCALARMULBASE_EXEC
      P256_HMB_MIXADD64_SAFE_TAC `704 + 144 * i`;
    P256_HMB_SAFE_OBPOST_TAC P256_MONTJSCALARMULBASE_EXEC
      P256_HMB_MIXADD128_SAFE_TAC];;

(* After the outer loop: the addition of -G for an even scalar, the          *)
(* negation for a folded scalar and the copy to the output.                  *)

let P256_HMB_SAFE_POST_TAC =
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (1--7) THEN
  P256_HMB_MIXADD64_SAFE_TAC 8 THEN
  ARM_STEPS_TAC P256_MONTJSCALARMULBASE_EXEC (9--51) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let full_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`41024`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmulbase" subroutine_signatures)
    P256_MONTJSCALARMULBASE_CORRECT
    P256_MONTJSCALARMULBASE_EXEC;;

let P256_MONTJSCALARMULBASE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x844)) /\
           ALL (nonoverlapping (stackpointer,1120))
               [(word pc,0x7e50); (word tables,41024); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x7e50)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p256_montjscalarmulbase_mc pc tables) /\
                    read PC s = word(pc + 0x1c) /\
                    bytes_loaded s (word tables)
                      p256_montjscalarmulbase_table_data /\
                    read SP s = word_add stackpointer (word 272) /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = word(pc + 0xbd4) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc stackpointer /\
                         memaccess_inbounds e2
                          [scalar,32; res,96; stackpointer,1120;
                           word tables,41024]
                          [res,96; stackpointer,1120]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                           X29; X30] ,,
                MAYCHANGE [memory :> bytes(res,96);
                           memory :> bytes(stackpointer,1120)])`,
  ASSERT_CONCL_TAC full_spec THEN

  (* The safety theorems of the three subroutines, assumed first to keep the
     introduction of metavariables in the right order. *)

  ASSUME_CALLEE_SAFETY_TAILED_TAC P256_MONTJDOUBLE_SUBROUTINE_SAFE
    "H_JDOUBLE_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P256_MONTJSCALARMULBASE_MIXADD_SCAN64_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD64_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC
    P256_MONTJSCALARMULBASE_MIXADD_SCAN128_SAFE_SUBROUTINE_LEMMA
    "H_MIXADD128_SAFE" THEN

  CONCRETIZE_F_EVENTS_TAC p256_hmb_safe_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; ALL;
              SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA] THEN

  (*** The outer loop over the rounds 2, 1, 0 ***)

  ENSURES_EVENTS_WHILE_UP2_TAC `3` `pc + 0x9ac` `pc + 0xb0c`
    p256_hmb_safe_outer_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; P256_HMB_SAFE_INIT_TAC; P256_HMB_SAFE_OUTER_BODY_TAC;
    P256_HMB_SAFE_POST_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Safety of the subroutine, including the stack frame.                      *)
(* ------------------------------------------------------------------------- *)

let full_subr_spec,_ = mk_safety_spec
    ~readonly_objects:[`word tables:int64`,`41024`]
    ~keep_maychanges:true
    (assoc "p256_montjscalarmulbase" subroutine_signatures)
    P256_MONTJSCALARMULBASE_SUBROUTINE_CORRECT
    P256_MONTJSCALARMULBASE_EXEC;;

let P256_MONTJSCALARMULBASE_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e res scalar tables pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           adrp_within_bounds (word tables) (word(pc + 0x844)) /\
           ALL (nonoverlapping (word_sub stackpointer (word 1216),1216))
               [(word pc,0x7e50); (word tables,41024); (res,96);
                (scalar,32)] /\
           nonoverlapping (res,96) (word pc,0x7e50)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      (p256_montjscalarmulbase_mc pc tables) /\
                    read PC s = word pc /\
                    bytes_loaded s (word tables)
                      p256_montjscalarmulbase_table_data /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [res; scalar] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events scalar res tables pc
                                (word_sub stackpointer (word 1216))
                                returnaddress /\
                         memaccess_inbounds e2
                          [scalar,32; res,96;
                           word_sub stackpointer (word 1216),1216;
                           word tables,41024]
                          [res,96; word_sub stackpointer (word 1216),1216]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(res,96);
                  memory :> bytes(word_sub stackpointer (word 1216),1216)])`,
  ASSERT_CONCL_TAC full_subr_spec THEN
  REWRITE_TAC[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
              fst P256_MONTJSCALARMULBASE_EXEC] THEN
  ARM_ADD_RETURN_STACK_TAC P256_MONTJSCALARMULBASE_EXEC
   (REWRITE_RULE[P256_MONTJSCALARMULBASE_BYTES_LOADED_DATA;
                 fst P256_MONTJSCALARMULBASE_EXEC]
    P256_MONTJSCALARMULBASE_SAFE)
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 1216 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
