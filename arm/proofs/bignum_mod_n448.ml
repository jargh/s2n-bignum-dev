(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Reduction modulo n_448, the order of the edwards448 basepoint.            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_mod_n448.o";;
 ****)

let bignum_mod_n448_mc =
  define_assert_from_elf "bignum_mod_n448_mc" "arm/curve448/bignum_mod_n448.o"
[
  0xa9bf53f3;       (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  0xf1001c3f;       (* arm_CMP X1 (rvalue (word 7)) *)
  0x54000342;       (* arm_BCS (word 104) *)
  0xaa1f03e3;       (* arm_MOV X3 XZR *)
  0xaa1f03e4;       (* arm_MOV X4 XZR *)
  0xaa1f03e5;       (* arm_MOV X5 XZR *)
  0xaa1f03e6;       (* arm_MOV X6 XZR *)
  0xaa1f03e7;       (* arm_MOV X7 XZR *)
  0xaa1f03e8;       (* arm_MOV X8 XZR *)
  0xaa1f03e9;       (* arm_MOV X9 XZR *)
  0xb4000de1;       (* arm_CBZ X1 (word 444) *)
  0xf9400043;       (* arm_LDR X3 X2 (Immediate_Offset (word 0)) *)
  0xf1000421;       (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  0x54000d80;       (* arm_BEQ (word 432) *)
  0xf9400444;       (* arm_LDR X4 X2 (Immediate_Offset (word 8)) *)
  0xf1000421;       (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  0x54000d20;       (* arm_BEQ (word 420) *)
  0xf9400845;       (* arm_LDR X5 X2 (Immediate_Offset (word 16)) *)
  0xf1000421;       (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  0x54000cc0;       (* arm_BEQ (word 408) *)
  0xf9400c46;       (* arm_LDR X6 X2 (Immediate_Offset (word 24)) *)
  0xf1000421;       (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  0x54000c60;       (* arm_BEQ (word 396) *)
  0xf9401047;       (* arm_LDR X7 X2 (Immediate_Offset (word 32)) *)
  0xf1000421;       (* arm_SUBS X1 X1 (rvalue (word 1)) *)
  0x54000c00;       (* arm_BEQ (word 384) *)
  0xf9401448;       (* arm_LDR X8 X2 (Immediate_Offset (word 40)) *)
  0x1400005e;       (* arm_B (word 376) *)
  0xd1001c21;       (* arm_SUB X1 X1 (rvalue (word 7)) *)
  0xd37df02e;       (* arm_LSL X14 X1 3 *)
  0x8b0201ce;       (* arm_ADD X14 X14 X2 *)
  0xa94011c3;       (* arm_LDP X3 X4 X14 (Immediate_Offset (iword (&0))) *)
  0xa94119c5;       (* arm_LDP X5 X6 X14 (Immediate_Offset (iword (&16))) *)
  0xa94221c7;       (* arm_LDP X7 X8 X14 (Immediate_Offset (iword (&32))) *)
  0xf94019c9;       (* arm_LDR X9 X14 (Immediate_Offset (word 48)) *)
  0xd29d868a;       (* arm_MOV X10 (rvalue (word 60468)) *)
  0xf2aa53ca;       (* arm_MOVK X10 (word 21150) 16 *)
  0xf2deb6aa;       (* arm_MOVK X10 (word 62901) 32 *)
  0xf2ee438a;       (* arm_MOVK X10 (word 29212) 48 *)
  0xd298556b;       (* arm_MOV X11 (rvalue (word 49835)) *)
  0xf2b91d2b;       (* arm_MOVK X11 (word 51433) 16 *)
  0xf2dec6ab;       (* arm_MOVK X11 (word 63029) 32 *)
  0xf2ef498b;       (* arm_MOVK X11 (word 31308) 48 *)
  0xd284b7ec;       (* arm_MOV X12 (rvalue (word 9663)) *)
  0xf2a894ec;       (* arm_MOVK X12 (word 17575) 16 *)
  0xf2d25b2c;       (* arm_MOVK X12 (word 37593) 32 *)
  0xf2fdd88c;       (* arm_MOVK X12 (word 61124) 48 *)
  0xd28e0b0d;       (* arm_MOV X13 (rvalue (word 28760)) *)
  0xf2a19aed;       (* arm_MOVK X13 (word 3287) 16 *)
  0xf2c0004d;       (* arm_MOVK X13 (word 2) 32 *)
  0xb4000421;       (* arm_CBZ X1 (word 132) *)
  0x9b0a7d2e;       (* arm_MUL X14 X9 X10 *)
  0x9bca7d2f;       (* arm_UMULH X15 X9 X10 *)
  0x9b0b7d34;       (* arm_MUL X20 X9 X11 *)
  0x9bcb7d30;       (* arm_UMULH X16 X9 X11 *)
  0xab1401ef;       (* arm_ADDS X15 X15 X20 *)
  0x9b0c7d34;       (* arm_MUL X20 X9 X12 *)
  0x9bcc7d31;       (* arm_UMULH X17 X9 X12 *)
  0xba140210;       (* arm_ADCS X16 X16 X20 *)
  0x9b0d7d34;       (* arm_MUL X20 X9 X13 *)
  0x9bcd7d33;       (* arm_UMULH X19 X9 X13 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9a1f0273;       (* arm_ADC X19 X19 XZR *)
  0xd1000421;       (* arm_SUB X1 X1 (rvalue (word 1)) *)
  0xf8617854;       (* arm_LDR X20 X2 (Shiftreg_Offset X1 3) *)
  0xab0e028e;       (* arm_ADDS X14 X20 X14 *)
  0xba0f006f;       (* arm_ADCS X15 X3 X15 *)
  0xba100090;       (* arm_ADCS X16 X4 X16 *)
  0xba1100b1;       (* arm_ADCS X17 X5 X17 *)
  0xba1300d3;       (* arm_ADCS X19 X6 X19 *)
  0xba1f00f4;       (* arm_ADCS X20 X7 XZR *)
  0xba1f0109;       (* arm_ADCS X9 X8 XZR *)
  0x9a9f2143;       (* arm_CSEL X3 X10 XZR Condition_CS *)
  0x9a9f2164;       (* arm_CSEL X4 X11 XZR Condition_CS *)
  0x9a9f2185;       (* arm_CSEL X5 X12 XZR Condition_CS *)
  0x9a9f21a6;       (* arm_CSEL X6 X13 XZR Condition_CS *)
  0xab0301c3;       (* arm_ADDS X3 X14 X3 *)
  0xba0401e4;       (* arm_ADCS X4 X15 X4 *)
  0xba050205;       (* arm_ADCS X5 X16 X5 *)
  0xba060226;       (* arm_ADCS X6 X17 X6 *)
  0x9a1f0267;       (* arm_ADC X7 X19 XZR *)
  0xaa1403e8;       (* arm_MOV X8 X20 *)
  0xb5fffc21;       (* arm_CBNZ X1 (word 2097028) *)
  0x93ca096a;       (* arm_EXTR X10 X11 X10 2 *)
  0x93cb098b;       (* arm_EXTR X11 X12 X11 2 *)
  0x93cc09ac;       (* arm_EXTR X12 X13 X12 2 *)
  0xd342fdad;       (* arm_LSR X13 X13 2 *)
  0xd37efd2e;       (* arm_LSR X14 X9 62 *)
  0x9240f529;       (* arm_AND X9 X9 (rvalue (word 4611686018427387903)) *)
  0x9b0a7dcf;       (* arm_MUL X15 X14 X10 *)
  0x9bca7dd0;       (* arm_UMULH X16 X14 X10 *)
  0x9b0b7dd4;       (* arm_MUL X20 X14 X11 *)
  0x9bcb7dd1;       (* arm_UMULH X17 X14 X11 *)
  0xab140210;       (* arm_ADDS X16 X16 X20 *)
  0x9b0c7dd4;       (* arm_MUL X20 X14 X12 *)
  0x9bcc7dd3;       (* arm_UMULH X19 X14 X12 *)
  0xba140231;       (* arm_ADCS X17 X17 X20 *)
  0x9b0d7dd4;       (* arm_MUL X20 X14 X13 *)
  0x9a140273;       (* arm_ADC X19 X19 X20 *)
  0xab0f0063;       (* arm_ADDS X3 X3 X15 *)
  0xba100084;       (* arm_ADCS X4 X4 X16 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba1300c6;       (* arm_ADCS X6 X6 X19 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0xd2f80014;       (* arm_MOVZ X20 (word 49152) 48 *)
  0xab0a006a;       (* arm_ADDS X10 X3 X10 *)
  0xba0b008b;       (* arm_ADCS X11 X4 X11 *)
  0xba0c00ac;       (* arm_ADCS X12 X5 X12 *)
  0xba0d00cd;       (* arm_ADCS X13 X6 X13 *)
  0xba1f00ef;       (* arm_ADCS X15 X7 XZR *)
  0xba1f0110;       (* arm_ADCS X16 X8 XZR *)
  0xba140131;       (* arm_ADCS X17 X9 X20 *)
  0x9a832143;       (* arm_CSEL X3 X10 X3 Condition_CS *)
  0x9a842164;       (* arm_CSEL X4 X11 X4 Condition_CS *)
  0x9a852185;       (* arm_CSEL X5 X12 X5 Condition_CS *)
  0x9a8621a6;       (* arm_CSEL X6 X13 X6 Condition_CS *)
  0x9a8721e7;       (* arm_CSEL X7 X15 X7 Condition_CS *)
  0x9a882208;       (* arm_CSEL X8 X16 X8 Condition_CS *)
  0x9a892229;       (* arm_CSEL X9 X17 X9 Condition_CS *)
  0xa9001003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  0xa9022007;       (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001809;       (* arm_STR X9 X0 (Immediate_Offset (word 48)) *)
  0xa8c153f3;       (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MOD_N448_EXEC = ARM_MK_EXEC_RULE bignum_mod_n448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

let VAL_WORD_CSEL_0 = prove
 (`!b k. val(if b then word k else word 0:int64) = bitval b * k MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; VAL_WORD_0; VAL_WORD; DIMINDEX_64]);;

let N448_FOLD_LEMMA = prove
 (`!l t b blo bhi clo cf cc k.
        l < 2 EXP 448 /\ t < 2 EXP 290 /\ k < 2 EXP 226 /\
        b = blo + 2 EXP 320 * bhi /\ blo < 2 EXP 320 /\
        b + 2 EXP 448 * bitval cf = l + t /\
        clo + 2 EXP 320 * bitval cc = blo + bitval cf * k
        ==> clo + 2 EXP 320 * bhi + 2 EXP 448 * bitval cf =
            l + t + bitval cf * k`,
  REPEAT GEN_TAC THEN
  BOOL_CASES_TAC `cf:bool` THEN BOOL_CASES_TAC `cc:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

let CONG_STEP_LEMMA = prove
 (`!a q p m h w e. (m == h) (mod p) /\ a + q * p = w + e * m
                   ==> (a == e * h + w) (mod p)`,
  NUMBER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final reduction of [d6;...;d0] < 2^448 modulo n_448, from the label   *)
(* "final" (with the digits of 4 * c in X10..X13) until after the stores,    *)
(* that is k + 42 instructions.                                              *)
(* ------------------------------------------------------------------------- *)

let N448_FINAL_TAC execth k =
  let sn i = "sum_s" ^ string_of_int (k + i)
  and cn i = "carry_s" ^ string_of_int (k + i)
  and ml i = "mullo_s" ^ string_of_int (k + i) in
  let tm s = parse_term s in
  let tword = tm("bignum_of_wordlist[" ^ ml 7 ^ ";" ^ sn 11 ^ ";" ^
                 sn 14 ^ ";" ^ sn 16 ^ "]")
  and vlist = "[" ^ String.concat ";" (map sn (17--23)) ^ "]"
  and wcarry = tm(cn 31 ^ ":bool") in
  let vword = tm("bignum_of_wordlist" ^ vlist) in
  let qtm = `&(val(word_ushr (d6:int64) 62)):real` in
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) [7;9;11;12;14;15;16])
                   (1--(k+16)) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`(&):num->real`,tword),
                      mk_binop `( * ):real->real->real` qtm
                       `&13818066809895115352007386748515426880336692474882178609894547503885:real`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a + b * (c + d * (e + f * (g + h * &0))):real = x
    ==> a = x - b * c - b * d * e - b * d * f * g`) o
   REWRITE_RULE[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] o
   check (is_eq o concl)) THEN
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) (17--23))
                   ((k+17)--(k+23)) THEN
  SUBGOAL_THEN
   `&(val(word_and (d6:int64) (word 4611686018427387903))):real =
    &(val d6) - &2 pow 62 * &(val(word_ushr d6 62))`
  ASSUME_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(`(&):num->real`,vword),
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]) -
      &(val(word_ushr (d6:int64) 62)) * &n_448`))
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_and d6 (word 4611686018427387903)]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 7,`:int64`)))
      then REWRITE_TAC[th] else NO_TAC) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = mk_comb(`(&):num->real`,
                                   mk_comb(`val:int64->num`,
                                           mk_var(ml 7,`:int64`)))
      then ALL_TAC else NO_TAC)] THEN
  ABBREV_TAC (mk_eq(`v:num`,vword)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v < 2 * n_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&(bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]):real =
      &(bignum_of_wordlist
        [d0;d1;d2;d3;d4;d5;word_and d6 (word 4611686018427387903)]) +
      &2 pow 446 * &(val(word_ushr (d6:int64) 62))`
    SUBST1_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  DISCH_TAC THEN
  ARM_ACCSTEPS_TAC execth (map (fun i -> k + i) (25--31))
                   ((k+24)--(k+31)) THEN
  SUBGOAL_THEN (mk_iff(wcarry,`n_448 <= v`)) ASSUME_TAC THENL
   [SUBGOAL_THEN
     `n_448 <= v <=> 2 EXP 448 <= v + (2 EXP 448 - n_448)`
    SUBST1_TAC THENL [REWRITE_TAC[n_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "v" THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC execth ((k+32)--(k+42)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC ("s" ^ string_of_int(k+42)) THEN
  UNDISCH_TAC
   `v + val (word_ushr (d6:int64) 62) * n_448 =
    bignum_of_wordlist[d0;d1;d2;d3;d4;d5;d6]` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [`v:num`; `n_448`] MOD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC `n_448 <= v` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "v" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[n_448] THEN REAL_ARITH_TAC;;

let BIGNUM_MOD_N448_CORRECT = time prove
 (`!z k x n pc.
      nonoverlapping (word pc,0x1fc) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_n448_mc /\
                read PC s = word(pc + 0x4) /\
                C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read PC s = word (pc + 0x1f4) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  X_GEN_TAC `z:int64` THEN W64_GEN_TAC `k:num` THEN
  MAP_EVERY X_GEN_TAC [`x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  BIGNUM_TERMRANGE_TAC `k:num` `n:num` THEN

  (*** The short path for k < 7, where the input is already reduced ***)

  ASM_CASES_TAC `k < 7` THENL
   [SUBGOAL_THEN `n MOD n_448 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      TRANS_TAC LTE_TRANS `2 EXP (64 * k)` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC LE_TRANS `2 EXP (64 * 6)` THEN
      ASM_REWRITE_TAC[LE_EXP; n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    BIGNUM_DIGITIZE_TAC "n_" `read(memory :> bytes(x,8 * 7)) s0` THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `k < 7 ==> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6`)) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    EXPAND_TAC "n" THEN CONV_TAC(ONCE_DEPTH_CONV BIGNUM_EXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THENL
     [ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--14);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--17);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--20);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--23);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--26);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--29);
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--31)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT])] THEN

  (*** The main path: get to the final reduction with a congruent state ***)

  ENSURES_SEQUENCE_TAC `pc + 0x14c`
   `\s. read X0 s = z /\
        read X10 s = word 0x721cf5b5529eec34 /\
        read X11 s = word 0x7a4cf635c8e9c2ab /\
        read X12 s = word 0xeec492d944a725bf /\
        read X13 s = word 0x20cd77058 /\
        (bignum_of_wordlist
          [read X3 s; read X4 s; read X5 s; read X6 s;
           read X7 s; read X8 s; read X9 s] == n) (mod n_448)` THEN
  CONJ_TAC THENL
   [ENSURES_SEQUENCE_TAC `pc + 0xc8`
     `\s. bignum_from_memory(x,k) s = n /\
          read X0 s = z /\
          read X2 s = x /\
          read X1 s = word(k - 7) /\
          read X10 s = word 0x721cf5b5529eec34 /\
          read X11 s = word 0x7a4cf635c8e9c2ab /\
          read X12 s = word 0xeec492d944a725bf /\
          read X13 s = word 0x20cd77058 /\
          bignum_of_wordlist
           [read X3 s; read X4 s; read X5 s; read X6 s;
            read X7 s; read X8 s; read X9 s] = highdigits n (k - 7)` THEN
    CONJ_TAC THENL

     [(*** Loading the top 7 digits and the constant 4 * c ***)

      ABBREV_TAC `j = k - 7` THEN VAL_INT64_TAC `j:num` THEN
      SUBGOAL_THEN `word_sub (word k) (word 7):int64 = word j` ASSUME_TAC THENL
       [SUBST1_TAC(SYM(ASSUME `k - 7 = j`)) THEN
        REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[highdigits] THEN
      REWRITE_TAC[GSYM BIGNUM_FROM_MEMORY_BYTES; BIGNUM_FROM_MEMORY_DIV] THEN
      ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
      SUBST1_TAC(SYM(ASSUME `k - 7 = j`)) THEN
      ASM_SIMP_TAC[ARITH_RULE `7 <= k ==> k - (k - 7) = 7`] THEN
      ABBREV_TAC `m = bignum_from_memory(word_add x (word (8 * j)),7) s0` THEN
      SUBGOAL_THEN `m < 2 EXP (64 * 7)` ASSUME_TAC THENL
       [EXPAND_TAC "m" THEN REWRITE_TAC[BIGNUM_FROM_MEMORY_BOUND]; ALL_TAC] THEN
      RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV)) THEN
      BIGNUM_LDIGITIZE_TAC "m_"
       `read (memory :> bytes (word_add x (word(8 * j)),8 * 7)) s0` THEN
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--5) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
       `word_add (word_shl (word j) 3) x = word_add x (word(8 * j))`]) THEN
      ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (6--24) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN

    (*** The case k = 7, where there are no loop iterations ***)

    FIRST_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o MATCH_MP (ARITH_RULE
     `7 <= k ==> k = 7 \/ 7 < k`)) THENL
     [GHOST_INTRO_TAC `d0:int64` `read X3` THEN
      GHOST_INTRO_TAC `d1:int64` `read X4` THEN
      GHOST_INTRO_TAC `d2:int64` `read X5` THEN
      GHOST_INTRO_TAC `d3:int64` `read X6` THEN
      GHOST_INTRO_TAC `d4:int64` `read X7` THEN
      GHOST_INTRO_TAC `d5:int64` `read X8` THEN
      GHOST_INTRO_TAC `d6:int64` `read X9` THEN
      REWRITE_TAC[SUB_REFL; HIGHDIGITS_0] THEN
      ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONG_REFL];
      ALL_TAC] THEN

    (*** The main loop, keeping the state congruent to highdigits n i ***)

    SUBGOAL_THEN `0 < k - 7 /\ ~(k - 7 = 0)` STRIP_ASSUME_TAC THENL
     [SIMPLE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_WHILE_DOWN_TAC `k - 7` `pc + 0xcc` `pc + 0x148`
     `\i s. bignum_from_memory(x,k) s = n /\
            read X0 s = z /\
            read X2 s = x /\
            read X1 s = word i /\
            read X10 s = word 0x721cf5b5529eec34 /\
            read X11 s = word 0x7a4cf635c8e9c2ab /\
            read X12 s = word 0xeec492d944a725bf /\
            read X13 s = word 0x20cd77058 /\
            (bignum_of_wordlist
              [read X3 s; read X4 s; read X5 s; read X6 s;
               read X7 s; read X8 s; read X9 s] == highdigits n i)
            (mod n_448)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [VAL_INT64_TAC `k - 7` THEN REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
      ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[CONG_REFL];
      ALL_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `i:num` THEN
      ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
      ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      GHOST_INTRO_TAC `d0:int64` `read X3` THEN
      GHOST_INTRO_TAC `d1:int64` `read X4` THEN
      GHOST_INTRO_TAC `d2:int64` `read X5` THEN
      GHOST_INTRO_TAC `d3:int64` `read X6` THEN
      GHOST_INTRO_TAC `d4:int64` `read X7` THEN
      GHOST_INTRO_TAC `d5:int64` `read X8` THEN
      GHOST_INTRO_TAC `d6:int64` `read X9` THEN
      REWRITE_TAC[HIGHDIGITS_0] THEN
      ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN

    (*** One iteration: fold the top digit back as m6 * 4 * c ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN VAL_INT64_TAC `i:num` THEN
    GHOST_INTRO_TAC `m0:int64` `read X3` THEN
    GHOST_INTRO_TAC `m1:int64` `read X4` THEN
    GHOST_INTRO_TAC `m2:int64` `read X5` THEN
    GHOST_INTRO_TAC `m3:int64` `read X6` THEN
    GHOST_INTRO_TAC `m4:int64` `read X7` THEN
    GHOST_INTRO_TAC `m5:int64` `read X8` THEN
    GHOST_INTRO_TAC `m6:int64` `read X9` THEN
    GLOBALIZE_PRECONDITION_TAC THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `w:int64 = word(bigdigit n i)` THEN
    SUBGOAL_THEN `bigdigit n i = val(w:int64)` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64; BIGDIGIT_BOUND];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    ARM_ACCSTEPS_TAC BIGNUM_MOD_N448_EXEC [1;3;5;6;8;9;11;12] (1--12) THEN
    SUBGOAL_THEN
     `bignum_of_wordlist[mullo_s1;sum_s5;sum_s8;sum_s11;sum_s12] =
      val(m6:int64) *
      0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
      MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
      MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN
      REWRITE_TAC[INTEGER_CLOSED] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REPEAT CONJ_TAC THENL
       [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
    VAL_INT64_TAC `i + 1` THEN
    ASSUME_TAC(SPEC `i:num` WORD_INDEX_WRAP) THEN
    SUBGOAL_THEN `i:num < k` ASSUME_TAC THENL [SIMPLE_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`k:num`; `x:int64`; `s12:armstate`; `i:num`]
          BIGDIGIT_BIGNUM_FROM_MEMORY) THEN
    ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    DISCH_THEN(MP_TAC o AP_TERM `word:num->int64` o SYM) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN DISCH_TAC THEN
    ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [13] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`]) THEN
    ARM_ACCSTEPS_TAC BIGNUM_MOD_N448_EXEC
     [15;16;17;18;19;20;21;26;27;28;29;30] (14--31) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_CSEL_0]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_RED_CONV ORELSEC NUM_EXP_CONV))) THEN
    SUBGOAL_THEN
     `bignum_of_wordlist
       [sum_s15;sum_s16;sum_s17;sum_s18;sum_s19;sum_s20;sum_s21] +
      2 EXP 448 * bitval carry_s21 =
      (val(w:int64) + 2 EXP 64 * bignum_of_wordlist[m0;m1;m2;m3;m4;m5]) +
      bignum_of_wordlist[mullo_s1;sum_s5;sum_s8;sum_s11;sum_s12]`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `bignum_of_wordlist [sum_s26;sum_s27;sum_s28;sum_s29;sum_s30] +
      2 EXP 320 * bitval carry_s30 =
      bignum_of_wordlist[sum_s15;sum_s16;sum_s17;sum_s18;sum_s19] +
      bitval carry_s21 *
      0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_CLAUSES;
                  bignum_of_wordlist] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE o
        map (CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM REAL_OF_NUM_MUL])))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN
    MP_TAC(SPECL
     [`val(w:int64) + 2 EXP 64 * bignum_of_wordlist[m0;m1;m2;m3;m4;m5]`;
      `bignum_of_wordlist[mullo_s1;sum_s5;sum_s8;sum_s11;sum_s12]`;
      `bignum_of_wordlist
        [sum_s15;sum_s16;sum_s17;sum_s18;sum_s19;sum_s20;sum_s21]`;
      `bignum_of_wordlist[sum_s15;sum_s16;sum_s17;sum_s18;sum_s19]`;
      `bignum_of_wordlist[sum_s20;sum_s21]`;
      `bignum_of_wordlist[sum_s26;sum_s27;sum_s28;sum_s29;sum_s30]`;
      `carry_s21:bool`; `carry_s30:bool`;
      `0x20cd77058eec492d944a725bf7a4cf635c8e9c2ab721cf5b5529eec34`]
     N448_FOLD_LEMMA) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                    bignum_of_wordlist] THEN BOUNDER_TAC[];
        FIRST_ASSUM(fun th ->
          if is_eq(concl th) &&
             lhand(concl th) =
             `bignum_of_wordlist[mullo_s1;sum_s5;sum_s8;sum_s11;sum_s12]`
          then SUBST1_TAC th else NO_TAC) THEN
        MP_TAC(SPEC `m6:int64` VAL_BOUND_64) THEN ARITH_TAC;
        CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC;
        REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_CLAUSES;
                    bignum_of_wordlist] THEN BOUNDER_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC] THEN
    ONCE_REWRITE_TAC[HIGHDIGITS_STEP] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_STEP_LEMMA THEN
    EXISTS_TAC `4 * (val(m6:int64) + bitval carry_s21)` THEN
    EXISTS_TAC `bignum_of_wordlist[m0;m1;m2;m3;m4;m5;m6]` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      is_eq c &&
      (can (find_term ((=) `carry_s21:bool`)) c ||
       lhand c =
       `bignum_of_wordlist[mullo_s1;sum_s5;sum_s8;sum_s11;sum_s12]`)))) THEN
    REWRITE_TAC[bignum_of_wordlist; n_448] THEN ARITH_TAC;

    (*** The final reduction of the state ***)

    GHOST_INTRO_TAC `d0:int64` `read X3` THEN
    GHOST_INTRO_TAC `d1:int64` `read X4` THEN
    GHOST_INTRO_TAC `d2:int64` `read X5` THEN
    GHOST_INTRO_TAC `d3:int64` `read X6` THEN
    GHOST_INTRO_TAC `d4:int64` `read X7` THEN
    GHOST_INTRO_TAC `d5:int64` `read X8` THEN
    GHOST_INTRO_TAC `d6:int64` `read X9` THEN
    GLOBALIZE_PRECONDITION_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [CONG]) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
    N448_FINAL_TAC BIGNUM_MOD_N448_EXEC 0]);;

let BIGNUM_MOD_N448_SUBROUTINE_CORRECT = time prove
 (`!z k x n pc stackpointer returnaddress.
      aligned 16 stackpointer /\
      ALL (nonoverlapping (word_sub stackpointer (word 16),16))
          [(word pc,0x1fc); (x,8 * val k); (z,8 * 7)] /\
      nonoverlapping (word pc,0x1fc) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_n448_mc /\
                read PC s = word pc /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; k; x] s /\
                bignum_from_memory (x,val k) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`,
  ARM_ADD_RETURN_STACK_TAC BIGNUM_MOD_N448_EXEC BIGNUM_MOD_N448_CORRECT
    `[X19;X20]` 16);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mod_n448" subroutine_signatures)
    BIGNUM_MOD_N448_CORRECT
    BIGNUM_MOD_N448_EXEC;;
let BIGNUM_MOD_N448_SAFE = time prove
 (`exists f_events.
       forall e z k x pc.
           nonoverlapping (word pc,508) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mod_n448_mc /\
                    read PC s = word (pc + 4) /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s.
                    read PC s = word (pc + 500) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z k pc /\
                         memaccess_inbounds e2 [x,val k * 8; z,56] [z,56]))
               (MAYCHANGE
                [PC; X1; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13;
                 X14; X15; X16; X17; X19; X20] ,,
                MAYCHANGE SOME_FLAGS ,,
                MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum (z,7)])`,
  ASSERT_CONCL_TAC full_spec THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(x:int64) (z:int64) (k:int64) (pc:num).
      if val k = 0 then
        f_ev_k0 x z k pc
      else if val k = 1 then
        f_ev_k1 x z k pc
      else if val k = 2 then
        f_ev_k2 x z k pc
      else if val k = 3 then
        f_ev_k3 x z k pc
      else if val k = 4 then
        f_ev_k4 x z k pc
      else if val k = 5 then
        f_ev_k5 x z k pc
      else if val k = 6 then
        f_ev_k6 x z k pc
      else
        APPEND
          (if val k = 7 then
            f_ev_7 x z k pc
           else APPEND
            (f_ev_loop_post x z k pc)
            (APPEND
              (ENUMERATEL (val k - 7) (f_ev_loop x z k pc))
              (f_ev_loop_pre x z k pc)))
          (f_ev_1 x z k pc)
      :(uarch_event) list` THEN

  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN

  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  REPEAT STRIP_TAC THEN

  ABBREV_TAC `k' = val (k:int64)` THEN
  SUBGOAL_THEN `k' < 2 EXP 64` ASSUME_TAC THENL [
    EXPAND_TAC "k'" THEN MATCH_ACCEPT_TAC VAL_BOUND_64; ALL_TAC
  ] THEN

  (*** The short path for k < 7 ***)

  ASM_CASES_TAC `k' < 7` THENL [
    FIRST_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
      `k < 7 ==> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6`)) THEN
    STRIP_TAC THENL [
      ASM_REWRITE_TAC[ARITH] THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--14) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--17) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--20) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--23) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--26) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--29) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC;

      ASM_REWRITE_TAC[ARITH] THEN
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      ARM_SIM_TAC BIGNUM_MOD_N448_EXEC (1--31) THEN
      DISCHARGE_SAFETY_PROPERTY_TAC
    ];

    ALL_TAC
  ] THEN

  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
    `~(k < 7) ==> ~(k = 0) /\ ~(k = 1) /\ ~(k = 2) /\ ~(k = 3) /\
                  ~(k = 4) /\ ~(k = 5) /\ ~(k = 6)`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [NOT_LT] o
    check (is_neg o concl)) THEN

  (*** Loading the top 7 digits and the constant 4 * c ***)

  ENSURES_EVENTS_SEQUENCE_TAC `pc + 0xc8`
   `\s. read X0 s = z /\
        read X2 s = x /\
        read X1 s = word(k' - 7)` THEN CONJ_TAC THENL [
    ARM_SIM_TAC ~canonicalize_pc_diff:false
      BIGNUM_MOD_N448_EXEC (1--24) THEN
    CONJ_TAC THENL [
      IMP_REWRITE_TAC[GSYM WORD_SUB2] THEN
      EXPAND_TAC "k'" THEN ASM_REWRITE_TAC[WORD_VAL] THEN ASM_ARITH_TAC;
      ALL_TAC
    ] THEN
    SUBGOAL_THEN
      `word_add (word_shl (word_sub k (word 7)) 3) x:int64 =
       word_add x (word (8 * (k' - 7)))` MP_TAC THENL [
      SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
      IMP_REWRITE_TAC[WORD_SUB2] THEN CONV_TAC WORD_RULE;
      ALL_TAC
    ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
    REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC
  ] THEN

  (*** The k = 7 case with no loop iterations ***)

  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ARITH_RULE
   `~(k' < 7) ==> k' = 7 \/ (~(k' = 7) /\ 7 < k')`))
  THENL
   [ASM_REWRITE_TAC[SUB_REFL;MULT_0] THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--43) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC] THEN

  (*** The main loop and the final reduction ***)

  ASM_REWRITE_TAC[] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `k' - 7` `pc + 0xcc` `pc + 0x14c`
   `\i s. read X0 s = z /\
          read X2 s = x /\
          read X1 s = word ((k' - 7) - i)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
    SIMPLE_ARITH_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [
      IMP_REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN
      SIMPLE_ARITH_TAC;

      ALL_TAC
    ] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUB_0]; ALL_TAC] THEN
    SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
    REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    ALL_TAC;

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--42) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC
  ] THEN

  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC BIGNUM_MOD_N448_EXEC (1--32) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `word_sub (word (k' - 7 - i)) (word 1) =
                word (k' - 7 - (i + 1)):int64` SUBST_ALL_TAC THENL [
    IMP_REWRITE_TAC[WORD_SUB2] THEN
    CONJ_TAC THENL [ AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];
    ALL_TAC
  ] THEN
  SUBGOAL_THEN `val(word (k' - 7 - (i + 1)):int64) = k' - 7 - (i + 1)`
  SUBST_ALL_TAC THENL
   [IMP_REWRITE_TAC[VAL_WORD;DIMINDEX_64;MOD_LT] THEN SIMPLE_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `~(k' - 7 - (i + 1) = 0) <=> i + 1 < k' - 7`] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  SUBST1_TAC (ISPEC `k:int64` (GSYM WORD_VAL)) THEN
  REWRITE_TAC[ASSUME `val (k:int64) = k'`] THEN
  MAP_EVERY VAL_INT64_TAC [`k':num`; `k'-7`] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "bignum_mod_n448" subroutine_signatures)
    BIGNUM_MOD_N448_SUBROUTINE_CORRECT
    BIGNUM_MOD_N448_EXEC;;

let BIGNUM_MOD_N448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z k x pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (word_sub stackpointer (word 16),16))
           [word pc,508; x,8 * val k; z,8 * 7] /\
           nonoverlapping (word pc,508) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mod_n448_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; k; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events x z k pc (word_sub stackpointer (word 16))
                         returnaddress /\
                         memaccess_inbounds e2
                         [x,val k * 8; z,56;
                          word_sub stackpointer (word 16),16]
                         [z,56; word_sub stackpointer (word 16),16]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bignum (z,7);
                 memory :> bytes (word_sub stackpointer (word 16),16)])`,
  ASSERT_CONCL_TAC full_spec THEN
  ARM_ADD_RETURN_STACK_TAC BIGNUM_MOD_N448_EXEC BIGNUM_MOD_N448_SAFE
    `[X19;X20]` 16 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;
