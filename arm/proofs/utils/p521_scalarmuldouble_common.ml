(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared lemmas and tactics for the proofs of the two ARM double scalar     *)
(* multiplications for NIST P-521, loaded by                                 *)
(*                                                                           *)
(*   arm/proofs/p521_jscalarmuldouble_VARIABLE_TIME_alt.ml                   *)
(*   arm/proofs/p521_jscalarmuldouble_VARIABLE_TIME.ml                       *)
(*                                                                           *)
(* The mathematics is in common/p521_scalarmuldouble.ml. The main body, the  *)
(* main loop and the local recoding subroutine of the two codes are the same *)
(* apart from the callees, the stack space the callees use and the           *)
(* representation of the accumulator (radix 2^58 in the _alt code), so their *)
(* proofs are functions here of a description of the code, a record of type  *)
(* p521_dmul_arm_code. Each proof keeps its code, its record, the simulation *)
(* of its callees, the parts that differ in substance (the checked addition, *)
(* the table construction and the end of the main body) and the statements   *)
(* of its theorems.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/p521_scalarmuldouble.ml";;

(* ------------------------------------------------------------------------- *)
(* The description of a code:                                                *)
(*                                                                           *)
(*  - p521_dac_exec: its EXEC; p521_dac_bytes_loaded: the bytes_loaded fact  *)
(*    for its table data, by P521_DMUL_BYTES_LOADED_RULE;                    *)
(*  - p521_dac_frame: the stack space used by the callees, below the frame   *)
(*    of the main code. In the theorems below the stack region starts at     *)
(*    stackpointer and the SP of the main code is stackpointer +             *)
(*    p521_dac_frame;                                                        *)
(*  - p521_dac_recode, p521_dac_loop: the offsets of the local recoding      *)
(*    subroutine and of the main loop;                                       *)
(*  - p521_dac_represents: the representation of the accumulator, with the   *)
(*    lemmas of the main loop invariant (for represents_p521 they are        *)
(*    P521_DMUL_PLAIN_REPRESENTS_ZERO and P521_DMUL_PLAIN_INV_DOUBLE,        *)
(*    _INV_ADDQ and _INV_ADDG in common/p521_scalarmuldouble.ml).            *)
(*                                                                           *)
(* The frame of the main code (NSPACE = 4032 bytes at SP) holds acc (at 0,   *)
(* the accumulator), atab (720, the affine table of 1, 3, ..., 15 times the  *)
(* point) and digq and digg (1872, 2394; the digits of the two scalars, 522  *)
(* bytes each), among other things.                                          *)
(* ------------------------------------------------------------------------- *)

type p521_dmul_arm_code =
  { p521_dac_exec : thm * thm option array; p521_dac_bytes_loaded : thm;
    p521_dac_frame : int; p521_dac_recode : int; p521_dac_loop : int;
    p521_dac_represents : term; p521_dac_represents_zero : thm;
    p521_dac_inv_double : thm; p521_dac_inv_addq : thm;
    p521_dac_inv_addg : thm };;

(* The statements below are templates in which dmul_mc and dmul_size stand   *)
(* for the mc and the length of the code, dmul_b for p521_dac_frame,         *)
(* dmul_recode and dmul_loop for the offsets and rep for the representation. *)
(* p521_dmul_inst code instantiates them, evaluates the sums of numerals     *)
(* this makes, such as dmul_b + 720 and dmul_loop + 0x38, and fails if a     *)
(* placeholder is left free.                                                 *)

let p521_dmul_inst code =
  let mc = fst(strip_comb(rand(lhs(concl(fst code.p521_dac_exec)))))
  and n = rhs(concl(fst code.p521_dac_exec)) in
  let sub =
   [mc,`dmul_mc:num->num->byte list`; n,`dmul_size:num`;
    mk_small_numeral code.p521_dac_frame,`dmul_b:num`;
    mk_small_numeral code.p521_dac_recode,`dmul_recode:num`;
    mk_small_numeral code.p521_dac_loop,`dmul_loop:num`;
    code.p521_dac_represents,`rep:(int#int)option->num#num#num->bool`] in
  let names = map (name_of o snd) sub in
  fun tm ->
    let tm' = rand(concl(DEPTH_CONV NUM_ADD_CONV (vsubst sub tm))) in
    match filter (fun v -> mem (name_of v) names) (frees tm') with
      [] -> tm'
    | v::_ ->
        failwith ("p521_dmul_inst: " ^ name_of v ^ " left in a template");;

(* ------------------------------------------------------------------------- *)
(* Small lemmas for the main body.                                           *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_MOD_N521_BOUND = prove
 (`!n. n MOD n_521 < 2 EXP 521`,
  GEN_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `n_521` THEN
  REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[n_521] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The zero test of the z coordinate of the input point by an orr tree. *)

let P521_DMUL_ORTREE9_EQ_0 = prove
 (`!a b c d e f g h i:int64.
     val(word_or (word_or (word_or (word_or a b) (word_or c d))
                          (word_or (word_or e f) (word_or g h))) i) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f;g;h;i] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Simulation of calls. The callee theorems on triples and pairs are used    *)
(* in the flattened form given by dmul_flat, with the arguments              *)
(* dmul_triple_of r or dmul_pair_of r.                                       *)
(* ------------------------------------------------------------------------- *)

let dmul_triple_of r =
  subst [r,`r:int64`]
   `read(memory :> bytes(r,8 * 9)) s,
    read(memory :> bytes(word_add r (word 72),8 * 9)) s,
    read(memory :> bytes(word_add r (word 144),8 * 9)) s`;;

let dmul_pair_of r =
  subst [r,`r:int64`]
   `read(memory :> bytes(r,8 * 9)) s,
    read(memory :> bytes(word_add r (word 72),8 * 9)) s`;;

let dmul_flat th =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th);;

(* Simulation of a call of a local subroutine (recoding, checked addition)
   or of a segment proved separately, by its theorem th stated on the whole
   code (PC = word(pc + offset)), instantiated with ilist (in which s stands
   for the state before the call), as in the ARM P-384 proofs. *)

let P521_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n =
  let sname' = "s"^string_of_int n in
  let ilist = map (vsubst[mk_var("s"^string_of_int(n-1),`:armstate`),
                          `s:armstate`]) ilist0 in
  MP_TAC(SPECL ilist subth) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    (NONOVERLAPPING_TAC ORELSE
     DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
     DISJ2_TAC THEN NONOVERLAPPING_TAC);
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV));;

(* The segment theorems stated on the whole code are instantiated with      *)
(* `read events s`, whose addresses must first be normalized in the same    *)
(* way as those of the instantiated precondition.                           *)

let P521_DMUL_NORMALIZE_EVENTS_TAC n =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let P521_DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  P521_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  P521_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine (as in the ARM P-384 codes, for 522    *)
(* digits of a 9-word scalar). Its functional correctness and memory safety  *)
(* are proved together, since the memory safety of the table lookups in the  *)
(* main loop depends on the digits; the plain correctness form follows.      *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_WORD_JSHL_1 = prove
 (`!n. n < 64 ==> word_jshl (word 1:int64) (word n) = word(2 EXP n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_jshl; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 64 ==> n < 2 EXP 64`] THEN
  REWRITE_TAC[word_shl; VAL_WORD_1; MULT_CLAUSES]);;

let P521_DMUL_RECODE_BIT = prove
 (`!k j. j < 2 EXP 64
         ==> word_and (word_jushr (word (bigdigit k (j DIV 64)):int64)
                                  (word j))
                      (word 1) =
             word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; WORD_AND_1; BIT_WORD_USHR; BIT_WORD;
              DIMINDEX_64] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_LT_EQ; ARITH_EQ; P521_DMUL_ODD_BIGDIGIT] THEN
  REWRITE_TAC[WORD_BITVAL]);;

let P521_DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 522
        ==> word_add
             (if ~(val (word_and (word (p521_wnaf_win w k i)) (word 1):int64)
                   = 0)
              then word_and (word (p521_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p521_wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (p521_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_DMUL_RECODE_BIT;
               ARITH_RULE `i < 522 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; P521_DMUL_VAL_WORD_AND_1] THEN
  REWRITE_TAC[GSYM ADD1; p521_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `p521_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let P521_DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~(val (word_and (word (p521_wnaf_win w k i)) (word 1):int64)
                  = 0)
             then word_sub (word (p521_wnaf_win w k i))
                   (word_shl (word_and (word (p521_wnaf_win w k i))
                                       (word (2 EXP (w - 1)))) 1)
             else word 0) = iword(p521_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P521_DMUL_VAL_WORD_AND_1; p521_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `2 EXP (w - 1) < 2 EXP 64` ASSUME_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[P521_DMUL_WORD_SHL_WORD_SMALL] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> 1 + (w - 1) = w`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_SHL_0; WORD_SUB_0; GSYM WORD_IWORD]]);;

let P521_DMUL_LOCAL_RECODE_MEMSAFE_PROVE code =
  let inst = p521_dmul_inst code and exec = code.p521_dac_exec in
  prove
   (inst
     `!out sc w k pc (tables:num) returnaddress e.
        2 <= w /\ w <= 8 /\
        nonoverlapping (out,522) (word pc,dmul_size) /\
        nonoverlapping (out,522) (sc,72)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + dmul_recode) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,9) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,522)) s =
                  p521_wnaf_bytes w k 522 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,72; out,522] [out,522])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,522)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_WHILE_PUP_TAC `522`
     (inst `pc + dmul_recode + 0x20`) (inst `pc + dmul_recode + 0x64`)
     `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
             read X5 s = word(2 EXP (w - 1)) /\
             read X7 s = word(p521_wnaf_win w k i) /\ read X8 s = word i /\
             read X30 s = returnaddress /\
             read (memory :> bytes(sc,72)) s = k /\
             read (memory :> bytes(out,i)) s = p521_wnaf_bytes w k i /\
             (exists ea. read events s = APPEND ea e /\
                         memaccess_inbounds ea [sc,72; out,522] [out,522])) /\
            (read ZF s <=> i = 522)` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `72 = 8 * 9`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC exec (1--8) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[P521_DMUL_WORD_JSHL_1;
                   ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                   P521_DMUL_WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`; LE_1;
                   EXP_EQ_0; ARITH_EQ; WORD_AND_MASK_WORD; p521_wnaf_win;
                   VAL_WORD_BIGDIGIT] THEN
      REWRITE_TAC[p521_wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
      ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

      (*** Loop body ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[P521_DMUL_READ_MEMORY_BYTES_STEP] THEN
      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec (1--9) THEN
      SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
        ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL;
                     ARITH_RULE `i < 522 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X13 s9 = a`) o concl)) THEN
        DISCH_TAC] THEN
      SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
      ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(i + w) DIV 64 < 9` ASSUME_TAC THENL
       [UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `read (memory :> bytes64
               (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
        word(bigdigit k ((i + w) DIV 64))`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `72 = 8 * 9`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        ASM_SIMP_TAC[ARITH_RULE
         `i < 522 /\ w <= 8 ==> (i + w) DIV 64 < 9`] THEN
        REWRITE_TAC[WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC exec (10--10) THEN
      SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD];
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X12 s10 = a`) o concl)) THEN
        DISCH_TAC] THEN
      SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      ARM_STEPS_TAC exec (11--17) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[P521_DMUL_RECODE_WIN; P521_DMUL_RECODE_DIGIT;
                   P521_DMUL_ZF_522] THEN
      REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p521_wnaf_bytes] THEN
      REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                  MOD_MOD_EXP_MIN] THEN
      CONV_TAC NUM_REDUCE_CONV;

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LT_IMP_NE] THEN
      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC;

      (*** Exit ***)

      REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC]);;

let P521_DMUL_LOCAL_RECODE_CORRECT_PROVE code ms_th =
  prove
   (p521_dmul_inst code
     `!out sc w k pc (tables:num) returnaddress.
        2 <= w /\ w <= 8 /\
        nonoverlapping (out,522) (word pc,dmul_size) /\
        nonoverlapping (out,522) (sc,72)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + dmul_recode) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,9) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,522)) s =
                  p521_wnaf_bytes w k 522)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,522)])`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`out:int64`; `sc:int64`; `w:num`; `k:num`; `pc:num`;
                  `tables:num`; `returnaddress:int64`; `read events s`]
           ms_th) THEN
    ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the local checked mixed addition subroutine: acc := acc +      *)
(* (+/-)E for the affine table entry E selected by the odd digit d, doubling *)
(* instead when the points coincide.                                         *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1)) (word 0):int64) < &0 <=>
             neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let P521_DMUL_ADDCHK_ABS = prove
 (`!neg idx.
        idx < 32
        ==> (if ~(ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                                 else word (2 * idx + 1)) (word 0):int64) < &0)
             then (if neg then word_neg (word (2 * idx + 1))
                   else word (2 * idx + 1))
             else word_neg (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1))) =
            word(2 * idx + 1):int64`,
  SIMP_TAC[P521_DMUL_ADDCHK_SIGN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[WORD_NEG_NEG]);;

(* The entry offset 144 * (|d| >> 1) as computed by lsr #1; add x2,x2,x2,  *)
(* lsl #3; add x0,x0,x2,lsl #4.                                             *)

let P521_DMUL_ADDCHK_OFFSET = prove
 (`!idx. idx < 32
         ==> word_shl (word_add (word_ushr (word(2 * idx + 1)) 1)
                         (word_shl (word_ushr (word (2 * idx + 1)) 1) 3))
                      4:int64 =
             word(144 * idx)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The negation mask asr x4,x1,#63 and its top-word part and x4,x4,#0x1ff. *)

let P521_DMUL_ADDCHK_MASK = prove
 (`!neg idx.
        idx < 32
        ==> word_ishr (if neg then word_neg (word (2 * idx + 1))
                       else word (2 * idx + 1):int64) 63 =
            (if neg then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_DMUL_ADDCHK_MASK_TOP = prove
 (`!neg. word_and (if neg then word 18446744073709551615 else word 0)
                  (word 511):int64 =
         (if neg then word 511 else word 0)`,
  GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN CONV_TAC WORD_REDUCE_CONV);;

let P521_DMUL_XOR_ONES = prove
 (`!x:int64. word_xor x (word 18446744073709551615) = word_not x`,
  CONV_TAC WORD_BLAST);;

(* The negation p_521 - y of a reduced y by complementing its 521 bits: NOT
   on the low 8 words and XOR 0x1FF on the top word. *)

let P521_DMUL_NEG9 = prove
 (`!y0 y1 y2 y3 y4 y5 y6 y7 y8:int64.
     bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8] <= p_521
     ==> bignum_of_wordlist
          [word_not y0; word_not y1; word_not y2; word_not y3; word_not y4;
           word_not y5; word_not y6; word_not y7; word_xor y8 (word 511)] =
         p_521 - bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> m = p - n`) THEN
  SUBGOAL_THEN `val(y8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_and (y8:int64) (word 511) = y8` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[REAL_VAL_WORD_XOR; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[p_521] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* The equality test of the two reduced y values by an XOR/OR tree. *)

let P521_DMUL_XORTREE9_EQ_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8:int64.
    val(word_or (word_or (word_or (word_or
         (word_or (word_xor a0 b0) (word_xor a1 b1))
         (word_or (word_xor a2 b2) (word_xor a3 b3)))
         (word_or (word_xor a4 b4) (word_xor a5 b5)))
         (word_or (word_xor a6 b6) (word_xor a7 b7)))
         (word_xor a8 b8)) = 0 <=>
    bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] =
    bignum_of_wordlist [b0;b1;b2;b3;b4;b5;b6;b7;b8]`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; WORD_XOR_EQ_0;
              BIGNUM_OF_WORDLIST_EQ] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the proofs of the checked additions: reads of 9-word values   *)
(* from the stack frame, their digitized words, and the branches on the      *)
(* tests of them.                                                            *)
(* ------------------------------------------------------------------------- *)

let p521_dm_rd off s =
  vsubst [mk_small_numeral off,`off:num`; mk_var(s,`:armstate`),`s:armstate`]
   `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s`;;

let p521_dm_wl v =
  mk_list(map (fun i -> mk_var(v^"_"^string_of_int i,`:int64`)) (0--8),
          `:int64`);;

let p521_dm_bwl v = mk_comb(`bignum_of_wordlist`,p521_dm_wl v);;

let P521_DMUL_PC_REWRITE_TAC n ths =
  let pat = vsubst [mk_var("s"^string_of_int n,`:armstate`),`s:armstate`]
    `read PC s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

let P521_DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let pat = vsubst [mk_var("s"^string_of_int n,`:armstate`),`s:armstate`]
    `read PC s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [P521_DMUL_PC_REWRITE_TAC n [ASSUME c] THEN tac1;
        P521_DMUL_PC_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* Reestablish a whole 9-word read as the bignum of its digitized words.    *)

let P521_DMUL_REREAD_TAC off s v =
  SUBGOAL_THEN (mk_eq(p521_dm_rd off s,p521_dm_bwl v)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The main loop, from pc + p521_dac_loop to pc + p521_dac_loop + 0x38: in   *)
(* the iteration for i = 521, ..., 0 the accumulator is doubled and then the *)
(* signed table entries for digit i of the two scalars are added by the      *)
(* checked addition: the P digit (w = 5) with the table at atab, the G digit *)
(* (w = 7) with the static table. The proofs take the simulation of the call *)
(* of the doubling and the theorem of the checked addition of the code.      *)
(* ------------------------------------------------------------------------- *)

(* Calls of the checked addition, by its correctness theorem th (or its      *)
(* memory safety theorem for the MS form), with the digit d, the index idx   *)
(* of its entry and the entry (tx,ty).                                       *)

let P521_DMUL_LOCAL_ADDCHK_TAC code th dtm idxtm txtm tytm =
  let th' =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] th)) in
  P521_DMUL_LOCAL_SIM_TAC (code.p521_dac_exec,th')
   [`read X0 s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(read SP s,8 * 9)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 72),8 * 9)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 144),8 * 9)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`; `read X30 s`];;

let P521_DMUL_LOCAL_ADDCHK_MS_TAC code th dtm idxtm =
  P521_DMUL_LOCAL_MS_SIM_TAC (code.p521_dac_exec,th)
   [`read X0 s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read X30 s`; `read events s`];;

(* Abbreviate the accumulator in state n. *)

let P521_DMUL_ABBREV_ACC_TAC code n names =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:armstate`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s`)))
   names (map (fun k -> code.p521_dac_frame + k) [0;72;144]));;

(* Digit i of the scalar k (window w) is read from the digit array at offset *)
(* off from the SP of the main code (stackpointer + p521_dac_frame + off):   *)
(* add x0,sp,#..; ldrsb x1,[x0,x20]; cbz x1, from state n. Afterwards the PC *)
(* of state n + 3 tests p521_wnaf_digit w k i = &0.                          *)

let P521_DMUL_DIGIT_TAC code off w k n =
  let exec = code.p521_dac_exec in
  let s j = mk_var("s"^string_of_int j,`:armstate`) in
  let a = vsubst [mk_small_numeral(code.p521_dac_frame + off),`off:num`]
           `word_add stackpointer (word off):int64` in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`]
                    `abs(p521_wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC P521_DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  let pat = vsubst [s(n+2),`s:armstate`] `read X1 s = a` in
  ARM_STEPS_TAC exec [n+1] THEN
  MP_TAC(SPECL [a; w; k; `522`; `i:num`; s(n+1)]
         P521_DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC exec [n+2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP P521_DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl)) THEN
  ARM_STEPS_TAC exec [n+3] THEN
  P521_DMUL_PC_REWRITE_TAC (n+3) [MATCH_MP P521_DMUL_IWORD_EQ_0 bth];;

let P521_DMUL_DIGIT_CASES_TAC code w k idx n tac0 tac1 =
  let dz = mk_eq(list_mk_comb(`p521_wnaf_digit`,[w; k; `i:num`]),`&0:int`) in
  ASM_CASES_TAC dz THENL
   [P521_DMUL_PC_REWRITE_TAC n [ASSUME dz] THEN tac0;
    P521_DMUL_PC_REWRITE_TAC n [ASSUME(mk_neg dz)] THEN
    MP_TAC(SPECL [w; k; `i:num`] P521_DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN idx (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC code.p521_dac_exec [n+1;n+2] THEN
    tac1];;

let P521_DMUL_TABLE_ENTRY_TAC a len v idx bnd n =
  MP_TAC(SPECL [a; len; v; idx; mk_var("s"^string_of_int n,`:armstate`)]
         P521_DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC bnd THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV));;

(* The ghosts of the loop body: the table atv and the accumulator. *)

let P521_DMUL_LOOP_GHOST_TAC code =
  let inst = p521_dmul_inst code in
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   (inst `read (memory :> bytes(word_add stackpointer
                                  (word(dmul_b + 720)),1152))`) THEN
  GHOST_INTRO_TAC `Xa:num`
   (inst `bignum_from_memory (word_add stackpointer (word dmul_b),9)`) THEN
  GHOST_INTRO_TAC `Ya:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 72)),9)`) THEN
  GHOST_INTRO_TAC `Za:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 144)),9)`) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* The G digit from state n, and the end of the iteration. *)

let P521_DMUL_GPART_TAC code addchk_th n =
  let exec = code.p521_dac_exec in
  P521_DMUL_DIGIT_TAC code 2394 `7` `m:num` n THEN
  P521_DMUL_DIGIT_CASES_TAC code `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC exec [n+4] THEN
    P521_DMUL_LOOP_FINAL_TAC THEN P521_DMUL_BODY_MATH_TAC)
   (P521_DMUL_TABLE_ENTRY_TAC `word tables:int64` `4608` `gtv:num`
      `idx2:num` `idx2 < 32` (n+5) THEN
    P521_DMUL_LOCAL_ADDCHK_TAC code addchk_th
      `p521_wnaf_digit 7 m i` `idx2:num`
      `(gtv DIV 2 EXP (1152 * idx2)) MOD 2 EXP 576`
      `(gtv DIV 2 EXP (1152 * idx2 + 576)) MOD 2 EXP 576` (n+6) THEN
    P521_DMUL_ABBREV_ACC_TAC code (n+6) ["X4a";"Y4a";"Z4a"] THEN
    P521_DMUL_FOLD_ADD_TAC code.p521_dac_inv_addg
     [ASSUME `idx2 < 32`;
      ASSUME `p521_wnaf_digit 7 m i = &(2 * idx2 + 1) \/
              p521_wnaf_digit 7 m i = --(&(2 * idx2 + 1))`;
      ASSUME `p521_dmul_plain_tabok G_521 32 gtv`] THEN
    ARM_STEPS_TAC exec [n+7] THEN
    P521_DMUL_LOOP_FINAL_TAC THEN P521_DMUL_BODY_MATH_TAC);;

let P521_DMUL_MS_GPART_TAC code addchk_th n =
  let exec = code.p521_dac_exec in
  P521_DMUL_DIGIT_TAC code 2394 `7` `m:num` n THEN
  P521_DMUL_DIGIT_CASES_TAC code `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC exec [n+4] THEN
    P521_DMUL_MS_LOOP_FINAL_TAC)
   (P521_DMUL_LOCAL_ADDCHK_MS_TAC code addchk_th
      `p521_wnaf_digit 7 m i` `idx2:num` (n+6) THEN
    ARM_STEPS_TAC exec [n+7] THEN
    P521_DMUL_MS_LOOP_FINAL_TAC);;

(* The invariant: in iteration i the accumulator represents                  *)
(* top_5(nq,i) * Q + top_7(m,i) * G for each point Q with R Q, which also    *)
(* has the table at atab. The memory-safety form only keeps the registers,   *)
(* the digits (known from the recoding, which bounds the table indices) and  *)
(* the trace.                                                                *)

let p521_dmul_loopinv code = p521_dmul_inst code
 `\i s.
  (read SP s = word_add stackpointer (word dmul_b) /\
   read X19 s = word tables /\
   read X20 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word tables,4608)) s = gtv /\
   read (memory :> bytes(word_add stackpointer (word(dmul_b + 1872)),522)) s =
     p521_wnaf_bytes 5 nq 522 /\
   read (memory :> bytes(word_add stackpointer (word(dmul_b + 2394)),522)) s =
     p521_wnaf_bytes 7 m 522 /\
   !Q. R Q
       ==> Q IN group_carrier p521_group /\
           p521_dmul_plain_tabok Q 8
            (read (memory :> bytes(word_add stackpointer
                                    (word(dmul_b + 720)),1152)) s) /\
           rep
            (group_mul p521_group
               (group_zpow p521_group Q (p521_wnaf_top 5 nq i))
               (group_zpow p521_group G_521 (p521_wnaf_top 7 m i)))
            (bignum_triple_from_memory
               (word_add stackpointer (word dmul_b),9) s)) /\
  (read CF s <=> ~(i = 0))`;;

let p521_dmul_ms_loopinv code = p521_dmul_inst code
 `\i s.
  (read SP s = word_add stackpointer (word dmul_b) /\
   read X19 s = word tables /\
   read X20 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word_add stackpointer (word(dmul_b + 1872)),522)) s =
     p521_wnaf_bytes 5 nq 522 /\
   read (memory :> bytes(word_add stackpointer (word(dmul_b + 2394)),522)) s =
     p521_wnaf_bytes 7 m 522 /\
   (exists ea. read events s = APPEND ea e /\
               memaccess_inbounds ea
                [word tables,4608; stackpointer,dmul_b + 4032]
                [stackpointer,dmul_b + 4032])) /\
  (read CF s <=> ~(i = 0))`;;

let P521_DMUL_MAINLOOP_CORRECT_PROVE code jdouble_tac addchk_th =
  let inst = p521_dmul_inst code and exec = code.p521_dac_exec in
  prove
   (inst
     `!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 4032) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 4032) (word tables,4608) /\
       nq < 2 EXP 521 /\ m < 2 EXP 521 /\ p521_dmul_plain_tabok G_521 32 gtv
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + dmul_loop) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X20 s = word 521 /\
                 read (memory :> bytes(word tables,4608)) s = gtv /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 1872)),522)) s =
                 p521_wnaf_bytes 5 nq 522 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2394)),522)) s =
                 p521_wnaf_bytes 7 m 522 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word dmul_b),216)) s = 0 /\
                 !Q. R Q
                     ==> Q IN group_carrier p521_group /\
                         p521_dmul_plain_tabok Q 8
                          (read (memory :> bytes(word_add stackpointer
                                   (word(dmul_b + 720)),1152)) s))
            (\s. read PC s = word(pc + dmul_loop + 0x3c) /\
                 !Q. R Q
                     ==> rep
                          (group_mul p521_group (group_pow p521_group Q nq)
                                                (group_pow p521_group G_521 m))
                          (bignum_triple_from_memory
                             (word_add stackpointer (word dmul_b),9) s))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X20; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 4032)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `522` (inst `pc + dmul_loop`)
     (inst `pc + dmul_loop + 0x38`) (p521_dmul_loopinv code) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[P521_WNAF_TOP_522; GROUP_ZPOW_0] THEN
      CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; code.p521_dac_represents_zero];

      (*** Loop body: double, then the P digit, then the G digit ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      VAL_INT64_TAC `i:num` THEN
      P521_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC exec (1--3) THEN
      jdouble_tac 4 THEN
      P521_DMUL_ABBREV_ACC_TAC code 4 ["X2a";"Y2a";"Z2a"] THEN
      P521_DMUL_FOLD_DOUBLE_TAC code.p521_dac_inv_double THEN
      P521_DMUL_DIGIT_TAC code 1872 `5` `nq:num` 4 THEN
      P521_DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (P521_DMUL_GPART_TAC code addchk_th 7)
       (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        P521_DMUL_TABLE_ENTRY_TAC
          (inst `word_add stackpointer (word(dmul_b + 720)):int64`)
          `1152` `atv:num` `idx1:num` `idx1 < 8` 9 THEN
        P521_DMUL_LOCAL_ADDCHK_TAC code addchk_th
          `p521_wnaf_digit 5 nq i` `idx1:num`
          `(atv DIV 2 EXP (1152 * idx1)) MOD 2 EXP 576`
          `(atv DIV 2 EXP (1152 * idx1 + 576)) MOD 2 EXP 576` 10 THEN
        P521_DMUL_ABBREV_ACC_TAC code 10 ["X3a";"Y3a";"Z3a"] THEN
        P521_DMUL_FOLD_ADD_TAC code.p521_dac_inv_addq
         [ASSUME `idx1 < 8`;
          ASSUME `p521_wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
                  p521_wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`] THEN
        P521_DMUL_GPART_TAC code addchk_th 10);

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN P521_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC exec [1] THEN
      P521_DMUL_LOOP_FINAL_TAC;

      (*** Exit ***)

      P521_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC exec [1] THEN
      P521_DMUL_LOOP_FINAL_TAC THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[P521_WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

let P521_DMUL_MAINLOOP_MEMSAFE_PROVE code jdouble_ms_tac addchk_ms_th =
  let inst = p521_dmul_inst code and exec = code.p521_dac_exec in
  time prove
   (inst
     `!nq m pc tables stackpointer e.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 4032) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 4032) (word tables,4608)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + dmul_loop) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X20 s = word 521 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 1872)),522)) s =
                 p521_wnaf_bytes 5 nq 522 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2394)),522)) s =
                 p521_wnaf_bytes 7 m 522 /\
                 read events s = e)
            (\s. read PC s = word(pc + dmul_loop + 0x3c) /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   memaccess_inbounds e2
                    [word tables,4608; stackpointer,dmul_b + 4032]
                    [stackpointer,dmul_b + 4032])
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X20; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 4032)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `522` (inst `pc + dmul_loop`)
     (inst `pc + dmul_loop + 0x38`) (p521_dmul_ms_loopinv code) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN P521_DMUL_MEMSAFE_CONJ_TAC THEN
      CONV_TAC WORD_REDUCE_CONV;

      (*** Loop body: double, then the P digit, then the G digit ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      VAL_INT64_TAC `i:num` THEN
      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec (1--3) THEN
      jdouble_ms_tac 4 THEN
      P521_DMUL_DIGIT_TAC code 1872 `5` `nq:num` 4 THEN
      P521_DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (P521_DMUL_MS_GPART_TAC code addchk_ms_th 7)
       (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        P521_DMUL_LOCAL_ADDCHK_MS_TAC code addchk_ms_th
          `p521_wnaf_digit 5 nq i` `idx1:num` 10 THEN
        P521_DMUL_MS_GPART_TAC code addchk_ms_th 10);

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC;

      (*** Exit ***)

      ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC exec [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P521_DMUL_MEMSAFE_CONJ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main body, from pc + 0x10 (after the push of the callee-saved         *)
(* registers and the stack allocation). It reduces the scalars modulo n_521  *)
(* and tests z; the rest, which differs between the codes, is the tactic     *)
(* branch_tac of each proof, for z = 0 (branch_tac true, where G with scalar *)
(* 0 is used in place of the point) and z <> 0. The memory-safety proof has  *)
(* no case split, since the z test only selects values (by csel), and the    *)
(* values of the reduced scalars do not matter either: they are abbreviated  *)
(* as kq and kg when they are recoded. Its tactic takes the local lemmas as  *)
(* a triple (recoding, table construction, main loop) and the tactic for the *)
(* output from the end of the main loop (state s133).                        *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_LOCAL_RECODE_TAC code th wtm ktm =
  P521_DMUL_LOCAL_SIM_TAC
   (code.p521_dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`];;

let P521_DMUL_LOCAL_RECODE_MS_TAC code th wtm ktm =
  P521_DMUL_LOCAL_MS_SIM_TAC
   (code.p521_dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`; `read events s`];;

(* The address offsets 8 * 9 and 16 * 9 of the output coordinates, for the   *)
(* output tactics of the proofs.                                             *)

let P521_DMUL_W72 = prove
 (`word(8 * 9):int64 = word 72`,
  CONV_TAC(LAND_CONV(RAND_CONV NUM_MULT_CONV)) THEN REFL_TAC);;

let P521_DMUL_W144 = prove
 (`word(16 * 9):int64 = word 144`,
  CONV_TAC(LAND_CONV(RAND_CONV NUM_MULT_CONV)) THEN REFL_TAC);;

let P521_DMUL_CORRECT_TAC code (tabok_th,entry0_th) mod_tac branch_tac =
  let exec = code.p521_dac_exec in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; code.p521_dac_bytes_loaded] THEN
  MP_TAC(SPEC `n:num` P521_DMUL_MOD_N521_BOUND) THEN
  MP_TAC(SPEC `m:num` P521_DMUL_MOD_N521_BOUND) THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The G table facts and digitization of the inputs ***)

  FIRST_ASSUM(ASSUME_TAC o MATCH_MP tabok_th) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP entry0_th) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 9)) s0` THEN
  ABBREV_TAC
   `gy =
    read (memory :> bytes(word_add (word tables) (word 72),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 72),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 144),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word tables,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 72),8 * 9)) s0` THEN

  (*** The table address and the reduction of the scalars modulo n_521 ***)

  ARM_STEPS_TAC exec (1--5) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC exec (6--7) THEN mod_tac 8 THEN
  ARM_STEPS_TAC exec (9--11) THEN mod_tac 12 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  BIGNUM_LDIGITIZE_TAC "nq_"
   (p521_dmul_inst code
     `read (memory :> bytes(word_add stackpointer (word dmul_b),8 * 9)) s12`)
  THEN

  (*** The test of the z coordinate ***)

  ARM_STEPS_TAC exec (13--26) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s26 <=> a`) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; P521_DMUL_ORTREE9_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5; z_6; z_7; z_8] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s26 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [branch_tac true; branch_tac false];;

let P521_DMUL_MEMSAFE_TAC code mod_ms_tac (recode_th,ptable_th,mainloop_th)
                          output_tac =
  let exec = code.p521_dac_exec and inst = p521_dmul_inst code in
  let mod_sim_tac n =
    P521_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN mod_ms_tac n in
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; code.p521_dac_bytes_loaded] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC exec (1--5) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC exec (6--7) THEN mod_sim_tac 8 THEN
  ARM_STEPS_TAC exec (9--11) THEN mod_sim_tac 12 THEN
  ARM_STEPS_TAC exec (13--106) THEN
  P521_DMUL_LOCAL_MS_SIM_TAC (exec,ptable_th)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 107 THEN
  ARM_STEPS_TAC exec (108--111) THEN
  ABBREV_TAC(inst
   `kq = read (memory :> bytes(word_add stackpointer (word dmul_b),8 * 9))
              s111`) THEN
  P521_DMUL_LOCAL_RECODE_MS_TAC code recode_th `5` `kq:num` 112 THEN
  ARM_STEPS_TAC exec (113--116) THEN
  ABBREV_TAC(inst
   `kg = read (memory :> bytes(word_add stackpointer
                                 (word(dmul_b + 72)),8 * 9)) s116`) THEN
  P521_DMUL_LOCAL_RECODE_MS_TAC code recode_th `7` `kg:num` 117 THEN
  ARM_STEPS_TAC exec (118--132) THEN
  P521_DMUL_LOCAL_MS_SIM_TAC (exec,mainloop_th)
   [`kq:num`; `kg:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 133 THEN
  output_tac THEN
  P521_DMUL_MS_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proofs of P521_..._SUBROUTINE_CORRECT from P521_..._CORRECT and of    *)
(* P521_..._SUBROUTINE_SAFE from P521_..._MEMSAFE. The code saves X19-X23    *)
(* and X30 and uses p521_dac_frame + 4080 bytes of stack.                    *)
(* ARM_ADD_RETURN_STACK_TAC does not apply to a memory-safety core theorem,  *)
(* so for the safety theorem the stack wrapper is simulated by hand,         *)
(* instantiating the core theorem with the trace after the register saves.   *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_SUBROUTINE_CORRECT_TAC code th =
  let ths = [code.p521_dac_bytes_loaded; fst code.p521_dac_exec] in
  REWRITE_TAC ths THEN
  ARM_ADD_RETURN_STACK_TAC code.p521_dac_exec (REWRITE_RULE ths th)
   `[X19; X20; X21; X22; X23; X30]` (code.p521_dac_frame + 4080);;

let P521_DMUL_SUBROUTINE_SAFE_TAC code th =
  let execth = code.p521_dac_exec in
  let ths = [code.p521_dac_bytes_loaded; fst execth] in
  let th' = REWRITE_RULE ths th in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] in
  REWRITE_TAC ths THEN REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC (code.p521_dac_frame + 4080) THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--4) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s4:armstate`] `read events s4 = e:(uarch_event)list`)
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
  ARM_BIGSTEP_TAC execth "s5" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC execth (6--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P521_DMUL_DISCHARGE_MEMSAFE_TAC;;
