(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared lemmas and tactics for the proofs of the two ARM double scalar     *)
(* multiplications for NIST P-256, loaded by                                 *)
(*                                                                           *)
(*   arm/proofs/p256_montjscalarmuldouble_VARIABLE_TIME_alt.ml               *)
(*   arm/proofs/p256_montjscalarmuldouble_VARIABLE_TIME.ml                   *)
(*                                                                           *)
(* The mathematics is in common/p256_scalarmuldouble.ml. This is the P-256   *)
(* counterpart of arm/proofs/utils/p384_scalarmuldouble_common.ml, with      *)
(* P256_ (or p256_) in front of the names. The main parts of the two codes   *)
(* are the same instructions apart from the callees and the stack space the  *)
(* callees use, so the proofs of the local subroutines (recoding and checked *)
(* addition), the table construction, the main loop and the main body are    *)
(* functions here of a description of the code, a record of type             *)
(* p256_dmul_arm_code. Each proof keeps its code, its record and the         *)
(* statements of its theorems. There are also the lemmas for the strong      *)
(* form of the mixed addition, which the two proofs prove for the library    *)
(* code they call.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/p256_scalarmuldouble.ml";;

(* ------------------------------------------------------------------------- *)
(* The description of a code:                                                *)
(*                                                                           *)
(*  - p256_dac_mc, p256_dac_exec: its mc definition and its EXEC;            *)
(*    p256_dac_data: the definition of its table data (the static table of   *)
(*    multiples of G);                                                       *)
(*  - p256_dac_rep: its representation (common/p256_scalarmuldouble.ml);     *)
(*  - p256_dac_frame: the stack space used by the callees, below the frame   *)
(*    of the main code. In the theorems below the stack region starts at     *)
(*    stackpointer and the SP of the main code is stackpointer +             *)
(*    p256_dac_frame;                                                        *)
(*  - p256_dac_jadd, p256_dac_jdouble, p256_dac_jmixadd, p256_dac_inv,       *)
(*    p256_dac_mul: the callees, each as the offset of its local copy, the   *)
(*    mc of the library function, its correctness theorem (the               *)
(*    SUBROUTINE_CORRECT theorem, for the mixed addition the strong form,    *)
(*    which also gives z = 0 for equal inputs) and its safety theorem (in    *)
(*    the form of a SUBROUTINE_SAFE theorem). The Montgomery multiplication  *)
(*    uses no stack, so its theorems have no stackpointer argument.          *)
(*                                                                           *)
(* The frame of the main code (NSPACE = 2560 bytes at SP) holds acc (at 0,   *)
(* the accumulator), tmp (96), tabent (192, the table entry), zz2 (256),     *)
(* zz3 (288), jtab (320, the Jacobian table of 1, 3, ..., 15 times the       *)
(* point), atab (1088, its affine form), prodz (1600), invp (1824), invz     *)
(* (1856), invz2 (1888), invz3 (1920), scalarq and scalarg (1952, 1992; the  *)
(* scalars, 5 words each) and digq and digg (2032, 2289; the digits, 257     *)
(* bytes each).                                                              *)
(* ------------------------------------------------------------------------- *)

type p256_dmul_arm_code =
  { p256_dac_mc : thm; p256_dac_exec : thm * thm option array;
    p256_dac_data : thm; p256_dac_rep : p256_dmul_representation;
    p256_dac_frame : int;
    p256_dac_jadd : int * thm * thm * thm;
    p256_dac_jdouble : int * thm * thm * thm;
    p256_dac_jmixadd : int * thm * thm * thm;
    p256_dac_inv : int * thm * thm * thm;
    p256_dac_mul : int * thm * thm * thm };;

(* The statements below are templates in which dmul_mc and dmul_size stand   *)
(* for the mc and the length of the code, dmul_data for its table data,      *)
(* dmul_b for p256_dac_frame and rep, rep2 and tabok for the                 *)
(* representation. p256_dmul_inst code instantiates them, evaluates the sums *)
(* of numerals this makes, such as dmul_b + 96, and fails if a placeholder   *)
(* is left free.                                                             *)

let p256_dmul_inst code =
  let mc = fst(strip_comb(rand(lhs(concl(fst code.p256_dac_exec)))))
  and n = rhs(concl(fst code.p256_dac_exec)) and rep = code.p256_dac_rep in
  let sub =
   [mc,`dmul_mc:num->num->byte list`; n,`dmul_size:num`;
    lhs(concl code.p256_dac_data),`dmul_data:byte list`;
    mk_small_numeral code.p256_dac_frame,`dmul_b:num`;
    rep.p256_dmr_represents,`rep:(int#int)option->num#num#num->bool`;
    rep.p256_dmr_represents2,`rep2:(int#int)option->num#num->bool`;
    rep.p256_dmr_tabok,`tabok:(int#int)option->num->num->bool`] in
  let names = map (name_of o snd) sub in
  fun tm ->
    let tm' = rand(concl(DEPTH_CONV NUM_ADD_CONV (vsubst sub tm))) in
    match filter (fun v -> mem (name_of v) names) (frees tm') with
      [] -> tm'
    | v::_ -> failwith ("p256_dmul_inst: " ^ name_of v ^
                        " left in a template");;

(* A read of 4 words at stackpointer + off, and the state term s_n. *)

let p256_dmul_sp_read off s =
  vsubst [mk_small_numeral off,`off:num`; s,`s:armstate`]
   `read (memory :> bytes(word_add stackpointer (word off),8 * 4)) s`;;

let p256_dmul_state n = mk_var("s"^string_of_int n,`:armstate`);;

(* ------------------------------------------------------------------------- *)
(* Simulation of the callees. P256_DMUL_CALL_TAC code (off,mc,th) args n     *)
(* simulates the call at state n - 1 of the local copy at pc + off of a      *)
(* library function, instantiating its theorem th with args (in which s      *)
(* stands for the state before the call), the pc, the SP (unless the callee  *)
(* uses no stack) and the return address. Since ARM_SUBROUTINE_SIM_TAC does  *)
(* some work as soon as it has the code, the tactics below are applied to    *)
(* code once per proof and then used for each call.                          *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_GEN_CALL_TAC stack code (off,mc,th) args =
  ARM_SUBROUTINE_SIM_TAC
   (SPECL [`pc:num`; `tables:num`] code.p256_dac_mc,code.p256_dac_exec,
    off,mc,th)
   (args @ [mk_comb(`(+) (pc:num)`,mk_small_numeral off)] @
    (if stack then [`read SP s`] else []) @ [`read X30 s`]);;

let P256_DMUL_CALL_TAC = P256_DMUL_GEN_CALL_TAC true;;

let P256_DMUL_POINT_RULE th =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th);;

let p256_dmul_coords n r =
  let rd k = vsubst [mk_small_numeral(32 * k),`k:num`]
    `read(memory :> bytes(word_add (read r s) (word k),8 * 4)) s` in
  vsubst [r,`r:(armstate,int64)component`]
   (end_itlist (curry mk_pair)
     (`read(memory :> bytes(read r s,8 * 4)) s` :: map rd (1--(n-1))));;

let P256_DMUL_JADD_TAC code =
  let off,mc,th,_ = code.p256_dac_jadd in
  P256_DMUL_CALL_TAC code (off,mc,P256_DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; p256_dmul_coords 3 `X1`;
    `read X2 s`; p256_dmul_coords 3 `X2`];;

let P256_DMUL_JDOUBLE_TAC code =
  let off,mc,th,_ = code.p256_dac_jdouble in
  P256_DMUL_CALL_TAC code (off,mc,P256_DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; p256_dmul_coords 3 `X1`];;

let P256_DMUL_JMIXADD_TAC code =
  let off,mc,th,_ = code.p256_dac_jmixadd in
  P256_DMUL_CALL_TAC code (off,mc,P256_DMUL_POINT_RULE th)
   [`read X0 s`; `read X1 s`; p256_dmul_coords 3 `X1`;
    `read X2 s`; p256_dmul_coords 2 `X2`];;

let P256_DMUL_INV_TAC code =
  let off,mc,th,_ = code.p256_dac_inv in
  P256_DMUL_CALL_TAC code (off,mc,th)
   [`read X0 s`; `read X1 s`; p256_dmul_coords 1 `X1`];;

let P256_DMUL_MUL_TAC code =
  let off,mc,th,_ = code.p256_dac_mul in
  P256_DMUL_GEN_CALL_TAC false code (off,mc,th)
   [`read X0 s`; `read X1 s`; `read X2 s`;
    p256_dmul_coords 1 `X1`; p256_dmul_coords 1 `X2`];;

(* The same for memory safety, with the callee safety theorems without their *)
(* f_events part, since the event trace of the dmul depends on the scalars.  *)

let P256_DMUL_MS_CALL_TAC stack code (off,mc,_,th) args =
  P256_DMUL_GEN_CALL_TAC stack code (off,mc,P256_DMUL_MEMSAFE_OF_SAFE th)
   (`read events s`::args);;

let P256_DMUL_JADD_MS_TAC code =
  P256_DMUL_MS_CALL_TAC true code code.p256_dac_jadd
   [`read X0 s`; `read X1 s`; `read X2 s`];;

let P256_DMUL_JDOUBLE_MS_TAC code =
  P256_DMUL_MS_CALL_TAC true code code.p256_dac_jdouble
   [`read X0 s`; `read X1 s`];;

let P256_DMUL_JMIXADD_MS_TAC code =
  P256_DMUL_MS_CALL_TAC true code code.p256_dac_jmixadd
   [`read X0 s`; `read X1 s`; `read X2 s`];;

let P256_DMUL_INV_MS_TAC code =
  P256_DMUL_MS_CALL_TAC true code code.p256_dac_inv
   [`read X0 s`; `read X1 s`];;

let P256_DMUL_MUL_MS_TAC code =
  P256_DMUL_MS_CALL_TAC false code code.p256_dac_mul
   [`read X0 s`; `read X1 s`; `read X2 s`];;

(* ------------------------------------------------------------------------- *)
(* Generic tactics. P256_DMUL_PC_REWRITE_TAC n ths rewrites the PC           *)
(* assumption of state n with ths; P256_DMUL_BRANCH_TAC n tac1 tac2 splits   *)
(* on the condition of a conditional PC there. P256_DMUL_LOCAL_SIM_TAC       *)
(* (execth,th) ilist n simulates a call of a local subroutine, whose theorem *)
(* th is stated on the whole code (PC = word(pc + offset)), instantiating it *)
(* with ilist (in which s stands for the state before the call);             *)
(* P256_DMUL_LOCAL_MS_SIM_TAC does the same for a memory safety theorem,     *)
(* instantiated with `read events s`, whose addresses must first be          *)
(* normalized as those of the precondition.                                  *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_PC_REWRITE_TAC n ths =
  let pat = vsubst [p256_dmul_state n,`s:armstate`] `read PC s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

let P256_DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let pat = vsubst [p256_dmul_state n,`s:armstate`] `read PC s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [P256_DMUL_PC_REWRITE_TAC n [ASSUME c] THEN tac1;
        P256_DMUL_PC_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

let P256_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n =
  let sname' = "s"^string_of_int n in
  let ilist = map (vsubst[p256_dmul_state(n-1),`s:armstate`]) ilist0 in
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

let P256_DMUL_NORMALIZE_EVENTS_TAC n =
  let pat = vsubst [p256_dmul_state n,`s:armstate`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let P256_DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  P256_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  P256_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* Abbreviate the reads of 4 words at stackpointer + offs in state n. *)

let P256_DMUL_ABBREV_READS_TAC n names offs =
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
                     p256_dmul_sp_read off (p256_dmul_state n))))
   names offs);;

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine. Its functional correctness and memory *)
(* safety are proved together, since the memory safety of the table lookups  *)
(* in the main loop depends on the digits; the plain correctness form        *)
(* follows.                                                                  *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_WORD_JSHL_1 = prove
 (`!n. n < 64 ==> word_jshl (word 1:int64) (word n) = word(2 EXP n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_jshl; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 64 ==> n < 2 EXP 64`] THEN
  REWRITE_TAC[word_shl; VAL_WORD_1; MULT_CLAUSES]);;

let P256_DMUL_RECODE_BIT = prove
 (`!k j. j < 2 EXP 64
         ==> word_and (word_jushr (word (bigdigit k (j DIV 64)):int64)
                                  (word j))
                      (word 1) =
             word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; WORD_AND_1; BIT_WORD_USHR; BIT_WORD;
              DIMINDEX_64] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_LT_EQ; ARITH_EQ; P256_DMUL_ODD_BIGDIGIT] THEN
  REWRITE_TAC[WORD_BITVAL]);;

let P256_DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 257
        ==> word_add
             (if ~(val (word_and (word (p256_wnaf_win w k i))
                                 (word 1):int64) = 0)
              then word_and (word (p256_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p256_wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (p256_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P256_DMUL_RECODE_BIT;
               ARITH_RULE `i < 257 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; P256_DMUL_VAL_WORD_AND_1] THEN
  REWRITE_TAC[GSYM ADD1; p256_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN;
                 ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `p256_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let P256_DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~(val (word_and (word (p256_wnaf_win w k i))
                                (word 1):int64) = 0)
             then word_sub (word (p256_wnaf_win w k i))
                   (word_shl (word_and (word (p256_wnaf_win w k i))
                                       (word (2 EXP (w - 1)))) 1)
             else word 0) = iword(p256_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P256_DMUL_VAL_WORD_AND_1; p256_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `2 EXP (w - 1) < 2 EXP 64` ASSUME_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[P256_DMUL_WORD_SHL_WORD_SMALL] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> 1 + (w - 1) = w`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_SHL_0; WORD_SUB_0; GSYM WORD_IWORD]]);;

let P256_DMUL_LOCAL_RECODE_MEMSAFE_PROVE code =
  let inst = p256_dmul_inst code and execth = code.p256_dac_exec in
  prove
   (inst
     `!out sc w k pc (tables:num) returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 256 /\
        nonoverlapping (out,257) (word pc,dmul_size) /\
        nonoverlapping (out,257) (sc,40)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x58c) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,5) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,257)) s =
                  p256_wnaf_bytes w k 257 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,40; out,257] [out,257])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,257)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ENSURES_WHILE_PUP_TAC `257` `pc + 0x5ac` `pc + 0x5f0`
     `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
             read X5 s = word(2 EXP (w - 1)) /\
             read X7 s = word(p256_wnaf_win w k i) /\ read X8 s = word i /\
             read X30 s = returnaddress /\
             read (memory :> bytes(sc,40)) s = k /\
             read (memory :> bytes(out,i)) s = p256_wnaf_bytes w k i /\
             (exists ea. read events s = APPEND ea e /\
                         memaccess_inbounds ea [sc,40; out,257] [out,257])) /\
            (read ZF s <=> i = 257)` THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `40 = 8 * 5`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (1--8) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
      P256_DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[P256_DMUL_WORD_JSHL_1;
                   ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                   P256_DMUL_WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`;
                   LE_1; EXP_EQ_0; ARITH_EQ; WORD_AND_MASK_WORD;
                   p256_wnaf_win; VAL_WORD_BIGDIGIT] THEN
      REWRITE_TAC[p256_wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
      ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

      (*** Loop body ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[P256_DMUL_READ_MEMORY_BYTES_STEP] THEN
      ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--9) THEN
      SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
        ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL;
                     ARITH_RULE `i < 257 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X13 s9 = a`) o concl)) THEN
        DISCH_TAC] THEN
      SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
      ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(i + w) DIV 64 < 5` ASSUME_TAC THENL
       [UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `read (memory :> bytes64
               (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
        word(bigdigit k ((i + w) DIV 64))`
      ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        REWRITE_TAC[ARITH_RULE `40 = 8 * 5`;
                    GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
        REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
        ASM_SIMP_TAC[ARITH_RULE
         `i < 257 /\ w <= 8 ==> (i + w) DIV 64 < 5`] THEN
        REWRITE_TAC[WORD_VAL];
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (10--10) THEN
      SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM WORD_ADD];
        FIRST_X_ASSUM(K ALL_TAC o check
         (can (term_match [] `read X12 s10 = a`) o concl)) THEN
        DISCH_TAC] THEN
      SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
        ALL_TAC] THEN
      ARM_STEPS_TAC execth (11--17) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P256_DMUL_MEMSAFE_CONJ_TAC THEN
      ASM_SIMP_TAC[P256_DMUL_RECODE_WIN; P256_DMUL_RECODE_DIGIT;
                   P256_DMUL_ZF_257] THEN
      REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p256_wnaf_bytes] THEN
      REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                  MOD_MOD_EXP_MIN] THEN
      CONV_TAC NUM_REDUCE_CONV;

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LT_IMP_NE] THEN
      ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P256_DMUL_MEMSAFE_CONJ_TAC;

      (*** Exit ***)

      REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      P256_DMUL_MEMSAFE_CONJ_TAC]);;

let P256_DMUL_LOCAL_RECODE_CORRECT_PROVE code ms_th =
  prove
   (p256_dmul_inst code
     `!out sc w k pc (tables:num) returnaddress.
        2 <= w /\ w <= 8 /\ k < 2 EXP 256 /\
        nonoverlapping (out,257) (word pc,dmul_size) /\
        nonoverlapping (out,257) (sc,40)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x58c) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,5) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,257)) s =
                  p256_wnaf_bytes w k 257)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,257)])`,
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
(* The local checked mixed addition subroutine: acc := acc + (+/-)E for the  *)
(* table entry E selected by the odd digit d, doubling instead when the      *)
(* points coincide. The stack region is (stackpointer,p256_dac_frame + 320)  *)
(* and the accumulator is at the SP of the call, stackpointer +              *)
(* p256_dac_frame.                                                           *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 64
        ==> (ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1)) (word 0):int64) < &0 <=>
             neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let P256_DMUL_ADDCHK_ABS = prove
 (`!neg idx.
        idx < 64
        ==> (if ~(ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                                 else word (2 * idx + 1)) (word 0):int64) < &0)
             then (if neg then word_neg (word (2 * idx + 1))
                   else word (2 * idx + 1))
             else word_neg (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1))) =
            word(2 * idx + 1):int64`,
  SIMP_TAC[P256_DMUL_ADDCHK_SIGN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[WORD_NEG_NEG]);;

let P256_DMUL_ADDCHK_OFFSET = prove
 (`!idx. idx < 64
         ==> word_shl (word_ushr (word(2 * idx + 1)) 1) 6:int64 =
             word(64 * idx)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_DMUL_OR4_EQ_0 = prove
 (`!a b c d:int64.
     val(word_or (word_or a b) (word_or c d)) = 0 <=>
     bignum_of_wordlist [a;b;c;d] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

let P256_DMUL_LOCAL_ADDCHK_CORRECT_PROVE code =
  let inst = p256_dmul_inst code and execth = code.p256_dac_exec
  and rep = code.p256_dac_rep and b = code.p256_dac_frame in
  let jmixadd = P256_DMUL_JMIXADD_TAC code and mul = P256_DMUL_MUL_TAC code
  and jdouble = P256_DMUL_JDOUBLE_TAC code in
  let rd off n = p256_dmul_sp_read (b + off) (p256_dmul_state n) in
  prove
   (inst
     `!tab d idx tx ty x y z pc (tables:num) stackpointer returnaddress.
        aligned 16 stackpointer /\ idx < 64 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,dmul_b + 320) (word pc,dmul_size) /\
        nonoverlapping (stackpointer,dmul_b + 320)
                       (word_add tab (word(64 * idx)),64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x5f8) /\
                  read SP s = word_add stackpointer (word dmul_b) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  bignum_from_memory (word_add tab (word(64 * idx)),4) s =
                  tx /\
                  bignum_from_memory (word_add tab (word(64 * idx + 32)),4) s =
                  ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word dmul_b),4) s = (x,y,z))
             (\s. read PC s = returnaddress /\
                  !Q E. Q IN group_carrier p256_group /\ rep Q (x,y,z) /\
                        E IN group_carrier p256_group /\ rep2 E (tx,ty)
                        ==> rep (group_mul p256_group Q
                                  (if d < &0 then group_inv p256_group E
                                   else E))
                                (bignum_triple_from_memory
                                  (word_add stackpointer (word dmul_b),4) s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 320)])`,

    (*** Initial normalization, SP preservation ***)

    REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P256_DMUL_IWORD_SIGNED_ODD) THEN
    SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_add tab (word(64 * idx + 32)):int64 =
      word_add (word_add tab (word(64 * idx))) (word 32)`] THEN
    ABBREV_TAC `ent = word_add tab (word(64 * idx)):int64` THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN

    (*** Push, pointer computation, copy of x, conditional negation of y ***)

    ENSURES_INIT_TAC "s0" THEN
    BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 4)) s0` THEN
    BIGNUM_LDIGITIZE_TAC "ty_"
     `read (memory :> bytes (word_add ent (word 32),8 * 4)) s0` THEN
    ARM_STEPS_TAC execth (1--5) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[P256_DMUL_ADDCHK_ABS; P256_DMUL_ADDCHK_OFFSET;
                ASSUME `idx < 64`] o
      check (can (term_match [] `read X0 s5 = a`) o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `word_add tab (word (64 * idx)) = ent:int64`]) THEN
    ARM_STEPS_TAC execth (6--11) THEN
    ARM_ACCSTEPS_TAC execth [13;15;16;18] (12--18) THEN
    ARM_STEPS_TAC execth (19--19) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[P256_DMUL_ADDCHK_SIGN; ASSUME `idx < 64`] o
      check (can (term_match [] `read NF s19 <=> a`) o concl)) THEN
    ARM_STEPS_TAC execth (20--29) THEN

    (*** The mixed addition and the test of its z coordinate ***)

    ABBREV_TAC `tyy = bignum_of_wordlist
     [if neg then sum_s13 else ty_0; if neg then sum_s15 else ty_1;
      if neg then sum_s16 else ty_2; if neg then sum_s18 else ty_3]` THEN
    SUBGOAL_THEN
     (mk_conj(mk_eq(rd 192 29,`tx:num`),mk_eq(rd 224 29,`tyy:num`)))
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    jmixadd 30 THEN
    BIGNUM_LDIGITIZE_TAC "ax_" (rd 96 30) THEN
    BIGNUM_LDIGITIZE_TAC "ay_" (rd 128 30) THEN
    BIGNUM_LDIGITIZE_TAC "az_" (rd 160 30) THEN
    ARM_STEPS_TAC execth (31--36) THEN

    (*** Characterize the conditionally negated y coordinate ***)

    SUBGOAL_THEN `ty < p_256 ==> tyy = (if neg then p_256 - ty else ty)`
    ASSUME_TAC THENL
     [P256_DMUL_EXPAND_WL_TAC `tyy:num` THEN
      P256_DMUL_EXPAND_WL_TAC `ty:num` THEN
      DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `2 EXP 256` THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[p_256] THEN ARITH_TAC;
        BOUNDER_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE;
        ASSUME `bignum_of_wordlist [ty_0; ty_1; ty_2; ty_3] < p_256`] THEN
      REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
      REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
      REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
      ALL_TAC] THEN

    (*** Case split on the z coordinate of the sum ***)

    P256_DMUL_PC_REWRITE_TAC 36 [P256_DMUL_OR4_EQ_0] THEN
    ASM_CASES_TAC `bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0` THENL
     [P256_DMUL_PC_REWRITE_TAC 36
       [ASSUME `bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0`] THEN

      (*** Zero z: compute y' * z^3 and compare it with y ***)

      ARM_STEPS_TAC execth (37--40) THEN
      mul 41 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 256 41) THEN
      rep.p256_dmr_mul_step_tac THEN
      ARM_STEPS_TAC execth (42--45) THEN
      SUBGOAL_THEN
       (mk_eq(rd 256 45,`bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3]`))
      ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mul 46 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 288 46) THEN
      rep.p256_dmr_mul_step_tac THEN
      ARM_STEPS_TAC execth (47--50) THEN
      SUBGOAL_THEN
       (mk_eq(rd 288 50,`bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3]`))
      ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mul 51 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 256 51) THEN
      rep.p256_dmr_mul_step_tac THEN
      BIGNUM_LDIGITIZE_TAC "y_" (rd 32 51) THEN
      ARM_STEPS_TAC execth (52--63) THEN
      P256_DMUL_PC_REWRITE_TAC 63 [P256_DMUL_XOR4_EQ_0;
        ASSUME `bignum_of_wordlist [y_0; y_1; y_2; y_3] = y`] THEN
      ASM_CASES_TAC `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y` THENL
       [P256_DMUL_PC_REWRITE_TAC 63 [ASSUME
         `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y`] THEN

        (*** Equal: the points coincide so double the accumulator ***)

        ARM_STEPS_TAC execth (64--66) THEN
        SUBGOAL_THEN (mk_eq(rd 32 66,`y:num`)) ASSUME_TAC THENL
         [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        jdouble 67 THEN
        BIGNUM_LDIGITIZE_TAC "dx_" (rd 0 67) THEN
        BIGNUM_LDIGITIZE_TAC "dy_" (rd 32 67) THEN
        BIGNUM_LDIGITIZE_TAC "dz_" (rd 64 67) THEN
        ARM_STEPS_TAC execth (68--70) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        rep.p256_dmr_addchk_prelude_tac THEN rep.p256_dmr_addchk_eq_tac THEN
        SUBGOAL_THEN `Q = (if neg then group_inv p256_group E else E)`
         (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o
          check (fun th -> is_forall (concl th) &&
                           length(fst(strip_forall(concl th))) = 1)) THEN
        ASM_REWRITE_TAC[];

        P256_DMUL_PC_REWRITE_TAC 63 [ASSUME
         `~(bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y)`] THEN

        (*** Not equal: the points are negatives, copy the zero sum ***)

        ARM_STEPS_TAC execth (64--77) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        rep.p256_dmr_addchk_prelude_tac THEN rep.p256_dmr_addchk_eq_tac THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o
          check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
        ASM_REWRITE_TAC[]];

      P256_DMUL_PC_REWRITE_TAC 36
       [ASSUME `~(bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0)`] THEN

      (*** Nonzero z: the points were distinct, copy the sum ***)

      ARM_STEPS_TAC execth (37--50) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      rep.p256_dmr_addchk_prelude_tac THEN ASM_MESON_TAC[]]);;

let P256_DMUL_LOCAL_ADDCHK_MEMSAFE_PROVE code =
  let execth = code.p256_dac_exec and b = code.p256_dac_frame in
  let jmixadd = P256_DMUL_JMIXADD_MS_TAC code
  and mul = P256_DMUL_MUL_MS_TAC code
  and jdouble = P256_DMUL_JDOUBLE_MS_TAC code in
  let rd off n = p256_dmul_sp_read (b + off) (p256_dmul_state n) in
  prove
   (p256_dmul_inst code
     `!tab d idx pc (tables:num) stackpointer returnaddress e.
        aligned 16 stackpointer /\ idx < 64 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,dmul_b + 320) (word pc,dmul_size) /\
        nonoverlapping (stackpointer,dmul_b + 320)
                       (word_add tab (word(64 * idx)),64)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                  read PC s = word(pc + 0x5f8) /\
                  read SP s = word_add stackpointer (word dmul_b) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(64 * idx)),64;
                       stackpointer,dmul_b + 320]
                      [stackpointer,dmul_b + 320])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 320)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P256_DMUL_IWORD_SIGNED_ODD) THEN
    SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
    ABBREV_TAC `ent = word_add tab (word(64 * idx)):int64` THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_INIT_TAC "s0" THEN
    ARM_STEPS_TAC execth (1--5) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      SIMP_RULE[P256_DMUL_ADDCHK_ABS; P256_DMUL_ADDCHK_OFFSET;
                ASSUME `idx < 64`] o
      check (can (term_match [] `read X0 s5 = a`) o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [ASSUME `word_add tab (word (64 * idx)) = ent:int64`]) THEN
    ARM_STEPS_TAC execth (6--29) THEN
    jmixadd 30 THEN BIGNUM_LDIGITIZE_TAC "az_" (rd 160 30) THEN
    ARM_STEPS_TAC execth (31--36) THEN
    P256_DMUL_BRANCH_TAC 36
     (ARM_STEPS_TAC execth (37--50) THEN P256_DMUL_MS_FINAL_TAC)
     (ARM_STEPS_TAC execth (37--40) THEN mul 41 THEN
      ARM_STEPS_TAC execth (42--45) THEN mul 46 THEN
      ARM_STEPS_TAC execth (47--50) THEN mul 51 THEN
      BIGNUM_LDIGITIZE_TAC "vv_" (rd 256 51) THEN
      BIGNUM_LDIGITIZE_TAC "y_" (rd 32 51) THEN
      ARM_STEPS_TAC execth (52--63) THEN
      P256_DMUL_BRANCH_TAC 63
       (ARM_STEPS_TAC execth (64--77) THEN P256_DMUL_MS_FINAL_TAC)
       (ARM_STEPS_TAC execth (64--66) THEN jdouble 67 THEN
        ARM_STEPS_TAC execth (68--70) THEN P256_DMUL_MS_FINAL_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The main loop, from pc + 0x508 to pc + 0x544. In the iteration for        *)
(* i = 256, ..., 0 the accumulator is doubled and then the signed table      *)
(* entries for digit i of the two scalars are added by the checked addition: *)
(* the P digit (w = 5) with the table at atab, the G digit (w = 8) with the  *)
(* static table.                                                             *)
(* ------------------------------------------------------------------------- *)

(* Calls of the checked addition, with theorem th from the two functions     *)
(* above; d is the digit, idx the index of its entry, tx and ty the entry.   *)

let P256_DMUL_LOCAL_ADDCHK_TAC code th dtm idxtm txtm tytm =
  let th' =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] th)) in
  P256_DMUL_LOCAL_SIM_TAC (code.p256_dac_exec,th')
   [`read X0 s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(read SP s,8 * 4)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 32),8 * 4)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 64),8 * 4)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`; `read X30 s`];;

let P256_DMUL_LOCAL_ADDCHK_MS_TAC code th dtm idxtm =
  P256_DMUL_LOCAL_MS_SIM_TAC (code.p256_dac_exec,th)
   [`read X0 s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read X30 s`; `read events s`];;

(* Abbreviate the accumulator in state n. *)

let P256_DMUL_ABBREV_ACC_TAC code n names =
  P256_DMUL_ABBREV_READS_TAC n names
   (map (fun k -> code.p256_dac_frame + k) [0;32;64]);;

(* Digit i of the scalar k (window w) is read from the digit array at offset *)
(* off of the frame in state n + 1 and sign-extended into X1 in state n + 2; *)
(* the PC of state n + 3 tests it for zero. P256_DMUL_DIGIT_CASES_TAC code w *)
(* k idx n tac0 tac1 splits on that test at state n: tac0 is for a zero      *)
(* digit, tac1 for a digit +/-(2 * idx + 1), from state n + 2.               *)

let P256_DMUL_DIGIT_X1_TAC code w k n =
  let bth =
    prove(vsubst [w,`w:num`; k,`k:num`] `abs(p256_wnaf_digit w k i) < &128`,
          MATCH_MP_TAC P256_DMUL_DIGIT_SMALL THEN CONV_TAC NUM_REDUCE_CONV) in
  let pat = vsubst [p256_dmul_state n,`s:armstate`] `read X1 s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP P256_DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl)) THEN
  ARM_STEPS_TAC code.p256_dac_exec [n+1] THEN
  P256_DMUL_PC_REWRITE_TAC (n+1) [MATCH_MP P256_DMUL_IWORD_EQ_0 bth];;

let P256_DMUL_DIGIT_TAC code off w k n =
  let a = vsubst [mk_small_numeral(code.p256_dac_frame + off),`off:num`]
           `word_add stackpointer (word off):int64` in
  ARM_STEPS_TAC code.p256_dac_exec [n+1] THEN
  MP_TAC(SPECL [a; w; k; `257`; `i:num`; p256_dmul_state(n+1)]
         P256_DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC code.p256_dac_exec [n+2] THEN
  P256_DMUL_DIGIT_X1_TAC code w k (n+2);;

let P256_DMUL_DIGIT_CASES_TAC code w k idx n tac0 tac1 =
  let dz =
    mk_eq(list_mk_comb(`p256_wnaf_digit`,[w; k; `i:num`]),`&0:int`) in
  ASM_CASES_TAC dz THENL
   [P256_DMUL_PC_REWRITE_TAC n [ASSUME dz] THEN tac0;
    P256_DMUL_PC_REWRITE_TAC n [ASSUME(mk_neg dz)] THEN
    MP_TAC(SPECL [w; k; `i:num`] P256_DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN idx (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC code.p256_dac_exec [n+1;n+2] THEN tac1];;

(* The entry idx of the table of len bytes at a, read as v, in state n. *)

let P256_DMUL_TABLE_ENTRY_TAC a len v idx bnd n =
  MP_TAC(SPECL [a; len; v; idx; p256_dmul_state n]
         P256_DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC bnd THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV));;

(* The ghosts of the loop body: the table atv and the accumulator. *)

let P256_DMUL_LOOP_GHOST_TAC code =
  let inst = p256_dmul_inst code in
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   (inst `read (memory :> bytes(word_add stackpointer
                                  (word(dmul_b + 1088)),512))`) THEN
  GHOST_INTRO_TAC `Xa:num`
   (inst `bignum_from_memory (word_add stackpointer (word dmul_b),4)`) THEN
  GHOST_INTRO_TAC `Ya:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 32)),4)`) THEN
  GHOST_INTRO_TAC `Za:num`
   (inst `bignum_from_memory
           (word_add stackpointer (word(dmul_b + 64)),4)`) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

(* The G digit from state n, and the end of the iteration. *)

let P256_DMUL_GPART_TAC code addchk_th n =
  let execth = code.p256_dac_exec in
  P256_DMUL_DIGIT_TAC code 2289 `8` `m:num` n THEN
  P256_DMUL_DIGIT_CASES_TAC code `8` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC execth [n+4] THEN
    P256_DMUL_LOOP_FINAL_TAC THEN P256_DMUL_BODY_MATH_TAC)
   (P256_DMUL_TABLE_ENTRY_TAC `word tables:int64` `4096` `gtv:num` `idx2:num`
      `idx2 < 64` (n+5) THEN
    P256_DMUL_LOCAL_ADDCHK_TAC code addchk_th `p256_wnaf_digit 8 m i`
      `idx2:num` `(gtv DIV 2 EXP (512 * idx2)) MOD 2 EXP 256`
      `(gtv DIV 2 EXP (512 * idx2 + 256)) MOD 2 EXP 256` (n+6) THEN
    P256_DMUL_ABBREV_ACC_TAC code (n+6) ["X4a";"Y4a";"Z4a"] THEN
    P256_DMUL_FOLD_ADD_TAC code.p256_dac_rep.p256_dmr_inv_addg
     [ASSUME `idx2 < 64`;
      ASSUME `p256_wnaf_digit 8 m i = &(2 * idx2 + 1) \/
              p256_wnaf_digit 8 m i = --(&(2 * idx2 + 1))`;
      ASSUME(list_mk_comb(code.p256_dac_rep.p256_dmr_tabok,
                          [`G_256`; `64`; `gtv:num`]))] THEN
    ARM_STEPS_TAC execth [n+7] THEN
    P256_DMUL_LOOP_FINAL_TAC THEN P256_DMUL_BODY_MATH_TAC);;

let P256_DMUL_MS_GPART_TAC code addchk_th n =
  let execth = code.p256_dac_exec in
  P256_DMUL_DIGIT_TAC code 2289 `8` `m:num` n THEN
  P256_DMUL_DIGIT_CASES_TAC code `8` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC execth [n+4] THEN P256_DMUL_MS_LOOP_FINAL_TAC)
   (P256_DMUL_LOCAL_ADDCHK_MS_TAC code addchk_th `p256_wnaf_digit 8 m i`
      `idx2:num` (n+6) THEN
    ARM_STEPS_TAC execth [n+7] THEN P256_DMUL_MS_LOOP_FINAL_TAC);;

(* The invariant: in iteration i the accumulator represents                  *)
(* top_5(nq,i) * Q + top_8(m,i) * G for each point Q with R Q, which also    *)
(* has the table at atab.                                                    *)

let p256_dmul_loopinv code = p256_dmul_inst code
 `\i s.
   (read SP s = word_add stackpointer (word dmul_b) /\
    read X19 s = word tables /\
    read X24 s = word_sub (word i) (word 1) /\
    read (memory :> bytes(word tables,4096)) s = gtv /\
    read (memory :> bytes(word_add stackpointer
                            (word(dmul_b + 2032)),257)) s =
      p256_wnaf_bytes 5 nq 257 /\
    read (memory :> bytes(word_add stackpointer
                            (word(dmul_b + 2289)),257)) s =
      p256_wnaf_bytes 8 m 257 /\
    !Q. R Q
        ==> Q IN group_carrier p256_group /\
            tabok Q 8
             (read (memory :> bytes(word_add stackpointer
                                      (word(dmul_b + 1088)),512)) s) /\
            rep (group_mul p256_group
                  (group_zpow p256_group Q (p256_wnaf_top 5 nq i))
                  (group_zpow p256_group G_256 (p256_wnaf_top 8 m i)))
                (bignum_triple_from_memory
                  (word_add stackpointer (word dmul_b),4) s)) /\
   (read CF s <=> ~(i = 0))`;;

let P256_DMUL_MAINLOOP_CORRECT_PROVE code addchk_th =
  let inst = p256_dmul_inst code and execth = code.p256_dac_exec
  and rep = code.p256_dac_rep in
  let jdouble = P256_DMUL_JDOUBLE_TAC code in
  prove
   (inst
     `!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word tables,4096) /\
       nq < 2 EXP 256 /\ m < 2 EXP 256 /\ tabok G_256 64 gtv
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x508) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X24 s = word 256 /\
                 read (memory :> bytes(word tables,4096)) s = gtv /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2032)),257)) s =
                   p256_wnaf_bytes 5 nq 257 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2289)),257)) s =
                   p256_wnaf_bytes 8 m 257 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word dmul_b),96)) s = 0 /\
                 !Q. R Q
                     ==> Q IN group_carrier p256_group /\
                         tabok Q 8
                          (read (memory :> bytes(word_add stackpointer
                                     (word(dmul_b + 1088)),512)) s))
            (\s. read PC s = word(pc + 0x544) /\
                 !Q. R Q
                     ==> rep (group_mul p256_group
                               (group_pow p256_group Q nq)
                               (group_pow p256_group G_256 m))
                             (bignum_triple_from_memory
                               (word_add stackpointer (word dmul_b),4) s))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X24; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 2560)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `257` `pc + 0x508` `pc + 0x540`
     (p256_dmul_loopinv code) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      (*** Initialization ***)

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[P256_WNAF_TOP_257; GROUP_ZPOW_0] THEN
      CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; rep.p256_dmr_represents_zero];

      (*** Loop body: double, then the P digit, then the G digit ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      P256_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
      P256_DMUL_ABBREV_ACC_TAC code 4 ["X2a";"Y2a";"Z2a"] THEN
      P256_DMUL_FOLD_DOUBLE_TAC rep.p256_dmr_inv_double THEN
      P256_DMUL_DIGIT_TAC code 2032 `5` `nq:num` 4 THEN
      P256_DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (P256_DMUL_GPART_TAC code addchk_th 7)
       (SUBGOAL_THEN `idx1 < 64` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        P256_DMUL_TABLE_ENTRY_TAC
          (inst `word_add stackpointer (word(dmul_b + 1088)):int64`)
          `512` `atv:num` `idx1:num` `idx1 < 8` 9 THEN
        P256_DMUL_LOCAL_ADDCHK_TAC code addchk_th `p256_wnaf_digit 5 nq i`
          `idx1:num` `(atv DIV 2 EXP (512 * idx1)) MOD 2 EXP 256`
          `(atv DIV 2 EXP (512 * idx1 + 256)) MOD 2 EXP 256` 10 THEN
        P256_DMUL_ABBREV_ACC_TAC code 10 ["X3a";"Y3a";"Z3a"] THEN
        P256_DMUL_FOLD_ADD_TAC rep.p256_dmr_inv_addq
         [ASSUME `idx1 < 8`;
          ASSUME `p256_wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
                  p256_wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`] THEN
        P256_DMUL_GPART_TAC code addchk_th 10);

      (*** Back edge ***)

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN P256_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth [1] THEN P256_DMUL_LOOP_FINAL_TAC;

      (*** Exit ***)

      P256_DMUL_LOOP_GHOST_TAC code THEN
      ARM_STEPS_TAC execth [1] THEN P256_DMUL_LOOP_FINAL_TAC THEN
      X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
      ASM_SIMP_TAC[P256_WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

let P256_DMUL_MAINLOOP_MEMSAFE_PROVE code addchk_th =
  let inst = p256_dmul_inst code and execth = code.p256_dac_exec in
  let jdouble = P256_DMUL_JDOUBLE_MS_TAC code in
  let loopinv = inst
   `\i s.
     (read SP s = word_add stackpointer (word dmul_b) /\
      read X19 s = word tables /\
      read X24 s = word_sub (word i) (word 1) /\
      read (memory :> bytes(word_add stackpointer
                              (word(dmul_b + 2032)),257)) s =
        p256_wnaf_bytes 5 nq 257 /\
      read (memory :> bytes(word_add stackpointer
                              (word(dmul_b + 2289)),257)) s =
        p256_wnaf_bytes 8 m 257 /\
      (exists ea. read events s = APPEND ea e /\
                  memaccess_inbounds ea
                    [word tables,4096; stackpointer,dmul_b + 2560]
                    [stackpointer,dmul_b + 2560])) /\
     (read CF s <=> ~(i = 0))` in
  let final_tac =
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC execth [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC in
  time prove
   (inst
     `!nq m pc tables stackpointer e.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word pc,dmul_size) /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word tables,4096)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x508) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read X19 s = word tables /\
                 read X24 s = word 256 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2032)),257)) s =
                   p256_wnaf_bytes 5 nq 257 /\
                 read (memory :> bytes(word_add stackpointer
                                         (word(dmul_b + 2289)),257)) s =
                   p256_wnaf_bytes 8 m 257 /\
                 read events s = e)
            (\s. read PC s = word(pc + 0x544) /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   memaccess_inbounds e2
                     [word tables,4096; stackpointer,dmul_b + 2560]
                     [stackpointer,dmul_b + 2560])
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X24; X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 2560)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ENSURES_WHILE_PDOWN_TAC `257` `pc + 0x508` `pc + 0x540` loopinv THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[] THEN P256_DMUL_MEMSAFE_CONJ_TAC THEN
      CONV_TAC WORD_REDUCE_CONV;

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[WORD_RULE
       `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
      ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
      ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
      P256_DMUL_DIGIT_TAC code 2032 `5` `nq:num` 4 THEN
      P256_DMUL_DIGIT_CASES_TAC code `5` `nq:num` `idx1:num` 7
       (P256_DMUL_MS_GPART_TAC code addchk_th 7)
       (SUBGOAL_THEN `idx1 < 64` ASSUME_TAC THENL
         [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
        P256_DMUL_LOCAL_ADDCHK_MS_TAC code addchk_th
          `p256_wnaf_digit 5 nq i` `idx1:num` 10 THEN
        P256_DMUL_MS_GPART_TAC code addchk_th 10);

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN final_tac;

      final_tac]);;

(* ------------------------------------------------------------------------- *)
(* The table of the odd multiples Q, 3 * Q, ..., 15 * Q of the point (x,y,z) *)
(* at jtab: from pc + 0x114 to pc + 0x4ec it is built in Jacobian            *)
(* coordinates, batch-inverted (prodz, invp, invz, invz2, invz3) and stored  *)
(* in affine form at atab.                                                   *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_PTABLE_SIM_TAC code =
  let execth = code.p256_dac_exec and rep = code.p256_dac_rep
  and b = code.p256_dac_frame in
  let jdouble = P256_DMUL_JDOUBLE_TAC code and jadd = P256_DMUL_JADD_TAC code
  and mul = P256_DMUL_MUL_TAC code and inv = P256_DMUL_INV_TAC code in
  let affine =
    let blk k =
      let sk = string_of_int k and sk1 = string_of_int (k-1) in
      [("iz"^sk,b+1856); ("ip"^sk1,b+1824); ("iza"^sk,b+1888);
       ("izb"^sk,b+1920); ("ax"^sk,b+1088+64*k); ("ay"^sk,b+1120+64*k)] in
    List.concat (map blk [7;6;5;4;3;2;1]) @
    [("iza0",b+1888); ("izb0",b+1920); ("ax0",b+1088); ("ay0",b+1120)] in
  ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
  P256_DMUL_ABBREV_READS_TAC 4 ["dqx";"dqy";"dqz"] [b+96;b+128;b+160] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    ARM_STEPS_TAC execth ((5*k)--(5*k+3)) THEN jadd (5*k+4) THEN
    P256_DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [b+320+96*k;b+352+96*k;b+384+96*k]) (1--7)) THEN
  EVERY (map (fun j ->
    let nm = "pz"^string_of_int j in
    ARM_STEPS_TAC execth ((40+5*j)--(43+5*j)) THEN mul (44+5*j) THEN
    P256_DMUL_ABBREV_READS_TAC (44+5*j) [nm] [b+1600+32*j] THEN
    rep.p256_dmr_mul_result_tac nm) (0--6)) THEN
  ARM_STEPS_TAC execth (75--77) THEN inv 78 THEN
  P256_DMUL_ABBREV_READS_TAC 78 ["ip7"] [b+1824] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    ARM_STEPS_TAC execth ((79+5*i)--(82+5*i)) THEN mul (83+5*i) THEN
    P256_DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off] THEN
    rep.p256_dmr_mul_result_tac nm) (0--45) affine);;

let P256_DMUL_PTABLE_MS_SIM_TAC code =
  let execth = code.p256_dac_exec in
  let jdouble = P256_DMUL_JDOUBLE_MS_TAC code
  and jadd = P256_DMUL_JADD_MS_TAC code
  and mul = P256_DMUL_MUL_MS_TAC code and inv = P256_DMUL_INV_MS_TAC code in
  ARM_STEPS_TAC execth (1--3) THEN jdouble 4 THEN
  EVERY (map (fun k ->
    ARM_STEPS_TAC execth ((5*k)--(5*k+3)) THEN jadd (5*k+4)) (1--7)) THEN
  EVERY (map (fun j ->
    ARM_STEPS_TAC execth ((40+5*j)--(43+5*j)) THEN mul (44+5*j)) (0--6)) THEN
  ARM_STEPS_TAC execth (75--77) THEN inv 78 THEN
  EVERY (map (fun i ->
    ARM_STEPS_TAC execth ((79+5*i)--(82+5*i)) THEN mul (83+5*i)) (0--45));;

let P256_DMUL_PTABLE_FINAL_TAC code =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `64 * 8 = 512`]
   (SPECL [p256_dmul_inst code
            `word_add stackpointer (word(dmul_b + 1088)):int64`; `8`]
     code.p256_dac_rep.p256_dmr_tabok_memory)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:armstate`) (frees(concl th)));;

let P256_DMUL_PTABLE_CORRECT_PROVE code =
  time prove
   (p256_dmul_inst code
     `!x y z pc (tables:num) stackpointer.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word pc,dmul_size)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x114) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 bignum_triple_from_memory
                   (word_add stackpointer (word(dmul_b + 320)),4) s = (x,y,z))
            (\s. read PC s = word(pc + 0x4ec) /\
                 !Q. Q IN group_carrier p256_group /\
                     ~(Q = group_id p256_group) /\ rep Q (x,y,z)
                     ==> tabok Q 8
                          (read (memory :> bytes(word_add stackpointer
                                     (word(dmul_b + 1088)),512)) s))
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 1952)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory;
                PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    P256_DMUL_PTABLE_SIM_TAC code THEN P256_DMUL_PTABLE_FINAL_TAC code THEN
    code.p256_dac_rep.p256_dmr_ptable_math_tac);;

let P256_DMUL_PTABLE_MEMSAFE_PROVE code =
  time prove
   (p256_dmul_inst code
     `!pc (tables:num) stackpointer e.
       aligned 16 stackpointer /\
       nonoverlapping (stackpointer,dmul_b + 2560) (word pc,dmul_size)
       ==> ensures arm
            (\s. aligned_bytes_loaded s (word pc) (dmul_mc pc tables) /\
                 read PC s = word(pc + 0x114) /\
                 read SP s = word_add stackpointer (word dmul_b) /\
                 read events s = e)
            (\s. read PC s = word(pc + 0x4ec) /\
                 exists e2.
                   read events s = APPEND e2 e /\
                   memaccess_inbounds e2 [stackpointer,dmul_b + 1952]
                                         [stackpointer,dmul_b + 1952])
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
             MAYCHANGE [memory :> bytes(stackpointer,dmul_b + 1952)])`,
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    P256_DMUL_PTABLE_MS_SIM_TAC code THEN P256_DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main body, from pc + 0x14 (after the push of the callee-saved         *)
(* registers and the stack allocation) to pc + 0x574. It tests z, and if     *)
(* z = 0 uses G with scalar 0 in place of the point (the first entry of the  *)
(* static table, with z coordinate p256_dmr_one); then it recodes the        *)
(* scalars, builds the table, runs the main loop and copies the accumulator  *)
(* to the output. The tactics take the local lemmas as a triple (recoding,   *)
(* table construction, main loop).                                           *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_LOCAL_RECODE_TAC code th wtm ktm =
  P256_DMUL_LOCAL_SIM_TAC
   (code.p256_dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`];;

let P256_DMUL_LOCAL_RECODE_MS_TAC code th wtm ktm =
  P256_DMUL_LOCAL_MS_SIM_TAC
   (code.p256_dac_exec,REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`; `read events s`];;

(* The bounds of the scalars n and m. *)

let P256_DMUL_SCALAR_BOUNDS_TAC =
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN BIGNUM_TERMRANGE_TAC `4` `m:num` THEN
  SUBGOAL_THEN `n < 2 EXP 256 /\ m < 2 EXP 256` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `256 = 64 * 4`]; ALL_TAC];;

(* The setup up to the test of z (state 15); then tac0 if z = 0, else tac1. *)

let P256_DMUL_ZTEST_TAC code (tac0:tactic) (tac1:tactic) =
  let pat = `read ZF s15 <=> a` in
  ARM_STEPS_TAC code.p256_dac_exec (1--3) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC code.p256_dac_exec (4--15) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] pat) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; P256_DMUL_OR4_EQ_0;
              ASSUME `bignum_of_wordlist [z_0; z_1; z_2; z_3] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] pat) o concl)) THEN
    ASSUME_TAC th) THENL [tac0; tac1];;

(* The scalars, stored with a zero top word, and their recoding, with the    *)
(* simulation recode of the recoding calls and the scalar nq of the point.   *)

let P256_DMUL_SCALARS_TAC code recode nq =
  let execth = code.p256_dac_exec in
  let rd off n =
    vsubst [mk_small_numeral(code.p256_dac_frame + off),`off:num`;
            p256_dmul_state n,`s:armstate`]
     `read (memory :> bytes(word_add stackpointer (word off),8 * 5)) s` in
  ARM_STEPS_TAC execth (16--60) THEN
  SUBGOAL_THEN (mk_eq(rd 1952 60,nq)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  recode `5` nq 61 THEN
  ARM_STEPS_TAC execth (62--65) THEN
  SUBGOAL_THEN (mk_eq(rd 1992 65,`m:num`)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P256_DMUL_WORDLIST5_0];
    ALL_TAC] THEN
  recode `8` `m:num` 66;;

(* After the main loop (state n): copy the accumulator to the output. *)

let P256_DMUL_OUTPUT_TAC code n =
  let b = code.p256_dac_frame and s = p256_dmul_state n in
  let fix = CONJ
   (WORD_RULE(p256_dmul_inst code
     `word_add (word_add stackpointer (word dmul_b)) (word (8 * 4)):int64 =
      word_add stackpointer (word(dmul_b + 32))`))
   (WORD_RULE(p256_dmul_inst code
     `word_add (word_add stackpointer (word dmul_b)) (word (16 * 4)):int64 =
      word_add stackpointer (word(dmul_b + 64))`)) in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[fix] o
    check (fun th -> is_forall(concl th) && free_in s (concl th))) THEN
  P256_DMUL_ABBREV_ACC_TAC code n ["rx";"ry";"rz"] THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (p256_dmul_sp_read b s) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (p256_dmul_sp_read (b + 32) s) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (p256_dmul_sp_read (b + 64) s) THEN
  ARM_STEPS_TAC code.p256_dac_exec ((n+1)--(n+12)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest after the test of z, for z = 0 (zcase = true) or z <> 0. *)

let P256_DMUL_MAIN_BRANCH_TAC code (recode_th,ptable_th,mainloop_th) zcase =
  let execth = code.p256_dac_exec and rep = code.p256_dac_rep
  and inst = p256_dmul_inst code and b = code.p256_dac_frame in
  let ptable_th' =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
       (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
         (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ] ptable_th))) in
  let nq = if zcase then `0` else `n:num` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,rep.p256_dmr_one
    else `x:num`,`y:num`,`z:num` in
  let rd off = p256_dmul_sp_read (b + off) (p256_dmul_state 66) in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_256`
    else inst `\Q:(int#int)option.
                 Q IN group_carrier p256_group /\ rep Q (x:num,y:num,z:num)` in
  let rlemma,rhyp =
    if zcase
    then rep.p256_dmr_r_zero,
         list_mk_comb(rep.p256_dmr_represents2,[`G_256`; `gx:num,gy:num`])
    else rep.p256_dmr_r_nonzero,`~(z = 0)` in
  P256_DMUL_SCALARS_TAC code (P256_DMUL_LOCAL_RECODE_TAC code recode_th)
   nq THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 320,jx); mk_eq(rd 352,jy); mk_eq(rd 384,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[rep.p256_dmr_one_th];
    ALL_TAC] THEN
  P256_DMUL_LOCAL_SIM_TAC (execth,ptable_th')
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] 67 THEN
  ABBREV_TAC(mk_eq(`atv:num`,
   vsubst [mk_small_numeral(b + 1088),`off:num`;
           p256_dmul_state 67,`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word off),512)) s`)) THEN
  ARM_STEPS_TAC execth (68--74) THEN
  SUBGOAL_THEN
   (vsubst [mk_small_numeral b,`off:num`; p256_dmul_state 74,`s:armstate`]
     `read (memory :> bytes(word_add stackpointer (word off),96)) s = 0`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `96 = 8 * 12`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM
   ((fun th -> ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  P256_DMUL_LOCAL_SIM_TAC (execth,mainloop_th)
   [rtm; nq; `m:num`; inst `num_of_bytelist dmul_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] 75 THEN
  P256_DMUL_OUTPUT_TAC code 75 THEN
  (if zcase then
     MATCH_MP_TAC rep.p256_dmr_final_zero THEN CONJ_TAC THENL
      [REFL_TAC;
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else ALL_TAC);;

let P256_DMUL_MS_MAIN_BRANCH_TAC code (recode_th,ptable_th,mainloop_th)
                                 zcase =
  let execth = code.p256_dac_exec in
  let nq = if zcase then `0` else `n:num` in
  P256_DMUL_SCALARS_TAC code (P256_DMUL_LOCAL_RECODE_MS_TAC code recode_th)
    nq THEN
  P256_DMUL_LOCAL_MS_SIM_TAC (execth,ptable_th)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 67 THEN
  ARM_STEPS_TAC execth (68--74) THEN
  P256_DMUL_LOCAL_MS_SIM_TAC (execth,mainloop_th)
   [nq; `m:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 75 THEN
  ARM_STEPS_TAC execth (76--87) THEN
  P256_DMUL_MS_FINAL_TAC;;

(* The proofs of P256_..._CORRECT and P256_..._MEMSAFE. *)

let P256_DMUL_CORRECT_TAC code ths =
  let rep = code.p256_dac_rep in
  let gtable = P256_DMUL_GTABLE_RULE rep code.p256_dac_data in
  let gtabok = P256_DMUL_GTABLE_TABOK_RULE rep gtable
  and gentry0 = P256_DMUL_GTABLE_ENTRY0_RULE rep gtable in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P256_DMUL_BYTES_LOADED_RULE code.p256_dac_data] THEN
  P256_DMUL_SCALAR_BOUNDS_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP gtabok) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP gentry0) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 4)) s0` THEN
  ABBREV_TAC
   `gy = read (memory :> bytes(word_add (word tables) (word 32),8 * 4))
         s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 32),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word tables,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 32),8 * 4)) s0` THEN
  P256_DMUL_ZTEST_TAC code
   (P256_DMUL_MAIN_BRANCH_TAC code ths true)
   (P256_DMUL_MAIN_BRANCH_TAC code ths false);;

let P256_DMUL_MEMSAFE_TAC code ths =
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              P256_DMUL_BYTES_LOADED_RULE code.p256_dac_data] THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,4)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,4)` THEN
  GHOST_INTRO_TAC `z:num`
   `bignum_from_memory (word_add point (word 64),4)` THEN
  P256_DMUL_SCALAR_BOUNDS_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 64),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes(scalar,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes(bscalar,8 * 4)) s0` THEN
  P256_DMUL_ZTEST_TAC code
   (P256_DMUL_MS_MAIN_BRANCH_TAC code ths true)
   (P256_DMUL_MS_MAIN_BRANCH_TAC code ths false);;

(* ------------------------------------------------------------------------- *)
(* The proofs of P256_..._SUBROUTINE_CORRECT from P256_..._CORRECT and of    *)
(* P256_..._SUBROUTINE_SAFE from P256_..._MEMSAFE. The code saves X19-X25    *)
(* and X30 and uses p256_dac_frame + 2624 bytes of stack. For the safety     *)
(* theorem the wrapper is done by hand, since the event trace of the code    *)
(* depends on the scalars.                                                   *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_SUBROUTINE_CORRECT_TAC code th =
  let ths = [P256_DMUL_BYTES_LOADED_RULE code.p256_dac_data;
             fst code.p256_dac_exec] in
  REWRITE_TAC ths THEN
  ARM_ADD_RETURN_STACK_TAC code.p256_dac_exec (REWRITE_RULE ths th)
   `[X19; X20; X21; X22; X23; X24; X25; X30]` (code.p256_dac_frame + 2624);;

let P256_DMUL_SUBROUTINE_SAFE_TAC code th =
  let execth = code.p256_dac_exec in
  let ths = [P256_DMUL_BYTES_LOADED_RULE code.p256_dac_data; fst execth] in
  let th' = REWRITE_RULE ths th in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] in
  REWRITE_TAC ths THEN REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC (code.p256_dac_frame + 2624) THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--5) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s5:armstate`] `read events s5 = e:(uarch_event)list`)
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
  ARM_BIGSTEP_TAC execth "s6" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC execth (7--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P256_DMUL_DISCHARGE_MEMSAFE_TAC;;

(* ------------------------------------------------------------------------- *)
(* The strong form of the mixed addition. The library theorems for           *)
(* p256_montjmixadd and p256_montjmixadd_alt only cover distinct inputs; the *)
(* checked addition also needs that the z coordinate of the output is 0 when *)
(* the inputs are the same point, as it is for the code. The two proofs      *)
(* prove that for the library code they call, using the lemmas below at the  *)
(* end: P256_DMUL_MIXSTRONG_SAMEPOINT_TAC proves                             *)
(*                                                                           *)
(*   P1 = P2                                                                 *)
(*   ==> represents_p256 P1 (x1,y1,z1) /\ represents2_p256 P2 (x2,y2)        *)
(*       ==> (z coordinate of the output) = 0                                *)
(*                                                                           *)
(* at the final state of a proof that has named the results of the field     *)
(* operations as the library proofs do. The output z coordinate is           *)
(* resz = montmul(xd,z1), where xd = x2a - x1 and x2a =                      *)
(* montmul(montsqr(z1),x2), and z1 <> 0 so the final multiplexing selects    *)
(* resz. When P1 = P2, x1 == x2 * z1^2 in the decoded domain, so xd == 0 and *)
(* resz == 0 (mod p_256), and resz < p_256.                                  *)
(* ------------------------------------------------------------------------- *)

let P256_DMUL_MIXSTRONG_UNILEMMA0 = prove
 (`x = a MOD p_256 ==> x < p_256 /\ &x = &a rem &p_256`,
  REWRITE_TAC[INT_OF_NUM_REM; p_256] THEN ARITH_TAC);;

let P256_DMUL_MIXSTRONG_UNILEMMA1 = prove
 (`&x = a rem &p_256 ==> x < p_256 /\ &x = a rem &p_256`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_256] THEN INT_ARITH_TAC);;

let P256_DMUL_MIXSTRONG_AFFINE = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_256)
                           (x rem &p_256,y rem &p_256,&1 rem &p_256) =
   SOME(x rem &p_256,y rem &p_256)`,
  MP_TAC(ISPEC `integer_mod_ring p_256` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_256; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let P256_DMUL_MIXSTRONG_REMCONG = prove
 (`!x y p:int. x = y rem p ==> (x == y) (mod p)`,
  SIMP_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

(* The algebra, with i = 1/R where R is the Montgomery radix. *)

let P256_DMUL_MIXSTRONG_RING = prove
 (`!i r p x1 x2 z1 zp2 x2a xd resz:int.
        (i * r == &1) (mod p) /\
        (i * x1 == (i * x2) * (i * z1) pow 2) (mod p) /\
        (zp2 == i * z1 pow 2) (mod p) /\
        (x2a == i * zp2 * x2) (mod p) /\
        (xd == x2a - x1) (mod p) /\
        (resz == i * xd * z1) (mod p)
        ==> (resz == &0) (mod p)`,
  CONV_TAC INTEGER_RULE);;

(* If a Montgomery-Jacobian triple and a Montgomery affine pair represent    *)
(* the same point, then z1 <> 0 and x1 == x2 * z1^2 in the decoded           *)
(* (Montgomery) domain.                                                      *)

let P256_DMUL_MIXSTRONG_SAME = prove
 (`!P x1 y1 z1 x2 y2.
        represents_p256 P (x1,y1,z1) /\ represents2_p256 P (x2,y2)
        ==> ~(z1 = 0) /\
            (&(inverse_mod p_256 (2 EXP 256) * x1):int ==
             &(inverse_mod p_256 (2 EXP 256) * x2) *
             &(inverse_mod p_256 (2 EXP 256) * z1) pow 2) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired;
              montgomery_decode] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o last o CONJUNCTS) (SUBST1_TAC o SYM o last o CONJUNCTS)) THEN
  REWRITE_TAC[GSYM P256_DMUL_MIXSTRONG_AFFINE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
    REWRITE_TAC[jacobian_point; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&1 rem &p_256 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES; INT_POW_ONE;
                  INT_MUL_RID; INT_REM_REM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO]);;

(* The specific chain of field operations computing resz: zp2 = montsqr(z1)  *)
(* for p256_montjmixadd, and the almost-Montgomery square of z1, only        *)
(* congruent to it, for p256_montjmixadd_alt (P256_DMUL_MIXSTRONG_RESZ_ALT). *)

let P256_DMUL_MIXSTRONG_RESZ = prove
 (`!x1 x2 z1 zp2 x2a xd resz.
        (&(inverse_mod p_256 (2 EXP 256) * x1):int ==
         &(inverse_mod p_256 (2 EXP 256) * x2) *
         &(inverse_mod p_256 (2 EXP 256) * z1) pow 2) (mod &p_256) /\
        &zp2 = &(inverse_mod p_256 (2 EXP 256) * z1 EXP 2) rem &p_256 /\
        &x2a = &(inverse_mod p_256 (2 EXP 256) * zp2 * x2) rem &p_256 /\
        &xd = (&x2a - &x1) rem &p_256 /\
        &resz = &(inverse_mod p_256 (2 EXP 256) * xd * z1) rem &p_256
        ==> (&resz:int == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (REPEAT_TCL CONJUNCTS_THEN
     (ASSUME_TAC o MATCH_MP P256_DMUL_MIXSTRONG_REMCONG))) THEN
  MATCH_MP_TAC P256_DMUL_MIXSTRONG_RING THEN
  MAP_EVERY EXISTS_TAC
   [`&(inverse_mod p_256 (2 EXP 256)):int`; `(&2:int) pow 256`;
    `&x1:int`; `&x2:int`; `&z1:int`; `&zp2:int`; `&x2a:int`; `&xd:int`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_DMUL_MIXSTRONG_RESZ_ALT = prove
 (`!x1 x2 z1 zp2 x2a xd resz.
        (&(inverse_mod p_256 (2 EXP 256) * x1):int ==
         &(inverse_mod p_256 (2 EXP 256) * x2) *
         &(inverse_mod p_256 (2 EXP 256) * z1) pow 2) (mod &p_256) /\
        (zp2 == inverse_mod p_256 (2 EXP 256) * z1 EXP 2) (mod p_256) /\
        &x2a = &(inverse_mod p_256 (2 EXP 256) * zp2 * x2) rem &p_256 /\
        &xd = (&x2a - &x1) rem &p_256 /\
        &resz = &(inverse_mod p_256 (2 EXP 256) * xd * z1) rem &p_256
        ==> (&resz:int == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (REPEAT_TCL CONJUNCTS_THEN
       (ASSUME_TAC o MATCH_MP P256_DMUL_MIXSTRONG_REMCONG)))) THEN
  MATCH_MP_TAC P256_DMUL_MIXSTRONG_RING THEN
  MAP_EVERY EXISTS_TAC
   [`&(inverse_mod p_256 (2 EXP 256)):int`; `(&2:int) pow 256`;
    `&x1:int`; `&x2:int`; `&z1:int`; `&zp2:int`; `&x2a:int`; `&xd:int`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The tactic, given the lemma for the code (one of the two above). *)

let P256_DMUL_MIXSTRONG_SAMEPOINT_TAC resz_th =
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP P256_DMUL_MIXSTRONG_SAME th) THEN MP_TAC th) THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP P256_DMUL_MIXSTRONG_UNILEMMA0)
     ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP P256_DMUL_MIXSTRONG_UNILEMMA1)
     ORELSE STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3]` BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_256:int` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_SUB_RZERO; INT_ABS_NUM; INT_OF_NUM_LT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC resz_th THEN
    MAP_EVERY EXISTS_TAC
     [`x1:num`; `x2:num`; `z1:num`; `zp2:num`; `x2a:num`; `xd:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;
